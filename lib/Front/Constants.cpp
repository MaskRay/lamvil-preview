//===- Constants.cpp - Values that the compiler has to know ---------------===//
#include "Front/Unit.h"

namespace lamvil::front {
Constants::Constants(Unit &u) : Part(u), interpreter(*this, u.options.max_constexpr_steps), checks_overflow(u.options.lang.isCXX() && !u.options.wrapv) {
  interpreter.wraps = u.options.wrapv;
  interpreter.reads_const = u.options.lang.isCXX();
  interpreter.has_foreign = u.since(LangOptions::CXX23);
  interpreter.has_virtual_bases = u.since(LangOptions::CXX26);
}

const Body *Constants::bodyOf(const Function &cf) {
  Fn &f = const_cast<Fn &>(as<Fn>(cf));
  // What is evaluated for the body does not say why the program fails.
  std::string reason = std::exchange(interpreter.reason, {});
  const bool is_known = !f.is_deleted && u.decls.checkBody(f);
  interpreter.reason = std::move(reason);
  return is_known ? f.body : nullptr;
}

// The reason if a variable has an error. As for clang, a function with one is just not constant.
static constexpr std::string_view unknown = "a variable whose initializer has an error";

void Constants::findInitializer(Variable &v) {
  if (Var &var = as<Var>(v); var.tree && var.initialized == State::Unknown)
    u.decls.initialize(var);
}

bool Constants::readInitializer(const Variable &v) {
  findInitializer(const_cast<Variable &>(v));
  const auto &var = as<Var>(v);
  const State state = var.initialized;
  if ((state == State::Failed || (v.init == NodeId::None && var.tree && hasError(var.tree->init))) &&
      interpreter.reason.empty())
    interpreter.reason = unknown;
  return state != State::Failed && (v.init != NodeId::None || (v.is_constexpr && state != State::InProgress));
}

const Variable *Constants::capturedVariable(const Field &f) { return as<FieldDecl>(f).captured; }

//===----------------------------------------------------------------------===//
// Values
//===----------------------------------------------------------------------===//

bool Constants::settle(Body &b, ConstantValue &value) {
  const ConstantObject *o = std::exchange(value.object, nullptr);
  if (!o)
    return true;
  switch (o->kind) {
  case ConstantObject::Variable:
    if (const auto &v = as<Variable>(*o->decl); v.is_local || v.tls != TLSKind::None)
      return false;
    [[fallthrough]];
  case ConstantObject::Function:
    value.decl = o->decl;
    return true;
  case ConstantObject::String: {
    Node n;
    n.kind = NodeKind::String, n.flags = Node::LValue;
    const uint8_t size = o->literal.char_size;
    n.type = u.types.arrayOf(size == 1 ? u.types.charType() : u.types.integer(size, false), o->size / size);
    n.a = NodeId(b.strings.push(o->literal));
    value.literal = b.nodes.push(n);
    return true;
  }
  case ConstantObject::TypeInfo: {
    Node n;
    n.kind = NodeKind::TypeInfoOf, n.flags = Node::LValue;
    BodyState state{b};
    Cx cx;
    cx.state = &state, cx.errors = &u.loud;
    n.type = u.operators.typeInfoType(cx, SourceLoc());
    n.a = NodeId::None;
    Node type;
    type.kind = NodeKind::Opaque, type.type = o->type;
    n.b = b.nodes.push(type);
    value.literal = b.nodes.push(n);
    return true;
  }
  default:
    return false;
  }
}

bool Constants::evaluate(const Cx &, const Body &b, NodeId n, ConstantValue &value) {
  if (n == Bad)
    return false;
  if ((!u.options.lang.isCXX() || b[n].type->isComplex()) && Evaluator(b).evaluate(n, value))
    return true;
  if (!b[n].type->isScalar() || isMethodPointer(b[n].type))
    return false;
  value = {};
  return interpreter.evaluate(b, n, value) && hasOffset(b[n].type) && settle(const_cast<Body &>(b), value);
}

bool Constants::foldConst(const Cx &cx, NodeId n, ConstantValue &v) {
  if (n == Bad)
    return false;
  if (Evaluator(cx.body(), /*reads_const=*/true).evaluate(n, v))
    return true;
  if (!cx.typeOf(n)->isScalar())
    return false;
  v = {};
  interpreter.is_folding = true;
  const bool is_constant = interpreter.evaluate(cx.body(), n, v);
  interpreter.is_folding = false;
  return is_constant && settle(cx.body(), v);
}

bool Constants::foldStatic(const Cx &cx, NodeId &id) {
  Body &body = cx.body();
  const Node n = cx.node(id);
  if (n.is(NodeKind::InitList)) {
    for (size_t i = 0; i != body.initsOf(n).size(); ++i) {
      NodeId value = body.initsOf(n)[i].value;
      if (!foldStatic(cx, value))
        return false;
      const_cast<Init &>(body.initsOf(n)[i]).value = value;
    }
    return true;
  }
  ConstantValue v;
  auto fail = [&] { return cx.failTo(n.loc, "initializer element is not a compile-time constant"); };
  if (n.is(NodeKind::Load) && n.type->isAggregate() && !cx.node(n.a).is(NodeKind::CompoundLiteral)) {
    uint64_t offset;
    auto *const source = const_cast<Variable *>(constSource(body, n, offset));
    return (source && (findInitializer(*source), source->init != NodeId::None)) || fail();
  }
  if (!n.type->isScalar() || Evaluator(body).evaluate(id, v))
    return true;
  if (!foldConst(cx, id, v))
    return fail();
  id = constantNode(cx, v, n.type.unqualified(), n.loc);
  return true;
}

bool Constants::constantInteger(const Cx &cx, NodeId e, __int128 &value) {
  interpreter.has_asked_if_constant = false;
  e = u.nodes.rvalue(cx, e);
  if (e == Bad)
    return false;
  if (u.nodes.isIntConst(cx, e) && cx.typeOf(e)->isInteger()) {
    value = cx.node(e).int_value;
    return true;
  }
  u.emission.noteConstantExpression(cx.body(), e);
  ConstantValue v;
  interpreter.reason.clear();
  if (!cx.typeOf(e)->isInteger() || !evaluate(cx, cx.body(), e, v) || v.kind != ConstantValue::Int || v.isBase())
    return false;
  value = v.bits;
  return true;
}

bool Constants::foldedInteger(const Cx &cx, NodeId e, __int128 &value) {
  if (constantInteger(cx, e, value))
    return true;
  if (!u.options.lang.isCXX())
    return false;
  e = u.nodes.rvalue(cx, e);
  if (e == Bad || !cx.typeOf(e)->isInteger())
    return false;
  ConstantValue v;
  interpreter.is_gnu_folding = true;
  const bool ok = evaluate(cx, cx.body(), e, v) && v.kind == ConstantValue::Int && !v.isBase();
  interpreter.is_gnu_folding = false;
  if (ok)
    value = v.bits;
  return ok;
}

std::string Constants::evaluationNote() const {
  return interpreter.reason.empty() ? "" : " (" + interpreter.reason + ")";
}

bool Constants::isUnknown() const {
  // constexpr int f() { return undeclared; } has an operand without a value.
  return interpreter.reason == unknown || (interpreter.reason == "a value that is not known" && u.hasErrors());
}

bool Constants::failTo(const Cx &cx, SourceLoc loc, std::string message) const {
  if (isUnknown())
    return cx.followTo(loc, std::move(message));
  const bool has_notes = !cx.errors->isQuiet() && !cx.failed() && !interpreter.reason.empty();
  cx.failTo(loc, std::move(message));
  if (has_notes)
    u.addNotes(callNotes());
  return false;
}

Notes Constants::callNotes() const {
  const auto &calls = interpreter.reason_calls;
  if (calls.empty() || !interpreter.reason_loc)
    return {};
  Notes notes{{interpreter.reason_loc, interpreter.reason}};
  for (size_t i = 0; i != calls.size(); ++i) {
    if (calls.size() > Unit::max_notes && i == Unit::max_notes / 2) {
      notes.push_back({0, "(skipping " + std::to_string(calls.size() - Unit::max_notes) + " calls in backtrace)"});
      i = calls.size() - Unit::max_notes / 2;
    }
    notes.push_back({calls[i].loc, "in call to '" + hir::qualifiedName(*calls[i].function) + "'"});
  }
  return notes;
}

// The value of a call that must be known now.
NodeId Constants::evaluateImmediate(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  auto reject = [&] {
    if (Fn *f = cx.function(); f && u.operators.isEscalating(*f)) {
      f->is_consteval = true;
      return e;
    }
    failTo(cx, loc, "call to consteval function is not a constant expression" + evaluationNote());
    return Bad;
  };
  if (n.is(NodeKind::Deref) && n.isLValue()) {
    const NodeId address = evaluateImmediate(cx, n.a, loc);
    if (address == Bad)
      return Bad;
    const NodeId r = u.nodes.add(cx, NodeKind::Deref, n.type, loc, address);
    cx.node(r).flags = n.flags;
    return r;
  }
  ConstantValue value;
  if (n.type->isVoid()) {
    const NodeId zero = u.nodes.constant(cx, 0, u.types.intType(), loc);
    if (!evaluate(cx, cx.body(), u.nodes.add(cx, NodeKind::Comma, u.types.intType(), loc, e, zero), value))
      return reject();
    return u.nodes.cast(cx, zero, n.type);
  }
  if (!isEvaluatedInMemory(n.type)) {
    if (!evaluate(cx, cx.body(), e, value))
      return reject();
    return constantNode(cx, value, n.type, loc);
  }
  const std::unique_ptr<ConstantObject> o = interpreter.evaluateObject(cx.body(), e);
  const NodeId r = o ? objectNode(cx, *o, n.type, loc) : NodeId::None;
  return r == NodeId::None ? reject() : r;
}

//===----------------------------------------------------------------------===//
// Values as nodes
//===----------------------------------------------------------------------===//

NodeId Constants::constantNode(const Cx &cx, const ConstantValue &value, QualType type, SourceLoc loc) {
  if (value.minus)
    return cx.unsupported(loc, "the difference of addresses of labels as a constant");
  if (!value.isBase()) {
    if (value.kind == ConstantValue::Complex) {
      const QualType element = type.element();
      auto part = [&](unsigned __int128 v) {
        return element->isFloat() ? u.nodes.floatConstant(cx, v, element, loc) : u.nodes.constant(cx, v, element, loc);
      };
      const NodeId real = part(value.bits);
      return u.nodes.add(cx, NodeKind::MakeComplex, type.unqualified(), loc, real, part(value.imaginary));
    }
    return type->isFloat() ? u.nodes.floatConstant(cx, value.bits, type, loc)
                           : u.nodes.constant(cx, value.bits, type, loc);
  }
  const NodeId object = value.decl ? u.nodes.reference(cx, value.decl, loc) : value.literal;
  const QualType object_type = cx.typeOf(object), byte = u.types.charType();
  NodeId p = object_type->isFunction()
                 ? u.nodes.add(cx, NodeKind::Decay, u.types.pointerTo(object_type), loc, object)
                 : u.nodes.add(cx, NodeKind::AddressOf, u.types.pointerTo(object_type), loc, object);
  if (value.bits) {
    const NodeId offset = u.nodes.constant(cx, value.bits, u.types.get(TypeKind::Long), loc);
    p = u.nodes.add(cx, NodeKind::PointerAdd, u.types.pointerTo(byte), loc,
                    u.nodes.cast(cx, p, u.types.pointerTo(byte)), offset);
  }
  return u.nodes.add(cx, NodeKind::Cast, type.unqualified(), loc, p);
}

// Appends the subobjects of the `type` object at offset `at` in `o` whose value is not 0, and all pointers to members.
// Returns false if a value cannot be a constant.
bool Constants::collectParts(const Cx &cx, ConstantObject &o, QualType type, uint64_t at, std::vector<Init> &out,
                             SourceLoc loc, bool is_base) {
  if (type->kind == TypeKind::Atomic)
    type = type.element();
  const uint64_t size = std::min(sizeOf(type), o.size - at);
  const bool has_address = [&] {
    auto r = o.firstFrom(at);
    return r != o.relocations.end() && r->offset < at + size;
  }();
  const bool is_zero = !has_address && std::all_of(o.bytes + at, o.bytes + at + size, [](uint8_t c) { return !c; });
  if (is_zero && !hasMemberPointer(type))
    return true;
  auto address = [&](const ConstantObject::Relocation &r, QualType pointer) {
    int64_t offset;
    memcpy(&offset, o.bytes + r.offset, 8);
    ConstantValue v{.kind = ConstantValue::Address, .bits = (unsigned __int128)(__int128(offset)), .object = r.base};
    if (r.base->kind == ConstantObject::VTable) {
      const Record &record = *r.base->table.record;
      const std::vector<VTablePointer> pointers = vtablePointers(record);
      uint32_t i = 0;
      while (pointers[i].base.offset != r.base->table.offset)
        ++i;
      const NodeId n = u.nodes.add(cx, NodeKind::VTableAddress, u.types.pointerTo(u.types.voidType()), loc, NodeId(i));
      cx.node(n).decl = &record;
      out.push_back({r.offset, n, nullptr});
      return true;
    }
    if (!settle(cx.body(), v))
      return false;
    out.push_back({r.offset, constantNode(cx, v, pointer, loc), nullptr});
    return true;
  };
  if (type->isArray()) {
    const QualType element = type.element();
    const uint64_t n = sizeOf(element);
    if (!has_address && n <= 4 && element->isBuiltinInteger() && size > 8) {
      const NodeId s = u.nodes.stringNode(cx, {o.bytes + at, size}, u.types.integer(n, false), loc);
      cx.node(s).type = type;
      out.push_back({at, s, nullptr});
      return true;
    }
    for (uint64_t i = 0; n && i * n < size; ++i)
      if (!collectParts(cx, o, element, at + i * n, out, loc))
        return false;
    return true;
  }
  if (type->isVector()) {
    const uint64_t n = sizeOf(type.element());
    for (uint64_t i = 0; i != type->count; ++i)
      if (type.element()->isBool() || !collectParts(cx, o, type.element(), at + i * n, out, loc))
        return false;
    return true;
  }
  auto add_bits = [&](const Field &f) {
    if (ConstantValue v; interpreter.readField(o, at, f, v) && v.bits)
      out.push_back({at, u.nodes.constant(cx, v.bits, f.type, loc), &f});
  };
  if (type->isRecord() && type->record->is_union) {
    if (const Field *f = o.activeMember(at, *type->record)) {
      const bool is_cleared = u.init.needsClearing(*type->record, *f), is_aggregate = f->type->isAggregate();
      if (is_cleared && is_aggregate)
        out.push_back({at, u.init.clearedMember(cx, *f, loc), nullptr});
      const size_t first = out.size();
      if (f->is_bit_field)
        add_bits(*f);
      else if (!collectParts(cx, o, f->type, at, out, loc))
        return false;
      if (is_cleared && !is_aggregate && out.size() == first)
        out.push_back({at, u.init.zeroValue(cx, f->type, loc), f->is_bit_field ? f : nullptr});
      return true;
    }
    const QualType word = u.types.pointerTo(u.types.voidType());
    for (uint64_t i = at, end = at + size; i < end;) {
      if (auto r = o.firstFrom(i); r != o.relocations.end() && r->offset == i) {
        if (!address(*r, word))
          return false;
        i += 8;
        continue;
      }
      uint64_t n = 8;
      while (n > end - i || i % n || (o.firstFrom(i) != o.relocations.end() && o.firstFrom(i)->offset < i + n))
        n /= 2;
      uint64_t v = 0;
      memcpy(&v, o.bytes + i, n);
      if (v || hasMemberPointer(type))
        out.push_back({i, u.nodes.constant(cx, v, u.types.integer(n, false), loc), nullptr});
      i += n;
    }
    return true;
  }
  if (type->isRecord()) {
    const Record &r = *type->record;
    if (r.is_dynamic && !r.primary) {
      auto p = o.firstFrom(at);
      if (p != o.relocations.end() && p->offset == at && !address(*p, {}))
        return false;
    }
    for (const BaseClass &b : r.bases)
      if (!b.is_virtual && !collectParts(cx, o, b.record->type, at + b.offset, out, loc, /*is_base=*/true))
        return false;
    if (!is_base)
      for (const VirtualBase &b : r.virtual_bases)
        if (!collectParts(cx, o, b.record->type, at + b.offset, out, loc, /*is_base=*/true))
          return false;
    for (const Field *f : r.fields) {
      if (f->is_bit_field)
        add_bits(*f);
      else if (!collectParts(cx, o, f->type, at + f->offset, out, loc))
        return false;
    }
    return true;
  }
  if (isMethodPointer(type)) {
    int64_t adjustment;
    memcpy(&adjustment, o.bytes + at + 8, 8);
    const Decl *const d = has_address ? o.firstFrom(at)->base->decl : nullptr;
    out.push_back({at, u.nodes.memberConstant(cx, type.unqualified(), d, int32_t(adjustment), loc), nullptr});
    return true;
  }
  if (has_address)
    return address(*o.firstFrom(at), type);
  ConstantValue v;
  if (!interpreter.read(o, at, type, v))
    return true;
  out.push_back({at, constantNode(cx, v, type, loc), nullptr});
  return true;
}

// The value of a class or an array, or None if it has parts that the object file cannot have.
NodeId Constants::objectNode(const Cx &cx, ConstantObject &o, QualType type, SourceLoc loc) {
  std::vector<Init> parts;
  if (isMethodPointer(type)) {
    collectParts(cx, o, type, 0, parts, loc);
    // No function: None and an adjustment of 0.
    return parts.empty() ? u.init.constantMemberPointer(cx, type.unqualified(), loc) : parts[0].value;
  }
  if (!collectParts(cx, o, type, 0, parts, loc))
    return NodeId::None;
  if (std::ranges::any_of(parts, [](const Init &i) { return i.value == Bad; }))
    return NodeId::None;
  const uint32_t first = cx.body().inits.extend(parts.size());
  std::copy(parts.begin(), parts.end(), cx.body().inits.begin() + first);
  return u.nodes.add(cx, NodeKind::InitList, type.unqualified(), loc, NodeId::None, NodeId(first),
                     NodeId(parts.size()));
}

//===----------------------------------------------------------------------===//
// Variables
//===----------------------------------------------------------------------===//

bool Constants::isUsableInConstants(Variable &v) {
  if (v.type->isReference())
    return true;
  return !v.type.isVolatile() && (v.is_constexpr || (v.type.isConst() && v.type->isInteger()));
}

bool Constants::constantOf(Variable &v, ConstantValue &value) {
  if (v.type->isReference() || !isUsableInConstants(v) || v.type->isAggregate() || v.type->isVector())
    return false;
  // The initializer may use the variable, also through other ones.
  if (v.is_evaluating)
    return false;
  v.is_evaluating = true;
  findInitializer(v);
  v.is_evaluating = false;
  if (v.init == NodeId::None || !v.body)
    return false;
  if (!u.options.lang.isCXX() && Evaluator(*v.body).evaluate(v.init, value))
    return true;
  if (isMethodPointer(v.type))
    return false;
  v.is_evaluating = true;
  ConstantObject *o = interpreter.constantVariable(v);
  v.is_evaluating = false;
  return o && hasOffset(v.type) && interpreter.read(*o, 0, v.type, value) &&
         settle(*const_cast<Body *>(v.body), value);
}

// Replaces the initializer by its value. Returns false if it is not constant.
bool Constants::foldInitializer(Variable &v) {
  ConstantObject *o = interpreter.evaluateVariable(v);
  if (!o)
    return false;
  // It is folded where it is used, when the class is complete.
  if (interpreter.lacks_layout)
    return true;
  // As a number, a member of a union would be any of them.
  if (v.init == NodeId::None || (*v.body)[v.init].is(NodeKind::MemberConstant))
    return true;
  BodyState state{*const_cast<Body *>(v.body)};
  Cx cx;
  cx.state = &state, cx.errors = &u.loud;
  const SourceLoc loc = cx.locOf(v.init);
  NodeId value = NodeId::None;
  if (isEvaluatedInMemory(v.type)) {
    value = objectNode(cx, *o, v.type, loc);
  } else if (ConstantValue c; interpreter.read(*o, 0, v.type, c) && settle(cx.body(), c)) {
    value = constantNode(cx, c, v.type, loc);
  }
  if (value == NodeId::None || value == Bad)
    return false;
  v.init = value;
  return true;
}

// C23: no part of a constexpr variable is atomic, volatile or restrict.
bool Constants::checkConstexprType(const Cx &cx, QualType type, SourceLoc loc) {
  QualType element = type;
  while (element->isArray() && !isVariable(element))
    element = element.element();
  if (element->kind == TypeKind::Atomic || (element.quals() & (QualType::Volatile | QualType::Restrict)) ||
      isVariablyModified(element))
    return cx.failTo(loc, "constexpr variable cannot have type '" + u.print(type) + "'");
  return !element->isRecord() || std::ranges::all_of(element->record->fields, [&](const Field *f) {
    return checkConstexprType(cx, f->type, loc);
  });
}

bool Constants::checkConstant(const Cx &cx, Variable &v) {
  if (v.init == NodeId::None)
    return true;
  const bool is_cxx = u.options.lang.isCXX();
  if (!is_cxx && !checkConstexprType(cx, v.type, v.loc))
    return false;
  if (const QualType element = elementOf(v.type); v.is_constexpr && element->isRecord() && !element->record->is_literal)
    return cx.failTo(v.loc, "constexpr variable cannot have non-literal type '" + u.print(v.type) + "'");
  if (foldInitializer(v)) {
    const ConstantObject *const o = v.is_constexpr && !v.is_static_member && u.init.needsDestructor(v.type)
                                        ? interpreter.constantVariable(v)
                                        : nullptr;
    return !o || interpreter.hasConstantDestruction(*o, v.type, v.loc, &v) ||
           cx.failTo(v.loc, "constexpr variable '" + std::string(v.name ? v.name->name : "") +
                                "' must have constant destruction");
  }
  return failTo(cx, v.loc,
                !v.is_constexpr ? "variable does not have a constant initializer" + evaluationNote()
                                : "constexpr variable '" + std::string(v.name ? v.name->name : "") +
                                      "' must be initialized by a constant expression" + evaluationNote());
}

// Whether code has to run for a variable with static storage.
bool Constants::needsDynamicInitialization(Variable &v) {
  // The code for a temporary is in the initializer of its reference.
  if (v.is_temporary && u.init.needsDestructor(v.type))
    return true;
  return v.init != NodeId::None && !isConstantInitializer(*v.body, v.init) && !foldsInitializer(v);
}

bool Constants::foldsInitializer(Variable &v) {
  interpreter.is_folding = true;
  const bool is_constant = foldInitializer(v);
  interpreter.is_folding = false;
  return is_constant;
}

bool Constants::hasConstantDestruction(const Variable &v) {
  const ConstantObject *const o = interpreter.evaluateVariable(v);
  return o && interpreter.hasConstantDestruction(*o, v.type, v.loc, &v);
}

bool Constants::checkInClass(const Cx &cx, Variable &v) {
  interpreter.reason.clear();
  return v.init == NodeId::None || foldInitializer(v) ||
         failTo(cx, cx.locOf(v.init),
                "in-class initializer for static data member is not a constant expression" + evaluationNote());
}

// Whether the bytes of an object are known without running anything.
bool Constants::isConstantInitializer(const Body &b, NodeId id) {
  const Node &n = b[id];
  switch (n.kind) {
  case NodeKind::InitList:
    return n.a == NodeId::None && std::ranges::all_of(b.initsOf(n), [&](const Init &i) {
             // No relocation writes an address into a bit-field.
             ConstantValue bits;
             return isConstantInitializer(b, i.value) &&
                    !(i.bit_field && Evaluator(b).evaluate(i.value, bits) && bits.kind == ConstantValue::Address);
           });
  case NodeKind::String:
  case NodeKind::VTableAddress:
  case NodeKind::MemberConstant:
    return true;
  case NodeKind::Splat:
    return isConstantInitializer(b, n.a);
  case NodeKind::Fill:
    return n.b == NodeId::None && isConstantInitializer(b, n.a);
  default:
    break;
  }
  ConstantValue value;
  return !n.type->isAggregate() && !n.type->isVoid() && Evaluator(b).evaluate(id, value);
}
} // namespace lamvil::front
