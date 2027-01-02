//===- Initialization.cpp - How objects of C++ get their values -----------===//
#include "Front/References.h"
#include "Support/TreeMap.h"

namespace lamvil::front {
//===----------------------------------------------------------------------===//
// Lists in braces
//===----------------------------------------------------------------------===//

NodeId Initialization::bracedList(const Cx &cx, std::span<const NodeId> items, SourceLoc loc, SourceLoc end) {
  if (std::ranges::find(items, Bad) != items.end())
    return Bad;
  const uint32_t first = cx.body().lists.extend(items.size());
  std::copy(items.begin(), items.end(), cx.body().lists.begin() + first);
  return u.nodes.add(cx, NodeKind::BracedList, u.types.get(TypeKind::BracedList), loc, NodeId::None, NodeId(first),
                     NodeId(items.size()), NodeId(end));
}

// Returns the location of the closing brace of `list`, or `loc` if it has none.
static SourceLoc endOf(const Cx &cx, NodeId list, SourceLoc loc) {
  const Node &n = cx.node(list);
  return n.is(NodeKind::BracedList) && uint32_t(n.d) ? SourceLoc(n.d) : loc;
}

NodeId Initialization::designator(const Cx &cx, Identifier *name, NodeId value, SourceLoc loc) {
  if (value == Bad)
    return Bad;
  const NodeId d = u.nodes.add(cx, NodeKind::Designator, cx.typeOf(value), loc, value);
  cx.node(d).name = name;
  return d;
}

NodeId Initialization::designator(const Cx &cx, uint32_t first, uint32_t last, NodeId value, SourceLoc loc) {
  const NodeId d = u.nodes.add(cx, NodeKind::Designator, cx.typeOf(value), loc, value, NodeId(first), NodeId(last));
  cx.node(d).extra = OfElements;
  return d;
}

SmallVector<NodeId> Initialization::listOf(const Cx &cx, NodeId list) {
  const std::span<const NodeId> items = cx.body().list(cx.node(list));
  return {items.begin(), items.end()};
}

QualType Initialization::initializerListElement(QualType t) {
  if (!t->isRecord() || !t->record->instance || !t->record->instance->from || !t->record->name ||
      t->record->name->name != "initializer_list")
    return {};
  const DeclScope *s = t->record->instance->from->scope;
  if (!s || !s->owner || !s->owner->name || s->owner->name->name != "std")
    return {};
  return t->record->instance->args[0].type;
}

bool Initialization::isDependentInitializerList(QualType t) {
  return t->kind == TypeKind::TemplateId && t->decl == u.lookup.inStd("initializer_list") && t->args.size() == 1 &&
         t->args[0].kind == TemplateArg::Type;
}

bool Initialization::takesInitializerList(const Function &f) {
  const std::span<const QualType> params = f.type->params;
  if (params.empty() || f.num_required > 1 || (params.size() > 1 && params.back()->kind == TypeKind::PackExpansion))
    return false;
  const QualType p = params[0]->isReference() ? params[0].element() : params[0];
  return initializerListElement(p) || isDependentInitializerList(p);
}

//===----------------------------------------------------------------------===//
// Temporaries
//===----------------------------------------------------------------------===//

Var *Initialization::createLocal(const Cx &cx, QualType type, Identifier *name, SourceLoc loc) {
  Var *v = u.create<Var>(DeclKind::Variable, loc, name, type);
  v->is_local = true;
  v->local_scope = cx.state->scope;
  v->first_node = cx.body().nodes.size();
  cx.state->open_variables.push(v);
  v->typed = v->initialized = State::Known;
  return v;
}

bool Initialization::needsDestructor(QualType t) {
  t = elementOf(t);
  return t->isRecord() && !t->record->has_trivial_destructor;
}

NodeId Initialization::materialize(const Cx &cx, NodeId value, SourceLoc loc) {
  if (value == Bad)
    return Bad;
  const QualType type = cx.typeOf(value);
  Variable *v = createLocal(cx, type, nullptr, loc);
  v->function = cx.function();
  v->is_temporary = true;
  if (elementOf(type)->isRecord() && !u.classes.useDestructor(cx, *elementOf(type)->record, loc))
    return Bad;
  cx.state->num_temporaries += needsDestructor(type) && !cx.is_unevaluated;
  NodeId e = u.nodes.add(cx, NodeKind::CompoundLiteral, type, loc, value);
  cx.node(e).decl = v;
  cx.node(e).flags = Node::LValue | Node::XValue;
  return e;
}

NodeId Initialization::objectOf(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const Node &n = cx.node(e);
  if (n.isLValue() || (!n.type->isAggregate() && !n.type->isScalar()) || n.type->isFunction())
    return e;
  return materialize(cx, e, loc);
}

NodeId Initialization::literalObject(const Cx &cx, QualType type, NodeId e, SourceLoc loc) {
  // In C++, a compound literal is a prvalue. An array needs an object, as its elements can be used.
  if (e != Bad && !cx.node(e).is(NodeKind::String) && (!type->isArray() || cx.is_decltype_operand))
    return e;
  // (char[4]){"abc"} is no string literal.
  const NodeId object = e != Bad && cx.node(e).is(NodeKind::String) ? materialize(cx, e, loc) : objectOf(cx, e, loc);
  // default_loc: a default argument or initializer of a member is outside of functions, too.
  if (object == Bad || (cx.function() && (!cx.default_loc || Operators::isInLambda(cx))) || cx.is_unevaluated ||
      !cx.node(object).is(NodeKind::CompoundLiteral) || !type->isArray())
    return object;
  auto &v = const_cast<Variable &>(as<Variable>(*cx.node(object).decl));
  v.is_temporary = v.is_local = false;
  v.init = cx.node(object).a, v.body = &cx.body();
  if (u.constants.needsDynamicInitialization(v)) {
    v.is_temporary = v.is_local = true, v.init = NodeId::None, v.body = nullptr;
    return object;
  }
  // Not one of an inline function, which other files share by its name.
  v.function = nullptr;
  v.is_constexpr = elementOf(type).isConst();
  Node &n = cx.node(object);
  n.type = v.type = u.types.qualified(v.type, elementOf(type).quals());
  n.flags &= ~Node::XValue;
  return object;
}

NodeId Initialization::fullExpression(const Cx &cx, NodeId e) {
  if (e == Bad || (!cx.state->named_constants.empty() && !u.operators.captureConstants(cx)))
    return Bad;
  if (!std::exchange(cx.state->num_temporaries, 0))
    return e;
  const Node n = cx.node(e);
  NodeId r = u.nodes.add(cx, NodeKind::FullExpr, n.type, n.loc, e);
  cx.node(r).flags = n.flags & (Node::LValue | Node::XValue);
  return r;
}

NodeId Initialization::toXValue(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  if (!n.isLValue() || n.isXValue() || n.type->isFunction())
    return e;
  // The node may be used elsewhere, too.
  if (n.is(NodeKind::Member) || n.is(NodeKind::DeclRef) || n.is(NodeKind::Deref) || n.is(NodeKind::ToBase) ||
      n.is(NodeKind::ToDerived)) {
    NodeId r = cx.body().nodes.push(n);
    // Not the name any more: decltype gives a reference.
    cx.node(r).flags |= Node::XValue | Node::Paren;
    return r;
  }
  NodeId r = u.nodes.dereference(cx, addressOfObject(cx, e, loc), loc);
  if (r == Bad)
    return Bad;
  cx.node(r).flags |= Node::XValue;
  return r;
}

NodeId Initialization::referTo(const Cx &cx, NodeId value, SourceLoc loc) {
  if (value == Bad)
    return Bad;
  const QualType type = cx.typeOf(value);
  NodeId r = u.nodes.add(cx, NodeKind::Deref, type.element(), loc, value);
  cx.node(r).flags = Node::LValue;
  if (type->kind == TypeKind::RValueReference && !type.element()->isFunction() && cx.node(value).is(NodeKind::Call))
    cx.node(r).flags |= Node::XValue;
  return r;
}

NodeId Initialization::addressOfObject(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  if (n.is(NodeKind::Deref)) {
    const QualType pointer = u.types.pointerTo(n.type);
    return cx.typeOf(n.a)->isPointer() && cx.typeOf(n.a) == pointer ? n.a : u.nodes.cast(cx, n.a, pointer);
  }
  if (n.is(NodeKind::OverloadSet))
    return u.nodes.addressOf(cx, e, loc);
  if (!n.isLValue() && n.type->isAggregate())
    e = materialize(cx, e, loc);
  if (e == Bad)
    return Bad;
  if (isBitField(cx, e))
    return cx.fail(loc,
                   n.is(NodeKind::Element) ? "address of vector element requested" : "address of bit-field requested");
  return u.nodes.add(cx, NodeKind::AddressOf, u.types.pointerTo(n.type), loc, e);
}

bool Initialization::isBitField(const Cx &cx, NodeId e) {
  const Node &n = cx.node(e);
  if (n.is(NodeKind::Element))
    return n.isLValue();
  if (n.is(NodeKind::Member))
    return as<Field>(n.decl)->is_bit_field;
  if (n.is(NodeKind::Comma))
    return n.isLValue() && isBitField(cx, n.b);
  if (n.is(NodeKind::Assign) || n.is(NodeKind::Update))
    return n.isLValue() && isBitField(cx, n.a);
  if (n.is(NodeKind::Conditional))
    return n.isLValue() && (isBitField(cx, n.b) || isBitField(cx, n.c));
  return false;
}

bool Initialization::refersToTemporary(const Cx &cx, NodeId e) {
  const Node n = cx.node(e);
  switch (n.kind) {
  case NodeKind::FullExpr:
  case NodeKind::Cast:
  case NodeKind::AddressOf:
  case NodeKind::Decay:
  case NodeKind::ToBase:
  case NodeKind::ToDerived:
  case NodeKind::Member:
    return refersToTemporary(cx, n.a);
  case NodeKind::Deref:
    return cx.node(n.a).is(NodeKind::AddressOf) && refersToTemporary(cx, n.a);
  case NodeKind::Comma:
    return refersToTemporary(cx, n.b);
  case NodeKind::CompoundLiteral:
    return as<Variable>(n.decl)->is_temporary;
  default:
    return false;
  }
}

void Initialization::extendTemporaries(const Cx &cx, NodeId e, bool is_static) {
  if (e == NodeId::None || e == Bad)
    return;
  const Node n = cx.node(e);
  switch (n.kind) {
  case NodeKind::Cast:
    // [dcl.init.ref]: the temporary of "const int &r = 1" is const, too.
    if (is_static && n.type->isReference() && cx.node(n.a).is(NodeKind::AddressOf))
      if (const Node &object = cx.node(cx.node(n.a).a); object.is(NodeKind::CompoundLiteral))
        if (auto &v = const_cast<Variable &>(as<Variable>(*object.decl));
            v.is_temporary && u.types.unqualified(n.type.element()) == v.type)
          v.type = n.type.element();
    [[fallthrough]];
  case NodeKind::FullExpr:
  case NodeKind::AddressOf:
  case NodeKind::Decay:
  case NodeKind::ToBase:
  case NodeKind::ToDerived:
  case NodeKind::Member:
  case NodeKind::MemberAccess:
    return extendTemporaries(cx, n.a, is_static);
  case NodeKind::Deref:
    // static_cast<T &&>(temporary)
    if (cx.node(n.a).is(NodeKind::AddressOf) || cx.node(n.a).is(NodeKind::Cast) || cx.node(n.a).is(NodeKind::Decay) ||
        cx.node(n.a).is(NodeKind::PointerAdd))
      extendTemporaries(cx, n.a, is_static);
    return;
  case NodeKind::PointerAdd:
    // An element of an array.
    if (cx.node(n.a).is(NodeKind::Decay))
      extendTemporaries(cx, n.a, is_static);
    return;
  case NodeKind::Comma:
    return extendTemporaries(cx, n.b, is_static);
  case NodeKind::Conditional:
    if (n.isLValue())
      extendTemporaries(cx, n.b, is_static), extendTemporaries(cx, n.c, is_static);
    return;
  case NodeKind::InitList:
    // The initializer of a temporary is folded, which adds lists to the body.
    for (uint32_t i = 0; i != uint32_t(n.c); ++i)
      if (const NodeId value = cx.body().initsOf(n)[i].value; cx.typeOf(value)->isReference() ||
                                                              cx.node(value).is(NodeKind::InitList) ||
                                                              cx.node(value).is(NodeKind::Decay))
        extendTemporaries(cx, value, is_static);
    return;
  case NodeKind::CompoundLiteral: {
    auto *v = const_cast<Variable *>(as<Variable>(n.decl));
    if (!v->is_temporary)
      return;
    v->is_extended = true;
    cx.state->extends_destroyed |= !is_static && needsDestructor(v->type);
    if (is_static) {
      if (!v->extended_by()) {
        auto *by = const_cast<Variable *>(as<Variable>(cx.initialized_variable));
        Variable::Rare &rare = v->ownRare(u.arena);
        rare.extended_by = by, rare.temporary_number = by->ownRare(u.arena).num_temporaries++;
      }
      v->is_local = false;
      v->linkage = Linkage::None;
      v->tls = v->extended_by()->tls;
      v->is_defined = v->is_used = true;
      v->init = n.a;
      v->body = &cx.body();
    }
    if (n.a != NodeId::None)
      extendTemporaries(cx, n.a, is_static);
    if (is_static)
      v->has_dynamic_init = u.constants.needsDynamicInitialization(*v);
    return;
  }
  default:
    return;
  }
}

//===----------------------------------------------------------------------===//
// Implicit conversions
//===----------------------------------------------------------------------===//

NodeId Initialization::nullMemberPointer(const Cx &cx, NodeId e, QualType type, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const NodeId null = constantMemberPointer(cx, type, loc);
  return cx.node(e).is(NodeKind::IntConst) ? null : u.nodes.add(cx, NodeKind::Comma, type, loc, e, null);
}

NodeId Initialization::constantMemberPointer(const Cx &cx, QualType type, SourceLoc loc) {
  // No member is at -1; a function has two words.
  if (!type.element()->isFunction())
    return u.nodes.constant(cx, -1, type, loc);
  const NodeId n = u.nodes.add(cx, NodeKind::MemberConstant, type, loc, NodeId::None, NodeId(0));
  cx.node(n).decl = nullptr;
  return n;
}

NodeId Initialization::applyStandard(const Cx &cx, NodeId e, QualType to, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  to = to.unqualified();
  bool throws = true;
  if (cx.node(e).is(NodeKind::OverloadSet)) {
    Function *f = to->isBool() ? u.overloading.onlyFunction(cx, e) : u.overloading.functionOfType(cx, e, to);
    if (f && !to->isBool() && !u.overloading.checkAddress(cx, *f, e, to, loc))
      return Bad;
    if (!f || cx.failed())
      return cx.failed() ? Bad
                         : cx.fail(loc, "address of overloaded function does not match the type '" + u.print(to) + "'");
    e = u.operators.addressOfFunction(cx, *f, e, loc);
    if (e == Bad)
      return Bad;
    throws = !u.types.has_noexcept_types && !to->isBool() && to.element().isNoexcept() && !u.decls.isNoexcept(*f);
  }
  if (cx.node(e).is(NodeKind::String) && to->isPointer() && !to.element().isConst() && !to.element()->isVoid() &&
      cx.rejectsExtensions())
    return cx.fail(loc, "ISO C++11 does not allow conversion from string literal to '" + u.print(to) + "'");
  e = u.nodes.rvalue(cx, e);
  if (e == Bad)
    return Bad;
  const QualType from = cx.typeOf(e);
  if (!u.types.has_noexcept_types && throws && (to->isPointer() || to->isMemberPointer()) &&
      to.element()->isFunction() && to.element().isNoexcept() && from->kind == to->kind &&
      !from.element().isNoexcept() && !cx.failTo(loc, "target exception specification is not superset of source"))
    return Bad;
  if (from->canonical == to->canonical)
    return e;
  if (to->isMemberPointer()) {
    if (!from->isMemberPointer())
      return nullMemberPointer(cx, e, to, loc);
    if (from->params[0]->canonical != to->params[0]->canonical)
      return u.operators.adjustMemberPointer(cx, e, to, loc);
    return u.nodes.cast(cx, e, to);
  }
  if (to->isPointer() && from->isPointer() && u.overloading.isBaseOf(to.element(), from.element()))
    return u.operators.checkBaseAccess(cx, *from.element()->record, *to.element()->record, loc)
               ? u.overloading.pointerToBase(cx, e, to, loc)
               : Bad;
  if (to->isBool() && from->isMemberPointer())
    return u.nodes.add(cx, NodeKind::Cast, to, loc, e);
  return u.nodes.cast(cx, e, to);
}

NodeId Initialization::convertByFunction(const Cx &cx, NodeId e, const Conversion &c, QualType type, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  if (c.kind == Conversion::Standard)
    return applyStandard(cx, e, type, loc);
  if (c.is_ambiguous || !c.function)
    return cx.fail(loc, "conversion from '" + u.print(cx.typeOf(e)) + "' to '" + u.print(type) + "' is ambiguous");
  Function &f = *c.function;
  if (f.function_kind == FunctionKind::Constructor) {
    if (!u.classes.checkConcrete(cx, type, loc))
      return Bad;
    const NodeId value = constructWith(cx, f, type.unqualified(), {&e, 1}, loc, /*is_base=*/false, cx.locOf(e));
    placeConversion(cx, loc, e);
    return value;
  }
  if (!u.operators.checkAccess(cx, f, loc, cx.typeOf(e)->record))
    return Bad;
  NodeId value = u.operators.callMember(cx, f, e, {}, loc);
  placeConversion(cx, loc, e);
  if (value == Bad || type->isReference())
    return value;
  if (type->isRecord()) {
    // [over.best.ics]: the constructor that copies the result takes no other user-defined conversion.
    Cx nested = cx;
    nested.is_nested_conversion = true;
    return initializeDirect(nested, type, {&value, 1}, loc);
  }
  return applyStandard(cx, value, type, loc);
}

// What differs in the types of two pointers to functions or to members, or a function: ": different return type ...".
static std::string functionMismatch(Unit &u, QualType to, QualType from) {
  auto pair = [&](QualType a, QualType b) { return " ('" + u.print(a) + "' vs '" + u.print(b) + "')"; };
  if (to->isMemberPointer() && from->isMemberPointer() && !u.overloading.isSame(to->params[0], from->params[0]))
    return ": different classes" + pair(to->params[0], from->params[0]);
  for (QualType *t : {&to, &from})
    if ((*t)->isPointer() || (*t)->isMemberPointer())
      *t = t->element();
  if (!to->isFunction() || !from->isFunction() || to->is_variadic != from->is_variadic)
    return "";
  if (to->params.size() != from->params.size())
    return ": different number of parameters (" + std::to_string(to->params.size()) + " vs " +
           std::to_string(from->params.size()) + ")";
  for (size_t i = 0; i != to->params.size(); ++i)
    if (!u.overloading.isSame(to->params[i], from->params[i]))
      return ": type mismatch at " + ordinal(i) + " parameter" + pair(to->params[i], from->params[i]);
  if (!u.overloading.isSame(to.element(), from.element()))
    return ": different return type" + pair(to.element(), from.element());
  if (to->method_quals != from->method_quals) {
    auto text = [](unsigned quals) { return quals ? "'" + qualifiersOf(quals, 0) + "'" : std::string("unqualified"); };
    return ": different qualifiers (" + text(to->method_quals) + " vs " + text(from->method_quals) + ")";
  }
  return to.isNoexcept() && !from.isNoexcept() ? ": different exception specifications" : "";
}

std::string Initialization::conversionProblem(const Cx &cx, const char *what, QualType type, NodeId e) {
  const QualType from = u.overloading.shownType(cx, e);
  const std::string to_type = "'" + u.print(type) + "'", from_type = "'" + u.print(from) + "'";
  enum { Assign, Initialize, Pass, Return, Other } use = Other;
  const std::string_view w = what;
  if (w.starts_with("assigning"))
    use = Assign;
  else if (w.starts_with("initializing"))
    use = Initialize;
  else if (w.starts_with("passing"))
    use = Pass;
  else if (w.starts_with("returning"))
    use = Return;
  if (use == Other)
    return w.starts_with("converting to")
               ? "value of type " + from_type + " is not implicitly convertible to " + to_type
               : std::string(what) + " " + to_type + " with an expression of type " + from_type;
  const bool to_pointer = type->isPointer(), from_pointer = from->isPointer();
  const char *problem = nullptr;
  if (to_pointer && from_pointer && !type.element()->isVoid() && !from.element()->isVoid())
    problem = type.element()->isFunction() && from.element()->isFunction() ? "incompatible function pointer types "
                                                                           : "incompatible pointer types ";
  else if (to_pointer && from->isInteger())
    problem = "incompatible integer to pointer conversion ";
  else if (from_pointer && type->isInteger())
    problem = "incompatible pointer to integer conversion ";
  const std::string start = problem ? problem : "", kind = problem ? "" : "incompatible ";
  const bool is_c = !u.options.lang.isCXX();
  if (is_c && use == Initialize)
    return start + "initializing " + to_type + " with an expression of " + kind + "type " + from_type;
  if (is_c && use == Pass)
    return start + "passing " + from_type + " to parameter of " + kind + "type " + to_type;
  if (is_c && use == Return)
    return start + "returning " + from_type + " from a function with " + kind + "result type " + to_type;
  if (from->kind == TypeKind::Overload && (type->isPointer() || type->isMemberPointer()) &&
      type.element()->isFunction() && !u.overloading.overloadsOf(cx, e).decls.empty())
    return "address of overloaded function '" + std::string(u.overloading.overloadsOf(cx, e).decls[0]->name->name) +
           (u.overloading.functionOfType(cx, e, type)
                ? "' is ambiguous"
                : "' does not match required type '" + u.print(type.element()) + "'");
  const std::string mismatch = is_c ? "" : functionMismatch(u, type, from);
  const bool is_lvalue = cx.node(e).isLValue() || (from->isFunction() && cx.typeOf(e)->kind == TypeKind::Overload);
  if (use != Assign) {
    if (type->isRecord() || from->isRecord())
      return use == Return ? "no viable conversion from returned value of type " + from_type +
                                 " to function return type " + to_type
                           : "no viable conversion from " + from_type + " to " + to_type;
    const char *const object = use == Initialize ? "a variable" : use == Pass ? "a parameter" : "return object";
    return std::string("cannot initialize ") + object + " of type " + to_type + " with an " +
           (is_lvalue ? "lvalue" : "rvalue") + " of type " + from_type + mismatch;
  }
  if (to_pointer && from_pointer && u.overloading.isSameUnqualified(type.element(), from.element()))
    return "assigning to " + to_type + " from " + from_type + " discards qualifiers";
  return problem ? start + "assigning to " + to_type + " from " + from_type
                 : "assigning to " + to_type + " from incompatible type " + from_type + mismatch;
}

NodeId Initialization::noConversion(const Cx &cx, NodeId e, QualType type, const char *what, SourceLoc loc) {
  return cx.failed() ? Bad : cx.fail(loc, conversionProblem(cx, what, type, e));
}

NodeId Initialization::convertCopy(const Cx &cx, QualType type, NodeId e, const char *what, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  if (type->isReference())
    return bindReference(cx, type, e, loc);
  if (cx.node(e).is(NodeKind::BracedList))
    return initializeList(cx, type, e, InitKind::Copy, loc);
  type = type.unqualified();
  if (type->kind == TypeKind::Atomic)
    type = type.element();
  const QualType from = cx.typeOf(e);
  if (type->isRecord()) {
    if (!u.nodes.requireComplete(cx, type, loc) || !u.classes.checkConcrete(cx, type, loc))
      return Bad;
    if (from->isRecord() && (from->record == type->record || u.overloading.isBaseOf(type, from)))
      return copyClass(cx, type, e, loc);
  } else if (type->isArithmetic() && !type->isEnum() && from->isArithmetic() &&
             !(from->isEnum() && from->enumeration->is_scoped)) {
    if (from->isComplex() && !type->isComplex() && !type->isBool())
      return cx.fail(loc, "implicit conversion from '" + u.print(from) + "' to '" + u.print(type) +
                              "' is not permitted in C++");
    return u.nodes.cast(cx, u.nodes.rvalue(cx, e), type);
  } else if (type->isArray() || type->isFunction()) {
    return noConversion(cx, e, type, what, loc);
  }
  const Conversion c = u.overloading.conversionTo(cx, e, type);
  if (!c)
    return noConversion(cx, e, type, what, loc);
  const NodeId value = convertByFunction(cx, e, c, type, loc);
  const bool is_dropped = value != Bad && c.function && c.function->function_kind == FunctionKind::Constructor;
  return is_dropped && !checkDroppedCopy(cx, *type->record, false, loc) ? Bad : value;
}

// What was chosen at `loc` converts `e`.
void Initialization::placeConversion(const Cx &cx, SourceLoc loc, NodeId e) {
  if (u.references)
    u.references->placeConversion(cx, loc, cx.locOf(e));
}

// Before C++17 the constructor that would copy a temporary has to be there, though nothing calls it.
bool Initialization::checkDroppedCopy(const Cx &cx, const Record &r, bool is_const, SourceLoc loc) {
  if (u.since(LangOptions::CXX17) || (!r.has_user_constructor && r.is_trivially_copyable))
    return true;
  auto *const f = const_cast<Function *>(u.classes.selectSpecial(cx, r, SpecialMember::MoveConstructor, is_const));
  if (!f)
    return true;
  if (!u.operators.noteUse(cx, *f, loc))
    return false;
  u.operators.noteDropped(cx, *f, loc);
  return true;
}

NodeId Initialization::copyClass(const Cx &cx, QualType type, NodeId e, SourceLoc loc, bool with_explicit) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  Record &r = *type->record;
  if (!n.isLValue() && n.type->record == &r) {
    // The value is the new object, which is not const for that.
    cx.node(e).type = type.unqualified();
    return checkDroppedCopy(cx, r, n.type.isConst(), loc) ? e : Bad;
  }
  if (n.type->record == &r && !r.has_user_constructor && r.is_trivially_copyable && r.is_passed_as_bytes) {
    const SpecialMember kind = n.isXValue() ? SpecialMember::MoveConstructor : SpecialMember::CopyConstructor;
    const Function *f = u.classes.selectSpecial(cx, r, kind, n.type.isConst());
    if (f && f->is_trivial && !f->is_deleted && !n.type.isVolatile()) {
      u.operators.noteDropped(cx, *f, loc);
      return u.nodes.add(cx, NodeKind::Load, type.unqualified(), loc, e);
    }
  }
  if (cx.copied_class == &r)
    return cx.follow(loc, "no matching constructor for initialization of '" + u.print(type) + "'", {type});
  Cx inner = cx;
  inner.copied_class = &r;
  const NodeId value = constructFrom(inner, type, {&e, 1}, with_explicit, loc);
  if (!with_explicit)
    placeConversion(cx, loc, e);
  return value;
}

NodeId Initialization::failToBind(const Cx &cx, QualType type, NodeId e, SourceLoc loc) {
  const QualType target = type.element(), from = u.overloading.shownType(cx, e);
  const bool is_lvalue = (cx.node(e).isLValue() && !cx.node(e).isXValue()) || from->isFunction();
  const bool is_related = u.overloading.isReferenceRelated(target, from);
  const std::string to = "reference to type '" + u.print(target) + "' ", what = " of type '" + u.print(from) + "'";
  if (type->isLValueReference() && (!Classes::isTopConst(target) || target.isVolatile())) {
    if (isBitField(cx, e) && is_related)
      return cx.fail(loc, cx.node(e).is(NodeKind::Element) ? "non-const reference cannot bind to vector element"
                                                           : "non-const reference cannot bind to bit-field");
    if (is_lvalue && is_related)
      return cx.fail(loc, "binding reference of type '" + u.print(target) + "' to value" + what + " drops " +
                              (Classes::isTopConst(from) && !Classes::isTopConst(target) ? "'const'" : "'volatile'") +
                              " qualifier");
    return cx.fail(loc, (Classes::isTopConst(target) ? "volatile lvalue " : "non-const lvalue ") + to +
                            "cannot bind to a " +
                            (is_lvalue ? "value of unrelated type '" + u.print(from) + "'" : "temporary" + what));
  }
  if (type->kind == TypeKind::RValueReference && is_lvalue && is_related)
    return cx.fail(loc, "rvalue " + to + "cannot bind to lvalue" + what);
  if (from->isRecord() || target->isRecord())
    return cx.fail(loc, "no viable conversion from '" + u.print(from) + "' to '" + u.print(target) + "'");
  return cx.fail(loc, to + "could not bind to an " + (is_lvalue ? "lvalue" : "rvalue") + what);
}

NodeId Initialization::bindReference(const Cx &cx, QualType type, NodeId e, SourceLoc loc, bool with_explicit) {
  if (e == Bad)
    return Bad;
  const QualType target = type.element();
  auto address = [&](NodeId object) { return u.nodes.cast(cx, addressOfObject(cx, object, loc), type); };
  if (cx.node(e).is(NodeKind::Designator))
    e = cx.node(e).a;
  if (cx.node(e).is(NodeKind::BracedList)) {
    const SmallVector<NodeId> items = listOf(cx, e);
    if (items.size() == 1 && !cx.node(items[0]).is(NodeKind::BracedList) &&
        !cx.node(items[0]).is(NodeKind::Designator) &&
        (cx.typeOf(items[0])->kind == TypeKind::Overload
             ? target->isFunction()
             : u.overloading.isReferenceRelated(target, cx.typeOf(items[0]))))
      return bindReference(cx, type, items[0], loc);
    if (type->isLValueReference() && (!Classes::isTopConst(target) || target.isVolatile()))
      return cx.fail(loc, std::string(Classes::isTopConst(target) ? "volatile" : "non-const") +
                              " lvalue reference to type '" + u.print(target) +
                              "' cannot bind to an initializer list temporary");
    QualType object_type = u.types.unqualified(target);
    NodeId value = initializeList(cx, object_type, e, with_explicit ? InitKind::Direct : InitKind::Copy, loc);
    if (cx.failed())
      return Bad;
    if (value == NodeId::None)
      value = u.nodes.add(cx, NodeKind::InitList, object_type, loc, NodeId::None, NodeId(0), NodeId(0));
    return address(materialize(cx, value, loc));
  }
  with_explicit |= cx.is_copied_directly;
  Conversion c;
  // Also functions for a temporary compete, unlike in the choice of an overload.
  if ((with_explicit || !cx.is_nested_conversion) && cx.typeOf(e)->isRecord() &&
      !u.overloading.isReferenceRelated(target, cx.typeOf(e))) {
    c = u.overloading.userConversion(cx, e, type, with_explicit);
    if (!c && !cx.failed() && type->isLValueReference() && target.isConst())
      c = u.overloading.userConversion(cx, e, u.types.referenceTo(target, true), with_explicit);
  }
  if (!c)
    c = u.overloading.conversionTo(cx, e, type);
  if (!c || cx.failed())
    return cx.failed() ? Bad : failToBind(cx, type, e, loc);
  if (cx.node(e).is(NodeKind::OverloadSet)) {
    if (target->isFunction()) {
      Function *f = u.overloading.functionOfType(cx, e, target);
      const NodeId pointer =
          u.overloading.checkAddress(cx, *f, e, target, loc) ? u.operators.addressOfFunction(cx, *f, e, loc) : Bad;
      return pointer == Bad ? Bad : u.nodes.cast(cx, pointer, type);
    }
    return address(materialize(cx, convertByFunction(cx, e, c, u.types.unqualified(target), loc), loc));
  }
  const QualType from = cx.typeOf(e);
  if (c.kind == Conversion::User) {
    if (c.is_ambiguous || !c.function)
      return cx.fail(loc, "reference initialization of type '" + u.print(type) + "' with initializer of type '" +
                              u.print(from) + "' is ambiguous");
    const bool is_constructor = c.function->function_kind == FunctionKind::Constructor;
    if (is_constructor && !u.classes.checkConcrete(cx, target, loc))
      return Bad;
    NodeId value = is_constructor ? constructWith(cx, *c.function, u.types.unqualified(target), {&e, 1}, loc,
                                                  /*is_base=*/false, cx.locOf(e))
                                  : u.operators.buildCall(cx, *c.function, e, {}, loc);
    placeConversion(cx, loc, e);
    if (cx.failed())
      return Bad;
    if (target->isFunction() && cx.node(value).isLValue())
      return u.nodes.cast(cx, u.nodes.rvalue(cx, value), type);
    // What a function returns is not copied to lose its const.
    const QualType made = c.function->type.element(), object = made && made->isReference() ? made.element() : made;
    if (c.function->function_kind == FunctionKind::Conversion && (made->isReference() || made->isRecord()) &&
        u.overloading.isReferenceRelated(target, object) && !u.overloading.isReferenceCompatible(target, object))
      return cx.fail(loc, "no viable conversion from '" + u.print(from) + "' to '" + u.print(target) + "'");
    if (!u.overloading.isReferenceCompatible(target, cx.typeOf(value)))
      value = convertCopy(cx, u.types.unqualified(target), value, "converting to", loc);
    if (value == Bad)
      return Bad;
    e = value;
  } else if (!u.overloading.isReferenceCompatible(target, from) || isBitField(cx, e)) {
    if (type->isLValueReference() && (!Classes::isTopConst(target) || target.isVolatile()))
      return failToBind(cx, type, e, loc);
    // A temporary with the converted value.
    NodeId value = convertCopy(cx, u.types.unqualified(target), e, "converting to", loc);
    return address(materialize(cx, value, loc));
  }
  if (cx.typeOf(e)->isFunction())
    return u.nodes.cast(cx, u.nodes.rvalue(cx, e), type);
  if (!cx.node(e).isLValue()) {
    if (cx.typeOf(e)->isScalar() && cx.typeOf(e)->canonical != target->canonical)
      e = u.nodes.cast(cx, e, target);
    e = materialize(cx, e, loc);
    if (e == Bad)
      return Bad;
  }
  if (target->isRecord() && cx.typeOf(e)->record != target->record) {
    if (!u.operators.checkBaseAccess(cx, *cx.typeOf(e)->record, *target->record, loc))
      return Bad;
    e = u.overloading.toBase(cx, e, *target->record, loc);
  }
  return address(e);
}

NodeId Initialization::contextualBool(const Cx &cx, NodeId e) {
  if (e == Bad || u.nodes.isOpen(cx, e))
    return e;
  const SourceLoc loc = cx.locOf(e);
  const QualType bool_type = u.types.get(TypeKind::Bool);
  if (cx.typeOf(e)->isRecord()) {
    const Conversion c = u.overloading.userConversion(cx, e, bool_type, /*with_explicit=*/true);
    if (!c)
      return cx.failed() ? Bad
                         : cx.fail(loc, "value of type '" + u.print(cx.typeOf(e)) +
                                            "' is not contextually convertible to 'bool'");
    return convertByFunction(cx, e, c, bool_type, loc);
  }
  if (cx.node(e).is(NodeKind::BracedList)) {
    const SmallVector<NodeId> items = listOf(cx, e);
    if (items.size() == 1)
      return contextualBool(cx, items[0]);
  }
  const QualType type = cx.typeOf(e);
  if (type->isEnum() && type->enumeration->is_scoped)
    return cx.fail(loc, "value of type '" + u.print(type) + "' is not contextually convertible to 'bool'");
  e = u.nodes.rvalue(cx, e);
  if (cx.failed())
    return Bad;
  if (!cx.typeOf(e)->isScalar())
    return cx.fail(loc, "value of type '" + u.print(cx.typeOf(e)) + "' is not contextually convertible to 'bool'");
  if (cx.typeOf(e)->isBool())
    return e;
  return cx.typeOf(e)->isMemberPointer() ? u.nodes.add(cx, NodeKind::Cast, bool_type, loc, e)
                                         : u.nodes.cast(cx, e, bool_type);
}

//===----------------------------------------------------------------------===//
// Constructors
//===----------------------------------------------------------------------===//

bool Initialization::convertArguments(const Cx &cx, Function &f, std::span<const NodeId> args, SmallVector<NodeId> &out,
                                      SourceLoc loc) {
  const size_t num_params = f.type->params.size() - as<Fn>(f).numSizes(), begin = out.size();
  for (size_t i = 0; i != std::max(args.size(), num_params); ++i) {
    if (i == num_params && !u.builtins.addObjectSizes(cx, as<Fn>(f), out, begin, loc))
      return false;
    out.push_back(i >= args.size() ? u.decls.defaultArgument(cx, as<Fn>(f), i, loc)
                  : i < num_params ? passedArgument(cx, f.type.raw()->params[i], args[i])
                                   : variadicArgument(cx, args[i]));
    if (out.back() == Bad)
      return false;
    if (i >= args.size())
      noteTemporary(cx, f.type.raw()->params[i], loc);
  }
  if (args.size() <= num_params && !u.builtins.addObjectSizes(cx, as<Fn>(f), out, begin, loc))
    return false;
  return !cx.failed();
}

void Initialization::noteTemporary(const Cx &cx, QualType type, SourceLoc loc) {
  if (type->isRecord() && u.classes.useDestructor(cx, *type->record, loc) && !cx.is_unevaluated)
    cx.state->num_temporaries += needsDestructor(type);
}

NodeId Initialization::passedArgument(const Cx &cx, QualType type, NodeId e) {
  if (e == Bad)
    return Bad;
  const SourceLoc loc = cx.locOf(e);
  e = convertCopy(cx, type, e, "passing to a parameter of type", loc);
  if (e != Bad)
    noteTemporary(cx, type, loc);
  return e;
}

NodeId Initialization::variadicArgument(const Cx &cx, NodeId e) {
  if (e == Bad)
    return Bad;
  const SourceLoc loc = cx.locOf(e);
  if (cx.typeOf(e)->isRecord()) {
    const Record &r = *cx.typeOf(e)->record;
    if (cx.is_unevaluated)
      return e;
    // [expr.call]: a deleted constructor counts as trivial, unless a member or base makes it non-trivial.
    if (!(r.nontrivial_members & (bitOf(SpecialMember::CopyConstructor) | bitOf(SpecialMember::MoveConstructor) |
                                  bitOf(SpecialMember::Destructor))))
      return copyClass(cx, cx.typeOf(e).unqualified(), e, loc);
    return cx.fail(loc,
                   "cannot pass object of non-trivial type '" + u.print(cx.typeOf(e)) + "' through variadic function");
  }
  e = u.nodes.rvalue(cx, e);
  if (cx.failed())
    return Bad;
  if (cx.typeOf(e)->isInteger())
    return u.nodes.promote(cx, e);
  if (cx.typeOf(e)->isFloat() && cx.typeOf(e)->kind <= TypeKind::Float)
    return u.nodes.cast(cx, e, u.types.get(TypeKind::Double));
  if (cx.typeOf(e)->kind == TypeKind::NullPtr)
    return u.nodes.cast(cx, e, u.types.pointerTo(u.types.voidType()));
  if (cx.typeOf(e)->isVoid() || !u.nodes.requireComplete(cx, cx.typeOf(e), loc))
    return cx.fail(loc, "argument type '" + u.print(cx.typeOf(e)) + "' is incomplete");
  return e;
}

NodeId Initialization::constructWith(const Cx &cx, Function &f, QualType type, std::span<const NodeId> args,
                                     SourceLoc loc, bool is_base, SourceLoc call_loc) {
  if (std::ranges::find(args, Bad) != args.end())
    return Bad;
  if (!call_loc)
    call_loc = loc;
  if (f.is_deleted)
    return u.operators.failDeleted(cx, f, loc);
  if (!u.operators.checkAccess(cx, f, loc))
    return Bad;
  // Before C++17 the copy of what a conversion function returns is dropped, too, but not for a base.
  const bool is_copy = f.special == SpecialMember::CopyConstructor || f.special == SpecialMember::MoveConstructor;
  if (is_copy && args.size() == 1 && !is_base && !u.since(LangOptions::CXX17))
    if (const Conversion c = conversionToValue(cx, args[0], type); c || cx.failed())
      return cx.failed() ? Bad : copyClass(cx, type, convertByFunction(cx, args[0], c, type, loc), loc);
  if (f.is_trivial && args.size() == 1) {
    NodeId e = args[0];
    if (!cx.node(e).isLValue() && cx.typeOf(e)->isRecord() && cx.typeOf(e)->record == type->record)
      return e;
    if (cx.typeOf(e)->isRecord() &&
        (cx.typeOf(e)->record == type->record || u.overloading.isBaseOf(type, cx.typeOf(e)))) {
      e = objectOf(cx, e, loc);
      if (e != Bad && cx.typeOf(e)->record != type->record)
        e = u.operators.checkBaseAccess(cx, *cx.typeOf(e)->record, *type->record, loc)
                ? u.overloading.toBase(cx, e, *type->record, loc)
                : Bad;
      if (e == Bad)
        return Bad;
      u.operators.noteDropped(cx, f, loc);
      return u.nodes.add(cx, NodeKind::Load, type.unqualified(), loc, e);
    }
  }
  SmallVector<NodeId> converted;
  if (!convertArguments(cx, f, args, converted, call_loc))
    return Bad;
  // A conversion function makes the object that is copied.
  if (f.is_trivial && args.size() == 1 && cx.typeOf(args[0])->isRecord() && f.type->params[0]->isReference()) {
    u.operators.noteDropped(cx, f, loc);
    return u.nodes.add(cx, NodeKind::Load, type.unqualified(), loc, referTo(cx, converted[0], loc));
  }
  if (!u.operators.noteUse(cx, f, loc))
    return Bad;
  const uint32_t first = cx.body().lists.extend(converted.size());
  std::copy(converted.begin(), converted.end(), cx.body().lists.begin() + first);
  NodeId r =
      u.nodes.add(cx, NodeKind::Construct, type.unqualified(), call_loc, NodeId(first), NodeId(converted.size()));
  cx.node(r).decl =
      f.inherited() && converted.size() > f.type->params.size() ? &u.classes.passingOn(cx, f, converted) : &f;
  return u.operators.isImmediateCall(cx, f) ? u.constants.evaluateImmediate(cx, r, loc) : r;
}

void Initialization::constructorsOf(const Record &r, SmallVector<Decl *> &out) {
  Class &c = as<Class>(const_cast<Record &>(r));
  u.decls.complete(c);
  SmallVector<Decl *> all;
  u.lookup.constructorsOf(c, all);
  std::ranges::copy_if(all, std::back_inserter(out), [](const Decl *d) { return !d->is_hidden; });
}

Conversion Initialization::conversionToValue(const Cx &cx, NodeId e, QualType type) {
  // No class is converted to itself or a base by a function.
  if (e == Bad || !cx.typeOf(e)->isRecord() || u.overloading.isReferenceRelated(type, cx.typeOf(e)) ||
      !u.decls.complete(as<Class>(*cx.typeOf(e)->record)) || cx.failed())
    return {};
  SmallVector<Decl *> functions;
  u.overloading.collectConversions(cx, *cx.typeOf(e)->record, functions);
  if (functions.empty())
    return {};
  const Conversion c = u.overloading.userConversion(cx, e, type, /*with_explicit=*/true, /*only_values=*/true);
  return c.function && c.function->function_kind == FunctionKind::Conversion ? c : Conversion();
}

NodeId Initialization::constructFrom(const Cx &cx, QualType type, std::span<const NodeId> args, bool with_explicit,
                                     SourceLoc loc, bool is_base) {
  if (std::ranges::find(args, Bad) != args.end())
    return Bad;
  if (!u.nodes.requireComplete(cx, type, loc) || !u.classes.checkConcrete(cx, type, loc))
    return Bad;
  SmallVector<Decl *> constructors;
  constructorsOf(*type->record, constructors);
  Function *f =
      u.overloading.resolve(cx, constructors, NodeId::None, args, {}, with_explicit, "", loc, type.unqualified());
  // As in clang, T({x, y}) does not copy the object that the list makes, unless the constructor is deleted. That of
  // T({x}) can be x itself.
  if (f && !f->is_deleted && !cx.failed() && !is_base && !args.empty() && cx.node(args[0]).is(NodeKind::BracedList) &&
      (f->special == SpecialMember::CopyConstructor || f->special == SpecialMember::MoveConstructor)) {
    const SmallVector<NodeId> items = listOf(cx, args[0]);
    if (items.size() != 1 || !u.overloading.isReferenceRelated(type, cx.typeOf(items[0])))
      return initializeList(cx, type, args[0], InitKind::Copy, loc);
  }
  if (!f || cx.failed())
    return Bad;
  std::optional<Cx> changed;
  return constructWith(u.overloading.argumentsOf(cx, *f, args, with_explicit, changed), *f, type, args, loc, is_base,
                       with_explicit || args.empty() ? loc : cx.locOf(args[0]));
}

Function *Initialization::listConstructor(const Cx &cx, Record &r, NodeId list, bool with_explicit, bool &is_ambiguous,
                                          bool *takes_list, InitKind kind) {
  SmallVector<Decl *> all, for_lists;
  constructorsOf(r, all);
  for (Decl *d : all) {
    const Function *f = u.overloading.signatureOf(*targetOf(d));
    if (f && takesInitializerList(*f))
      for_lists.push_back(d);
  }
  is_ambiguous = false;
  SmallVector<Candidate> candidates;
  if (!for_lists.empty()) {
    u.overloading.addCandidates(cx, for_lists, NodeId::None, {&list, 1}, {}, with_explicit, candidates);
    if (!candidates.empty() && !cx.failed()) {
      if (takes_list)
        *takes_list = true;
      const Candidate *best = u.overloading.bestCandidate(candidates, is_ambiguous);
      return best ? best->function : nullptr;
    }
  }
  if (takes_list)
    *takes_list = false;
  const SmallVector<NodeId> items = listOf(cx, list);
  u.overloading.addCandidates(cx, all, NodeId::None, items, {}, with_explicit, candidates, /*is_address=*/false,
                              /*is_copy_list=*/kind == InitKind::Copy);
  // {{...}} does not make an object of the class to copy it.
  if (items.size() == 1 && cx.node(items[0]).is(NodeKind::BracedList))
    erase_if(candidates, [&](const Candidate &c) {
      // A(...) takes the item as a variadic argument.
      if (c.function->type->params.empty())
        return false;
      QualType p = c.function->type->params[0];
      if (p->isReference())
        p = p.element();
      return p->isRecord() && p->record == &r && c.conversions[0].kind == Conversion::User;
    });
  if (candidates.empty() || cx.failed())
    return nullptr;
  const Candidate *best = u.overloading.bestCandidate(candidates, is_ambiguous);
  return best ? best->function : nullptr;
}

//===----------------------------------------------------------------------===//
// Values without arguments
//===----------------------------------------------------------------------===//

bool Initialization::hasDefaultValue(const Cx &cx, QualType type) {
  type = elementOf(type);
  if (!type->isRecord() || !u.decls.complete(as<Class>(*type->record)))
    return false;
  const Record &r = *type->record;
  const Function *f = u.classes.selectSpecial(cx, r, SpecialMember::DefaultConstructor, false);
  if (f && (!f->is_defaulted || f->is_defaulted_later))
    return true;
  if (!f)
    return r.has_user_constructor;
  for (const Field *field : r.fields)
    if (!Classes::hasInitializer(*field) && !field->is_mutable && !hasDefaultValue(cx, field->type) &&
        (field->name || field->is_anonymous))
      return r.is_union && r.has_field_initializer;
  for (const BaseClass &b : r.bases)
    if (!hasDefaultValue(cx, b.record->type))
      return false;
  return true;
}

NodeId Initialization::initializeDefault(const Cx &cx, QualType type, SourceLoc loc) {
  if (type->isArray()) {
    NodeId value = initializeDefault(cx, type.element(), loc);
    if (value == NodeId::None || value == Bad)
      return value;
    if (type->is_unbounded)
      return cx.fail(loc, "definition of variable with array type needs an explicit size or an initializer");
    return u.nodes.add(cx, NodeKind::Fill, u.types.unqualified(type), loc, value);
  }
  if (!type->isRecord())
    return NodeId::None;
  if (!u.nodes.requireComplete(cx, type, loc) || !u.classes.checkConcrete(cx, type, loc))
    return Bad;
  if (type->record->has_trivial_default_constructor && !type->record->has_user_constructor)
    return NodeId::None;
  NodeId value = constructFrom(cx, u.types.unqualified(type), {}, /*with_explicit=*/true, loc);
  if (value != Bad && cx.node(value).is(NodeKind::Construct) && as<Function>(cx.node(value).decl)->is_trivial)
    return NodeId::None;
  return value;
}

NodeId Initialization::zeroValue(const Cx &cx, QualType type, SourceLoc loc) {
  type = u.types.unqualified(type);
  if (type->isMemberPointer())
    return constantMemberPointer(cx, type, loc);
  if (type->isScalar() && !type->isComplex())
    return u.nodes.cast(cx, u.nodes.constant(cx, 0, u.types.intType(), loc), type);
  if (type->isAggregate() && hasMemberPointer(type))
    return zeroWithMemberPointers(cx, type, loc);
  return u.nodes.add(cx, NodeKind::InitList, type, loc, NodeId::None, NodeId(cx.body().inits.size()), NodeId(0));
}

bool Initialization::hasMemberPointer(QualType type) {
  type = elementOf(type);
  if (type->isMemberPointer())
    return !type.element()->isFunction();
  if (!type->isRecord() || type->record->is_union)
    return false;
  for (const Field *f : type->record->fields)
    if (hasMemberPointer(f->type))
      return true;
  for (const BaseClass &b : type->record->bases)
    if (hasMemberPointer(b.record->type))
      return true;
  return false;
}

bool Initialization::needsClearing(const Record &r, const Field &f) {
  return r.is_union && f.index && hir::hasMemberPointer(r.type);
}

NodeId Initialization::clearedMember(const Cx &cx, const Field &f, SourceLoc loc) {
  const NodeId list = initList(cx, f.type, {}, loc);
  cx.node(list).extra = ZeroFirst;
  return list;
}

NodeId Initialization::zeroWithMemberPointers(const Cx &cx, QualType type, SourceLoc loc) {
  std::vector<Init> entries;
  auto visit = [&](auto &self, QualType t, uint64_t offset) -> void {
    if (!hasMemberPointer(t))
      return;
    if (t->isArray()) {
      for (uint64_t i = 0; i != t->count; ++i)
        self(self, t.element(), offset + i * sizeOf(t.element()));
    } else if (t->isRecord()) {
      for (const BaseClass &b : t->record->bases)
        self(self, b.record->type, offset + b.offset);
      for (const Field *f : t->record->fields)
        self(self, f->type, offset + f->offset);
    } else {
      entries.push_back({offset, constantMemberPointer(cx, t.unqualified(), loc), nullptr});
    }
  };
  visit(visit, type, 0);
  return initList(cx, type, entries, loc);
}

NodeId Initialization::initList(const Cx &cx, QualType type, std::span<const Init> entries, SourceLoc loc,
                                NodeId object) {
  const uint32_t first = cx.body().inits.extend(entries.size());
  std::copy(entries.begin(), entries.end(), cx.body().inits.begin() + first);
  return u.nodes.add(cx, NodeKind::InitList, u.types.unqualified(type), loc, object, NodeId(first),
                     NodeId(entries.size()));
}

NodeId Initialization::failExplicit(const Cx &cx, QualType type, SourceLoc loc) {
  return cx.fail(loc, "chosen constructor is explicit in copy-initialization of '" + u.print(type) + "'");
}

NodeId Initialization::initializeValue(const Cx &cx, QualType type, SourceLoc loc) {
  if (type->isReference())
    return cx.fail(loc, "reference to type '" + u.print(type.element()) + "' requires an initializer");
  if (type->isArray()) {
    const QualType element = elementOf(type);
    if (!element->isRecord())
      return zeroValue(cx, type, loc);
    NodeId value = initializeValue(cx, type.element(), loc);
    if (value == Bad)
      return Bad;
    if (cx.node(value).is(NodeKind::InitList))
      return zeroValue(cx, type, loc);
    return u.nodes.add(cx, NodeKind::Fill, u.types.unqualified(type), loc, value);
  }
  if (!type->isRecord())
    return zeroValue(cx, type, loc);
  if (!u.nodes.requireComplete(cx, type, loc) || !u.classes.checkConcrete(cx, type, loc))
    return Bad;
  const Record &r = *type->record;
  const Function *f = u.classes.selectSpecial(cx, r, SpecialMember::DefaultConstructor, false);
  if (f && f->is_trivial && !f->is_deleted) {
    if (!u.operators.checkAccess(cx, *f, loc))
      return Bad;
    u.operators.noteDropped(cx, *f, loc);
    return zeroValue(cx, type, loc);
  }
  NodeId value = constructFrom(cx, u.types.unqualified(type), {}, /*with_explicit=*/true, loc);
  // [dcl.init.general]/9: the object is zeroed if the class has a default constructor that is not user-provided, also
  // if its constraints are not satisfied and that of a base is selected.
  auto is_provided = [](const Function &g) { return !g.is_defaulted || g.is_defaulted_later; };
  bool is_zeroed = f && !is_provided(*f);
  if (f && f->inherited()) {
    SmallVector<Decl *> constructors;
    constructorsOf(r, constructors);
    is_zeroed = std::ranges::any_of(constructors, [&](const Decl *d) {
      const auto *const g = d->kind == DeclKind::Function ? as<Function>(d) : nullptr;
      return g && !g->inherited() && g->special == SpecialMember::DefaultConstructor && !is_provided(*g);
    });
  }
  if (value != Bad && is_zeroed && cx.node(value).is(NodeKind::Construct))
    cx.node(value).extra |= ZeroFirst;
  return value;
}

//===----------------------------------------------------------------------===//
// Values with arguments
//===----------------------------------------------------------------------===//

NodeId Initialization::initialize(const Cx &cx, QualType &type, NodeId e, InitKind kind, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  if (type->is_dependent || u.nodes.isOpen(cx, e))
    return u.nodes.open(cx, loc);
  NodeId value;
  if (type->isReference())
    value = bindReference(cx, type, e, loc, /*with_explicit=*/kind == InitKind::Direct);
  else if (type->isArray())
    value = initializeArray(cx, type, e, loc);
  else if (cx.node(e).is(NodeKind::BracedList))
    value = initializeList(cx, type, e, kind, loc, /*is_whole_variable=*/true);
  else
    value = convertCopy(cx, type, e, "initializing", loc);
  // A pointer to a part of a temporary does not extend its life.
  if (value != Bad && cx.initialized_variable && value != NodeId::None && !type->isPointer())
    extendTemporaries(cx, value, !as<Variable>(cx.initialized_variable)->is_local);
  return value;
}

NodeId Initialization::failString(const Cx &cx, QualType element, QualType own, SourceLoc loc) {
  if (!element->isBuiltinInteger() || element->isBool())
    return cx.fail(loc, "array initializer must be an initializer list");
  if (sizeOf(element) == 1)
    return cx.fail(loc, own->kind == TypeKind::Char ? "initializing 'char8_t' array with plain string literal"
                                                    : "initializing char array with wide string literal");
  return cx.fail(loc, sizeOf(own) == 1 ? "initializing wide char array with non-wide string literal"
                                       : "initializing wide char array with incompatible wide string literal");
}

NodeId Initialization::initializeArray(const Cx &cx, QualType &type, NodeId e, SourceLoc loc, bool is_braced) {
  if (e == Bad)
    return Bad;
  const bool is_variable = isVariable(type);
  if (is_variable && (u.options.lang.isCXX() || !cx.node(e).is(NodeKind::BracedList) || !listOf(cx, e).empty()))
    return cx.fail(loc, "variable-sized object may not be initialized");
  if (u.overloading.isStringForArray(cx, type, e))
    return stringInitializer(cx, type, retypeString(cx, e, type.element()));
  if (!cx.node(e).is(NodeKind::BracedList)) {
    const Node n = cx.node(e);
    // The array of a lambda or of a constant that is copied.
    if (n.type->isArray() && !n.isLValue())
      return e;
    const QualType element = type.element();
    if (n.is(NodeKind::String))
      return failString(cx, element, n.type.element(), loc);
    return cx.fail(loc, "array initializer must be an initializer list" +
                            std::string(element->isInteger() && sizeOf(element) == 1 ? " or string literal" : ""));
  }
  const SmallVector<NodeId> items = listOf(cx, e);
  if (items.size() == 1 && u.overloading.isStringForArray(cx, type, items[0]))
    return stringInitializer(cx, type, retypeString(cx, items[0], type.element()));
  if (is_variable)
    return u.nodes.add(cx, NodeKind::InitList, type.unqualified(), loc, NodeId::None, NodeId(cx.body().inits.size()),
                       NodeId(0));
  AggregateState s;
  s.end = endOf(cx, e, loc);
  s.is_braced = s.checks_narrowing = is_braced;
  size_t index = 0;
  std::span<const NodeId> parts = items;
  std::vector<NodeId> sorted;
  if (!sortDesignators(cx, type, parts, sorted, /*is_ranking=*/false))
    return Bad;
  aggregateElements(cx, s, type, 0, parts, index, /*has_braces=*/true, loc);
  if (cx.failed())
    return Bad;
  if (index != parts.size())
    return cx.fail(cx.locOf(parts[index]), "excess elements in array initializer");
  if (type->is_unbounded)
    type = u.types.arrayOf(type.element(), s.num_elements);
  return initList(cx, type, s.entries, loc);
}

NodeId Initialization::retypeString(const Cx &cx, NodeId e, QualType element) {
  const Node n = cx.node(e);
  const StringLiteral s = cx.body().strings[uint32_t(n.a)];
  return u.nodes.stringNode(cx, s.bytes, u.types.unqualified(element), n.loc);
}

NodeId Initialization::stringInitializer(const Cx &cx, QualType &type, NodeId string) {
  const StringLiteral literal = cx.body().strings[uint32_t(cx.node(string).a)];
  const uint64_t count = literal.bytes.size() / literal.char_size;
  if (type->is_unbounded)
    type = u.types.arrayOf(type.element(), count);
  if (count > type->count)
    return cx.fail(cx.locOf(string), "initializer-string for char array is too long, array size is " +
                                         std::to_string(type->count) + " but initializer has size " +
                                         std::to_string(count) + " (including the null terminating character)");
  if (count == type->count)
    return string;
  if (type->count > 1 << 26)
    return cx.unsupported(cx.locOf(string), "string in a large array");
  std::vector<uint8_t> bytes(literal.bytes.begin(), literal.bytes.end());
  bytes.resize(type->count * literal.char_size);
  return u.nodes.stringNode(cx, bytes, u.types.unqualified(type).element(), cx.locOf(string));
}

void Initialization::addEntry(const Cx &cx, AggregateState &s, uint64_t offset, const Field *bit_field, NodeId value) {
  if (value == Bad || value == NodeId::None)
    return;
  const Node &n = cx.node(value);
  // One with a destructor stays: it is destroyed if a later part throws.
  if (n.is(NodeKind::InitList) && n.a == NodeId::None && !bit_field && !n.type->isVector() && !n.type->isComplex() &&
      !needsDestructor(n.type)) {
    const std::span<const Init> inner = cx.body().initsOf(n);
    // Init::member can name the active member of a single union, so do not merge the list of a union inside a union.
    if (!s.type || !s.type->isRecord() || !s.type->record->is_union || std::ranges::none_of(inner, &Init::member)) {
      for (Init i : std::vector<Init>(inner.begin(), inner.end()))
        i.offset += offset, s.entries.push_back(i);
      return;
    }
  }
  s.entries.push_back({offset, value, bit_field});
}

bool Initialization::isWhole(const Cx &cx, QualType type, NodeId item) {
  // A number converts to every element of an ext_vector_type.
  if (type->isVector())
    return type->is_ext || cx.node(item).is(NodeKind::BracedList) || cx.typeOf(item)->isVector() ||
           (cx.typeOf(item)->isRecord() && u.overloading.conversionTo(cx, item, type));
  return !type->isAggregate() || cx.node(item).is(NodeKind::BracedList) ||
         u.overloading.isStringForArray(cx, type, item) ||
         (type->isRecord() && (!type->record->is_aggregate || u.overloading.conversionTo(cx, item, type))) ||
         (type->isArray() && cx.typeOf(item)->isArray() && !cx.node(item).isLValue());
}

bool Initialization::sortDesignators(const Cx &cx, QualType type, std::span<const NodeId> &items,
                                     std::vector<NodeId> &sorted, bool is_ranking) {
  if (std::ranges::none_of(items, [&](NodeId i) { return cx.node(i).is(NodeKind::Designator); }))
    return true;
  struct Run {
    uint64_t last;
    // The value of the part, or the items that its parts take if its braces are left out.
    SmallVector<NodeId> items;
  };
  // By the number of the first part: bases, then fields.
  TreeMap<uint64_t, Run> runs;
  auto num_bases = [](QualType t) { return t->isRecord() && !t->record->is_union ? t->record->bases.size() : 0; };
  auto num_parts = [&](QualType t) {
    return t->isRecord() ? num_bases(t) + t->record->fields.size() : t->is_unbounded ? ~uint64_t(0) : t->count;
  };
  auto type_of = [&](QualType t, uint64_t part) {
    return !t->isRecord()        ? t.element()
           : part < num_bases(t) ? t->record->bases[part].record->type
                                 : t->record->fields[part - num_bases(t)]->type;
  };
  auto is_unnamed = [&](QualType t, uint64_t part) {
    if (!t->isRecord() || part < num_bases(t))
      return false;
    const Field &f = *t->record->fields[part - num_bases(t)];
    return !f.name && !f.is_anonymous;
  };
  auto unsupported = [&](NodeId item) { return cx.unsupported(cx.locOf(item), "designator of C"), false; };
  // The parts that it names; the value is what the type of the part gets. False after an error.
  auto resolve = [&](QualType t, NodeId item, uint64_t &first, uint64_t &last, NodeId &value) {
    const Node n = cx.node(item);
    value = n.a;
    if (t->isRecord() && n.extra == OfField) {
      first = last = num_bases(t) + as<Field>(n.decl)->index;
      return true;
    }
    if (t->isRecord() ? n.extra != OfName : n.extra != OfElements)
      return cx.failTo(n.loc, t->isRecord() ? "array designator in the initializer of a structure"
                                            : "field designator in the initializer of an array");
    if (n.extra == OfElements) {
      first = uint32_t(n.b), last = uint32_t(n.c);
      return last < num_parts(t) || cx.failTo(n.loc, "array designator index is out of bounds");
    }
    SmallVector<const Field *> path;
    if (!u.nodes.findField(*t->record, n.name, path))
      return cx.failTo(n.loc, "field designator '" + std::string(n.name->name) + "' does not refer to a field in '" +
                                  u.print(t) + "'");
    if (!u.lookup.checkPlaceholder(cx, *path.back(), n.loc))
      return false;
    if (u.references)
      u.references->choose(cx, n.loc, *path.back());
    u.operators.checkAvailable(cx, *path.back(), n.loc);
    first = last = num_bases(t) + path[0]->index;
    if (path.size() > 1)
      value = item;
    return true;
  };
  // Moves `next` behind the items that the parts of `t` from `part` on take. `item`: the first one if it is not at
  // `next`, or None.
  auto skip_parts = [&](auto &self, QualType t, uint64_t part, NodeId item, size_t &next) -> void {
    for (; part < num_parts(t) && !cx.failed(); ++part) {
      if (is_unnamed(t, part))
        continue;
      if (item == NodeId::None) {
        if (next == items.size() || cx.node(items[next]).is(NodeKind::Designator))
          return;
        item = items[next++];
      }
      if (const QualType inner = type_of(t, part); !isWhole(cx, inner, item))
        self(self, inner, 0, item, next);
      item = NodeId::None;
      if (t->isRecord() && t->record->is_union)
        return;
    }
  };
  // The same for what `item` designates in `t`, up to `end`, and the parts behind it. False after an error.
  auto skip_behind = [&](auto &self, QualType t, NodeId item, size_t &end, size_t &next) -> bool {
    uint64_t first, last;
    NodeId value;
    // The list for the part reports a designator in a part that has none.
    if (!t->isAggregate())
      return true;
    if (!resolve(t, item, first, last, value))
      return false;
    const QualType part = type_of(t, first);
    if (cx.node(value).is(NodeKind::Designator)) {
      if (!self(self, part, value, end, next))
        return false;
    } else {
      if (!isWhole(cx, part, value))
        skip_parts(skip_parts, part, 0, value, next);
      end = next;
    }
    if (!t->isRecord() || !t->record->is_union)
      skip_parts(skip_parts, t, last + 1, NodeId::None, next);
    return !cx.failed();
  };
  auto designate = [&](QualType t, uint64_t first, uint64_t last, NodeId value) {
    const NodeId d = designator(cx, first, last, value, cx.locOf(value));
    if (t->isRecord())
      cx.node(d).extra = OfField, cx.node(d).decl = t->record->fields[first - num_bases(t)];
    return d;
  };
  auto is_pure = [&](auto &self, NodeId item) -> bool {
    const Node n = cx.node(item);
    if (n.is(NodeKind::Designator))
      return self(self, n.a);
    return n.is(NodeKind::BracedList) ? std::ranges::all_of(listOf(cx, item), [&](NodeId i) { return self(self, i); })
                                      : isPure(cx.body(), item);
  };
  // Lets no run reach over the front of `part`. False after an error.
  auto split = [&](uint64_t part) {
    const auto r = part ? runs.floor(part - 1) : runs.end();
    if (r == runs.end() || r->second.last < part)
      return true;
    // GCC evaluates the value of a range once.
    for (NodeId i : r->second.items)
      if (!is_pure(is_pure, i))
        return cx.unsupported(cx.locOf(i), "range of designators with side effects"), false;
    runs.try_emplace(part, r->second);
    r->second.last = part - 1;
    return true;
  };
  const bool is_union = type->isRecord() && type->record->is_union;
  const bool is_strict = is_ranking || cx.rejectsExtensions();
  uint64_t at = 0;
  for (size_t next = 0; next != items.size();) {
    const NodeId item = items[next++];
    const bool is_designated = cx.node(item).is(NodeKind::Designator);
    while (!is_designated && at < num_parts(type) && is_unnamed(type, at))
      ++at;
    uint64_t first = at, last = at;
    NodeId value = item;
    if (is_designated && !resolve(type, item, first, last, value))
      return false;
    if (cx.rejectsExtensions() && is_designated && type->isRecord() && first + 1 < at)
      return cx.failTo(cx.locOf(item), "ISO C++ requires field designators to be specified in declaration order");
    if (first >= num_parts(type)) {
      // One item too many, which has an error later.
      runs.try_emplace(first, Run{first, {value}});
      break;
    }
    const QualType part = type_of(type, first);
    if (is_strict && is_designated) {
      // For void f(S), f({.a = 1}) does not fit if S::a is an aggregate, although S{.a = 1} is an extension.
      QualType named = part;
      NodeId inner = value;
      while (cx.node(inner).is(NodeKind::Designator)) {
        uint64_t i, j;
        if (!u.nodes.requireComplete(cx, named, cx.locOf(item)) || !named->isAggregate() ||
            !resolve(named, inner, i, j, inner))
          return false;
        named = type_of(named, i);
      }
      if (!isWhole(cx, named, inner))
        return cx.failTo(cx.locOf(item), "brace elision for designated initializer is a C99 extension");
    }
    const size_t behind = next;
    const bool is_nested = cx.node(value).is(NodeKind::Designator);
    const bool is_whole = !is_nested && isWhole(cx, part, value);
    // Behind the items of the value.
    size_t end = next;
    if (is_nested && !skip_behind(skip_behind, part, value, end, next))
      return false;
    if (!is_nested && !is_whole)
      skip_parts(skip_parts, part, 0, value, next), end = next;
    if (cx.failed())
      return false;
    const auto before = runs.floor(last);
    const bool is_again = before != runs.end() && before->second.last >= first;
    // Also within the list for a part: void f(S), f({.a = {1, 2}, .a.b = 3}).
    if ((is_strict || cx.is_ranking_list) && is_whole && (is_again || (is_union && !runs.empty())))
      return cx.failTo(cx.locOf(item), "initializer overrides prior initialization of this subobject");
    if (is_union && !runs.empty() && runs.begin()->first != first) {
      if (u.options.lang.isCXX()) {
        // Nothing would destroy the member that was initialized first.
        const QualType old = type_of(type, runs.begin()->first);
        if (u.init.needsDestructor(old))
          return cx.failTo(cx.locOf(item), "initializer would partially override prior initialization of object of "
                                           "type '" +
                                               u.print(old) + "' with non-trivial destruction");
        // A value without braces has no designator of its own.
        if (cx.node(item).extra != OfField)
          return cx.failTo(cx.locOf(item), "initializer partially overrides prior initialization of this subobject");
      }
      runs.clear();
    }
    // [0 ... 2].a = 1, 2: what is behind the value is for the last element.
    const bool is_last_longer = end != next;
    if (!split(first) || !split(last + 1) || (is_last_longer && !split(last)))
      return false;
    if (is_whole) {
      for (auto r = runs.lower_bound(first); r != runs.end() && r->first <= last;)
        r = runs.erase(r);
      runs.try_emplace(first, Run{last, {value}});
    }
    // Only what gets a value is replaced: {.a = {1, 2}, .a.b = 3}, and .a = 3 if its braces are left out.
    for (uint64_t from = first, to; !is_whole && from <= last; from = to + 1) {
      const auto old = runs.lower_bound(from);
      const bool has_old = old != runs.end() && old->first == from;
      to = has_old ? old->second.last : old != runs.end() && old->first <= last ? old->first - 1 : last;
      if (is_last_longer && from != last && to == last)
        --to;
      if (to != last && !is_pure(is_pure, value))
        return cx.unsupported(cx.locOf(item), "range of designators with side effects"), false;
      SmallVector<NodeId> list;
      NodeId own = value;
      if (has_old) {
        list = old->second.items;
        if (list.size() == 1 && isWhole(cx, part, list[0])) {
          if (!cx.node(list[0]).is(NodeKind::BracedList))
            return unsupported(item);
          list = listOf(cx, list[0]);
        }
        if (!is_nested) {
          uint64_t i = 0;
          while (i < num_parts(part) && is_unnamed(part, i))
            ++i;
          if (i < num_bases(part) || i >= num_parts(part) || part->isVector())
            return unsupported(item);
          own = designate(part, i, i, value);
        }
      }
      list.push_back(own);
      for (NodeId n : items.subspan(behind, (to == last ? next : end) - behind)) {
        if (to != last && !is_pure(is_pure, n))
          return cx.unsupported(cx.locOf(n), "range of designators with side effects"), false;
        list.push_back(n);
      }
      if (is_nested || has_old)
        list = {bracedList(cx, list, cx.locOf(item))};
      if (has_old)
        old->second.items = list;
      else
        runs.try_emplace(from, Run{to, list});
    }
    at = is_union ? num_parts(type) : last + 1;
  }
  for (const auto &[first, r] : runs) {
    const bool is_part = first >= num_bases(type) && first < num_parts(type);
    sorted.push_back(is_part ? designate(type, first, r.last, r.items[0]) : r.items[0]);
    sorted.insert(sorted.end(), r.items.begin() + 1, r.items.end());
  }
  items = sorted;
  return true;
}

NodeId Initialization::vectorOf(const Cx &cx, QualType type, std::span<const NodeId> items, SourceLoc loc) {
  std::vector<Init> entries;
  for (size_t i = 0; i != items.size(); ++i) {
    const NodeId value = convertCopy(cx, type.element(), items[i], "initializing", loc);
    if (value == Bad)
      return Bad;
    entries.push_back({i * sizeOf(type.element()), value, nullptr});
  }
  return initList(cx, type, entries, loc);
}

void Initialization::aggregatePart(const Cx &cx, AggregateState &s, QualType type, uint64_t offset,
                                   const Field *bit_field, std::span<const NodeId> items, size_t &index,
                                   SourceLoc loc) {
  const NodeId item = items[index];
  if (cx.node(item).is(NodeKind::Designator)) {
    // The items behind it can be for the part, too, whose braces can be left out.
    std::vector<NodeId> run{cx.node(item).a};
    for (size_t i = index + 1; i != items.size() && !cx.node(items[i]).is(NodeKind::Designator); ++i)
      run.push_back(items[i]);
    size_t num_taken = 0;
    aggregatePart(cx, s, type, offset, bit_field, run, num_taken, loc);
    index += num_taken;
    return;
  }
  if (s.is_braced && !isWhole(cx, type, item)) {
    if (cx.failed())
      return;
    const size_t before = index;
    if (type->isArray()) {
      aggregateElements(cx, s, type, offset, items, index, /*has_braces=*/false, loc);
    } else if (type->isVector()) {
      size_t end = index;
      while (end != items.size() && end - index != type->count && !cx.node(items[end]).is(NodeKind::Designator))
        ++end;
      addEntry(cx, s, offset, nullptr, vectorOf(cx, type, items.subspan(index, end - index), loc));
      index = end;
    } else {
      // A list of its own: the whole object is destroyed if a later part throws.
      AggregateState part{.type = u.types.unqualified(type), .end = s.end, .checks_narrowing = s.checks_narrowing};
      aggregateElements(cx, part, type, 0, items, index, /*has_braces=*/false, loc);
      if (!cx.failed())
        addEntry(cx, s, offset, nullptr,
                 initList(cx, type, part.entries, loc, part.uses_object ? part.object : NodeId::None));
    }
    if (index == before && !cx.failed()) {
      if (cx.typeOf(item)->isRecord())
        cx.fail(cx.locOf(item),
                "no viable conversion from '" + u.print(cx.typeOf(item)) + "' to '" + u.print(type) + "'");
      else if (u.options.lang.isCXX() && type->isRecord())
        cx.fail(cx.locOf(item), "initializer for aggregate with no elements requires explicit braces");
    }
    return;
  }
  ++index;
  if (type->isArray()) {
    QualType array = type;
    const NodeId value = initializeArray(cx, array, item, loc);
    s.num_elements = array->count;
    return addEntry(cx, s, offset, nullptr, value);
  }
  const InitKind kind = cx.node(item).extra == DirectList ? InitKind::Direct : InitKind::Copy;
  NodeId value = cx.node(item).is(NodeKind::BracedList) ? initializeList(cx, type, item, kind, loc)
                                                        : convertCopy(cx, type, item, "initializing", cx.locOf(item));
  // clang takes the bytes of #embed for arrays of char and signed char.
  const bool is_byte = s.is_in_array && type->isInteger() && sizeOf(type) == 1 && !type->isBool() &&
                       cx.node(item).is(NodeKind::IntConst) && u.diags.sources.isEmbed(cx.locOf(item));
  if (!cx.failed() && !cx.node(item).is(NodeKind::BracedList) && s.checks_narrowing && !is_byte)
    checkNarrowing(cx, item, type);
  addEntry(cx, s, offset, bit_field, value);
}

void Initialization::aggregateElements(const Cx &cx, AggregateState &s, QualType type, uint64_t offset,
                                       std::span<const NodeId> items, size_t &index, bool has_braces, SourceLoc loc) {
  if (type->isArray()) {
    const QualType element = type.element();
    if (!u.nodes.requireComplete(cx, element, loc))
      return;
    const uint64_t size = sizeOf(element), count = type->is_unbounded ? ~0ull : type->count;
    uint64_t i = 0;
    // Elements without a value of their own, up to `end`.
    auto fill = [&](uint64_t end) {
      const QualType last = elementOf(element);
      if (i == end || !(last->isRecord() || hasMemberPointer(last) || last->isReference()))
        return;
      NodeId value = initializeRest(cx, element, s.is_braced, s.end);
      if (value == Bad || (cx.node(value).is(NodeKind::InitList) && !uint32_t(cx.node(value).c)))
        return;
      s.entries.push_back(
          {offset + i * size, u.nodes.add(cx, NodeKind::Fill, u.types.arrayOf(element, end - i), loc, value), nullptr});
    };
    // An element that takes nothing would be followed by others without an end.
    for (size_t last = ~size_t(0); i != count && index != items.size() && index != last && !cx.failed(); ++i) {
      last = index;
      const Node item = cx.node(items[index]);
      const bool is_designated = item.is(NodeKind::Designator);
      if (is_designated && !has_braces)
        break;
      if (is_designated)
        fill(uint32_t(item.b)), i = uint32_t(item.b);
      const size_t first_entry = s.entries.size();
      s.is_in_array = true;
      aggregatePart(cx, s, element, offset + i * size, nullptr, items, index, loc);
      s.is_in_array = false;
      if (!is_designated || item.b == item.c)
        continue;
      const uint64_t num_more = uint32_t(item.c) - uint32_t(item.b);
      if (num_more > 1 << 20)
        return void(cx.unsupported(loc, "large range of designators"));
      const std::vector<Init> own(s.entries.begin() + first_entry, s.entries.end());
      // GCC evaluates it once.
      if (needsDestructor(element) ||
          std::ranges::any_of(own, [&](const Init &e) { return !isPure(cx.body(), e.value); }))
        return void(cx.unsupported(loc, "range of designators with side effects"));
      for (uint64_t k = 1; k <= num_more; ++k)
        for (const Init &e : own)
          s.entries.push_back({e.offset + k * size, e.value, e.bit_field});
      i += num_more;
    }
    s.num_elements = i;
    if (!type->is_unbounded && !cx.failed())
      fill(count);
    return;
  }
  Record &r = *type->record;
  if (!u.nodes.requireComplete(cx, type, loc))
    return;
  // [dcl.init.aggr]: the destructor of each element is potentially invoked. As in clang, not for a list in parentheses.
  auto check_destructor = [&](QualType part) {
    part = elementOf(part);
    return !part->isRecord() || !s.is_braced || cx.is_ranking_list || u.classes.useDestructor(cx, *part->record, loc);
  };
  if (!r.is_union)
    for (const BaseClass &b : r.bases) {
      if (!check_destructor(b.record->type))
        return;
      const Node item = index != items.size() ? cx.node(items[index]) : Node();
      if (index != items.size() && !item.is(NodeKind::Designator) && !item.isLValue() && item.type->isRecord() &&
          item.type->record == b.record)
        addEntry(cx, s, offset + b.offset, nullptr,
                 initializeDirect(cx, b.record->type, items.subspan(index++, 1), loc, /*is_base=*/true));
      else if (index != items.size() && !item.is(NodeKind::Designator))
        aggregatePart(cx, s, b.record->type, offset + b.offset, nullptr, items, index, loc);
      else
        addEntry(cx, s, offset + b.offset, nullptr, initializeRest(cx, b.record->type, s.is_braced, s.end));
      if (cx.failed())
        return;
    }
  bool has_value = false;
  const size_t first_entry = s.entries.size();
  // The entries of a union, once its member `f` has them all.
  auto set_member = [&](const Field &f) {
    if (!r.is_union || cx.failed())
      return;
    if (needsClearing(r, f) && f.type->isAggregate() && !f.type->is_unbounded)
      s.entries.insert(s.entries.begin() + first_entry, {offset, clearedMember(cx, f, loc), nullptr});
    else if (s.entries.size() == first_entry && f.index && !f.type->is_unbounded)
      s.entries.push_back({offset, zeroValue(cx, f.type, loc), nullptr});
    for (Init &i : std::span(s.entries).subspan(first_entry))
      i.member = f.index + 1;
  };
  for (const Field *f : r.fields) {
    if (cx.failed())
      return;
    if (!f->name && !f->is_anonymous)
      continue;
    if (!check_destructor(f->type))
      return;
    const Field *bits = f->is_bit_field ? f : nullptr;
    const uint64_t at_offset = offset + (bits ? 0 : f->offset);
    if (index != items.size() && !(r.is_union && has_value)) {
      const Node item = cx.node(items[index]);
      if (!item.is(NodeKind::Designator) || item.decl == f) {
        has_value = true;
        if (s.is_braced && !item.is(NodeKind::Designator))
          u.operators.checkAvailable(cx, *f, cx.locOf(items[index]));
        if (!f->type->isArray() || !f->type->is_unbounded) {
          aggregatePart(cx, s, f->type, at_offset, bits, items, index, loc);
          set_member(*f);
          continue;
        }
        const Node value = item.is(NodeKind::Designator) ? cx.node(item.a) : item;
        if (value.is(NodeKind::BracedList) && cx.body().list(value).empty()) {
          ++index;
          continue;
        }
        if (!s.is_static_variable || type->record != s.type->record)
          return void(cx.fail(cx.locOf(items[index]), "initialization of flexible array member is not allowed"));
        aggregatePart(cx, s, f->type, at_offset, bits, items, index, loc);
        cx.state->flexible_end = at_offset + s.num_elements * sizeOf(f->type.element());
        continue;
      }
    }
    if (r.is_union) {
      // The default value of a member, if nothing else is given.
      if (Classes::hasInitializer(*f) && index == items.size() && !has_value) {
        addEntry(cx, s, at_offset, bits, memberOfAggregate(cx, s, *f, s.end));
        set_member(*f);
        has_value = true;
      }
      continue;
    }
    if (Classes::hasInitializer(*f))
      addEntry(cx, s, at_offset, bits, memberOfAggregate(cx, s, *f, s.end));
    else if (f->type->isReference())
      cx.fail(loc, "reference member of type '" + u.print(f->type) + "' uninitialized");
    else if (!f->type->isArray() || !f->type->is_unbounded)
      if (f->type->isAggregate() || f->type->isMemberPointer())
        addEntry(cx, s, at_offset, nullptr, initializeRest(cx, f->type, s.is_braced, s.end));
  }
  // One item more than the parts in front of it take: it was for this one.
  if (has_braces && index != items.size() && cx.node(items[index]).is(NodeKind::Designator))
    cx.unsupported(cx.locOf(items[index]), "designator of C");
}

NodeId Initialization::memberOfAggregate(const Cx &cx, AggregateState &s, const Field &f, SourceLoc loc) {
  // A member of an inner aggregate sees that one.
  const bool is_inner = !s.type || s.type->record != f.scope->owner;
  if (s.object == NodeId::None && !is_inner)
    s.object = u.nodes.opaque(cx, u.types.pointerTo(s.type), loc);
  const NodeId object =
      is_inner ? u.nodes.opaque(cx, u.types.pointerTo(as<Record>(f.scope->owner)->type), loc) : s.object;
  bool is_used = false;
  Cx inner = cx;
  inner.initialized_object = object, inner.uses_initialized_object = &is_used;
  const NodeId value = u.decls.fieldInitializer(inner, as<FieldDecl>(const_cast<Field &>(f)), loc);
  if (is_used && is_inner && value != Bad)
    return cx.unsupported(loc, "default member initializer that uses the object without braces of its own");
  s.uses_object |= is_used;
  return value;
}

NodeId Initialization::initializeRest(const Cx &cx, QualType type, bool is_braced, SourceLoc loc) {
  if (!is_braced)
    return initializeValue(cx, type, loc);
  if (type->isRecord())
    return initializeList(cx, type, bracedList(cx, {}, loc), InitKind::Copy, loc);
  if (const QualType element = elementOf(type);
      type->isArray() && element->isRecord() && u.nodes.requireComplete(cx, element, loc)) {
    const Function *f = u.classes.selectSpecial(cx, *element->record, SpecialMember::DefaultConstructor, false);
    // An aggregate is initialized member by member. With a trivial constructor that only gives zeros.
    if (element->record->is_aggregate && (!f || f->is_deleted || !f->is_trivial)) {
      const NodeId value = initializeRest(cx, type.element(), is_braced, loc);
      return value == Bad ? Bad : u.nodes.add(cx, NodeKind::Fill, u.types.unqualified(type), loc, value);
    }
    if (f && f->is_explicit)
      return failExplicit(cx, element, loc);
  }
  return initializeValue(cx, type, loc);
}

NodeId Initialization::aggregateList(const Cx &cx, QualType type, std::span<const NodeId> items, SourceLoc loc,
                                     SourceLoc end, bool is_braced, bool checks_narrowing, bool is_static_variable,
                                     bool is_ranking) {
  AggregateState s;
  s.end = end;
  s.is_static_variable = is_static_variable;
  s.type = u.types.unqualified(type);
  s.is_braced = is_braced, s.checks_narrowing = checks_narrowing;
  size_t index = 0;
  std::vector<NodeId> sorted;
  if (!u.nodes.requireComplete(cx, type, loc) || !sortDesignators(cx, type, items, sorted, is_ranking))
    return Bad;
  if (type->isRecord() && as<Class>(*type->record).tree->has_broken_member)
    return cx.errors->silence(), Bad;
  aggregateElements(cx, s, type, 0, items, index, /*has_braces=*/true, loc);
  if (cx.failed())
    return Bad;
  if (index != items.size())
    return cx.fail(cx.locOf(items[index]),
                   "excess elements in " +
                       std::string(type->isArray()    ? "array"
                                   : type->isRecord() ? (type->record->is_union ? "union" : "struct")
                                                      : "scalar") +
                       " initializer");
  return initList(cx, type, s.entries, loc, s.uses_object ? s.object : NodeId::None);
}

bool Initialization::canInitializeAggregate(const Cx &cx, QualType type, std::span<const NodeId> items) {
  Attempt attempt(cx);
  attempt.cx.initialized_variable = nullptr;
  attempt.cx.is_ranking_list = true;
  return aggregateList(attempt.cx, type, items, 0, 0, /*is_braced=*/true, /*checks_narrowing=*/false,
                       /*is_static_variable=*/false, /*is_ranking=*/true) != Bad &&
         !attempt.failed();
}

NodeId Initialization::makeInitializerList(const Cx &cx, QualType type, QualType element, NodeId list, SourceLoc loc) {
  const SmallVector<NodeId> items = listOf(cx, list);
  if (!u.nodes.requireComplete(cx, element, loc))
    return Bad;
  if (!u.decls.complete(as<Class>(*type->record)) || type->record->fields.size() != 2)
    return cx.failed() ? Bad : cx.unsupported(loc, "std::initializer_list of another library");
  NodeId pointer;
  const QualType const_element = u.types.qualified(element, QualType::Const);
  if (items.empty()) {
    pointer = zeroValue(cx, u.types.pointerTo(const_element), loc);
  } else {
    AggregateState s;
    s.is_in_array = true;
    const uint64_t size = sizeOf(element);
    for (size_t i = 0; i != items.size() && !cx.failed(); ++i) {
      size_t index = 0;
      NodeId item = items[i];
      QualType part = element;
      if (part->isAggregate() && !cx.node(item).is(NodeKind::BracedList))
        addEntry(cx, s, i * size, nullptr, convertCopy(cx, part, item, "initializing", loc));
      else
        aggregatePart(cx, s, part, i * size, nullptr, {&item, 1}, index, loc);
    }
    if (cx.failed())
      return Bad;
    const QualType array_type = u.types.arrayOf(const_element, items.size());
    NodeId array = materialize(cx, initList(cx, array_type, s.entries, loc), loc);
    if (array == Bad)
      return Bad;
    cx.node(array).type = const_cast<Decl *>(cx.node(array).decl)->type = array_type;
    pointer = u.nodes.add(cx, NodeKind::Decay, u.types.pointerTo(const_element), loc, array);
  }
  const Record &r = *type->record;
  const Init entries[] = {{r.fields[0]->offset, pointer, nullptr},
                          {r.fields[1]->offset,
                           r.fields[1]->type->isPointer()
                               ? u.nodes.add(cx, NodeKind::PointerAdd, cx.typeOf(pointer), loc, pointer,
                                             u.nodes.constant(cx, items.size(), u.types.get(TypeKind::Long), loc))
                               : u.nodes.constant(cx, items.size(), u.types.sizeType(), loc),
                           nullptr}};
  return initList(cx, type, entries, loc);
}

NodeId Initialization::initializeList(const Cx &cx, QualType type, NodeId list, InitKind kind, SourceLoc loc,
                                      bool is_whole_variable) {
  if (list == Bad)
    return Bad;
  if (type->isReference())
    return bindReference(cx, type, list, loc, /*with_explicit=*/kind == InitKind::Direct);
  // using F = int(int); F &&f = {};
  if (type->isFunction())
    return cx.fail(loc, "illegal initializer type '" + u.print(type) + "'");
  if (type->isArray()) {
    QualType array = type;
    return initializeArray(cx, array, list, loc);
  }
  type = type.unqualified();
  if (type->kind == TypeKind::Atomic)
    type = type.element();
  const SmallVector<NodeId> items = listOf(cx, list);
  if (type->isRecord() && (!u.nodes.requireComplete(cx, type, loc) || !u.classes.checkConcrete(cx, type, loc)))
    return Bad;
  if (!(type->isRecord() && type->record->is_aggregate) &&
      std::ranges::any_of(items, [&](NodeId i) { return cx.node(i).is(NodeKind::Designator); }))
    return cx.fail(loc,
                   "initialization of non-aggregate type '" + u.print(type) + "' with a designated initializer list");
  if (type->isRecord()) {
    Record &r = *type->record;
    const bool is_single =
        items.size() == 1 && !cx.node(items[0]).is(NodeKind::BracedList) && !cx.node(items[0]).is(NodeKind::Designator);
    if (is_single && r.is_aggregate && cx.typeOf(items[0])->isRecord() &&
        (cx.typeOf(items[0])->record == &r || u.overloading.isBaseOf(type, cx.typeOf(items[0]))))
      return copyClass(cx, type, items[0], loc, kind == InitKind::Direct);
    const QualType element = initializerListElement(type);
    if (r.is_aggregate && (!element || items.empty() || cx.node(items[0]).is(NodeKind::Designator))) {
      const auto *v = r.has_flexible_array && is_whole_variable ? as<Variable>(cx.initialized_variable) : nullptr;
      const NodeId value =
          aggregateList(cx, type, items, loc, endOf(cx, list, loc), /*is_braced=*/true, /*checks_narrowing=*/true,
                        /*is_static_variable=*/v && !v->is_local && v->type->isRecord() && v->type->record == &r);
      if (v)
        const_cast<Variable *>(v)->setFlexibleEnd(std::exchange(cx.state->flexible_end, 0), u.arena);
      return value;
    }
    if (element) {
      if (is_single && cx.typeOf(items[0])->isRecord() && cx.typeOf(items[0])->record == &r)
        return copyClass(cx, type, items[0], loc, kind == InitKind::Direct);
      return makeInitializerList(cx, type, element, list, loc);
    }
    if (const Function *f =
            items.empty() ? u.classes.selectSpecial(cx, r, SpecialMember::DefaultConstructor, false) : nullptr) {
      if (f->is_explicit && kind == InitKind::Copy)
        return failExplicit(cx, type, loc);
      const NodeId value = initializeValue(cx, type, loc);
      if (kind == InitKind::Copy)
        placeConversion(cx, loc, list);
      return value;
    }
    bool is_ambiguous = false, takes_list = false;
    Function *f = listConstructor(cx, r, list, /*with_explicit=*/true, is_ambiguous, &takes_list, kind);
    // CWG2311: a value of the class is the object, though no constructor takes it.
    if (is_single && !takes_list && u.since(LangOptions::CXX17) && cx.typeOf(items[0])->isRecord() &&
        cx.typeOf(items[0])->record == &r && !cx.node(items[0]).isLValue())
      return copyClass(cx, type, items[0], loc, kind == InitKind::Direct);
    if (!cx.failed() && is_single && !takes_list && (u.since(LangOptions::CXX17) || (!f && !is_ambiguous)))
      if (const Conversion c = conversionToValue(cx, items[0], type);
          c && (kind == InitKind::Direct || u.since(LangOptions::CXX17) || !c.function->is_explicit))
        return copyClass(cx, type, convertByFunction(cx, items[0], c, type, loc), loc);
    if (cx.failed())
      return Bad;
    if (!f) {
      SmallVector<Decl *> constructors;
      constructorsOf(r, constructors);
      const Notes notes = u.overloading.explain(cx, constructors, NodeId::None, items, {}, /*with_explicit=*/true,
                                                /*is_address=*/false, is_ambiguous);
      cx.follow(loc,
                (is_ambiguous ? "call to constructor of '" + u.print(type) + "' is ambiguous"
                              : "no matching constructor for initialization of '" + u.print(type) + "'") +
                    " with a list " + u.overloading.describeArguments(cx, items),
                {type});
      return u.addNotes(notes), Bad;
    }
    if (f->is_explicit && kind == InitKind::Copy)
      return failExplicit(cx, type, loc);
    if (is_single && !takes_list && cx.typeOf(items[0])->isRecord() && cx.typeOf(items[0])->record == &r)
      return copyClass(cx, type, items[0], loc, kind == InitKind::Direct);
    if (!takes_list)
      for (size_t i = 0; i != items.size() && i < f->type->params.size(); ++i)
        checkNarrowing(cx, items[i], f->type->params[i]);
    if (cx.failed())
      return Bad;
    const std::span<const NodeId> args = takes_list ? std::span<const NodeId>(&list, 1) : items;
    std::optional<Cx> changed;
    const NodeId value =
        constructWith(u.overloading.argumentsOf(cx, *f, args, kind == InitKind::Direct, changed), *f, type, args, loc,
                      /*is_base=*/false, kind == InitKind::Direct ? loc : cx.locOf(list));
    if (kind == InitKind::Copy)
      placeConversion(cx, loc, list);
    return value;
  }
  if (type->isVector()) {
    if (items.size() == 1 && !cx.node(items[0]).is(NodeKind::BracedList) && isWhole(cx, type, items[0]))
      return convertCopy(cx, type, items[0], "initializing", loc);
    if (items.size() > type->count)
      return cx.fail(loc, "excess elements in vector initializer");
    return vectorOf(cx, type, items, loc);
  }
  if (items.empty())
    return zeroValue(cx, type, loc);
  if (type->isComplex() && items.size() == 2) {
    const NodeId real = convertCopy(cx, type.element(), items[0], "initializing", loc),
                 imaginary = convertCopy(cx, type.element(), items[1], "initializing", loc);
    return real == Bad || imaginary == Bad ? Bad : u.nodes.add(cx, NodeKind::MakeComplex, type, loc, real, imaginary);
  }
  if (items.size() != 1)
    return cx.fail(loc, "excess elements in scalar initializer");
  if (cx.node(items[0]).is(NodeKind::BracedList))
    return cx.rejectsExtensions() ? cx.fail(loc, "too many braces around scalar initializer")
                                  : initializeList(cx, type, items[0], kind, loc);
  // C++17: a value of an enumeration from its number. A scoped enumeration does not convert to one.
  const QualType from = cx.typeOf(items[0]);
  if (kind == InitKind::Direct && type->isEnum() && type->enumeration->is_fixed && from->isInteger() &&
      from->canonical != type->canonical && !(from->isEnum() && from->enumeration->is_scoped)) {
    checkNarrowing(cx, items[0], type->enumeration->underlying);
    return cx.failed() ? Bad : u.nodes.cast(cx, u.nodes.rvalue(cx, items[0]), type);
  }
  checkNarrowing(cx, items[0], type, /*with_explicit=*/kind == InitKind::Direct);
  if (cx.failed())
    return Bad;
  return kind == InitKind::Direct ? initializeDirect(cx, type, items, loc)
                                  : convertCopy(cx, type, items[0], "initializing", loc);
}

bool Initialization::checkNarrowing(const Cx &cx, NodeId e, QualType type, bool with_explicit) {
  if (e == Bad)
    return false;
  // A narrowing conversion does not make a candidate not viable: the call is ill-formed if that candidate is chosen
  // ([over.ics.list]/8).
  if (cx.is_ranking_list || cx.node(e).is(NodeKind::BracedList))
    return true;
  if (type->isReference())
    type = type.element();
  if (cx.node(e).is(NodeKind::OverloadSet)) {
    Function *f = type->isBool() ? u.overloading.onlyFunction(cx, e) : nullptr;
    if (!f)
      return !cx.failed();
    e = u.operators.addressOfFunction(cx, *f, e, cx.locOf(e));
    if (e == Bad)
      return false;
  }
  if (cx.typeOf(e)->isRecord() && type->isReal()) {
    // What the conversion function gives is what may not fit.
    const Conversion c = u.overloading.userConversion(cx, e, type, with_explicit);
    if (!c.function || c.is_ambiguous || c.function->function_kind != FunctionKind::Conversion ||
        u.overloading.isSame(c.function->type.element().unqualified(), type.unqualified()))
      return !cx.failed();
    e = u.operators.buildCall(cx, *c.function, e, {}, cx.locOf(e));
    if (e == Bad)
      return false;
  }
  const QualType from = cx.typeOf(e);
  const bool is_pointer =
      type->isBool() && (from->isPointer() || from->isMemberPointer() || from->isArray() || from->isFunction());
  if (!is_pointer && (!type->isReal() || !from->isReal() || from->canonical == type->canonical))
    return true;
  if (!u.options.lang.isCXX())
    return true;
  const SourceLoc loc = cx.locOf(e);
  ConstantValue v;
  auto narrows = [&](Narrowing n) {
    // Headers of the system may, but then a template with it does not fit either.
    if (!cx.errors->isQuiet() && (u.diags.sources.ignores(NarrowingConversions, loc) || u.diags.sources.isSystem(loc)))
      return true;
    const std::string to = "'" + u.print(type) + "'", source = "'" + u.print(from.unqualified()) + "'";
    if (is_pointer || (from->isFloat() && type->isInteger()))
      return cx.failTo(loc, "type " + source + " cannot be narrowed to " + to + " in initializer list");
    if (n != Narrowing::Value)
      return cx.failTo(loc, "non-constant-expression cannot be narrowed from type " + source + " to " + to +
                                " in initializer list");
    const std::string value = !from->isInteger() ? "a value"
                              : isSigned(from)   ? std::to_string(int64_t(wrap(v.bits, from)))
                                                 : std::to_string(uint64_t(wrap(v.bits, from)));
    return cx.failTo(loc, "constant expression evaluates to " + value + " which cannot be narrowed to type " + to);
  };
  if (is_pointer)
    return narrows(Narrowing::Type);
  const Narrowing n = narrowing(cx, e, type, v);
  return !cx.failed() && (n == Narrowing::None || narrows(n));
}

Initialization::Narrowing Initialization::narrowing(const Cx &cx, NodeId e, QualType type, ConstantValue &v) {
  const QualType from = cx.typeOf(e);
  const QualType source = underlying(from), target = underlying(type);
  if (source->isFloat()) {
    if (target->isInteger())
      return Narrowing::Type;
    if (source->kind <= target->kind)
      return Narrowing::None;
    const NodeId value = u.nodes.rvalue(cx, e);
    if (value == Bad || !u.constants.evaluate(cx, cx.body(), value, v))
      return Narrowing::Type;
    const SoftFloat f(formatOf(source)), to(formatOf(target));
    const auto converted = f.convertTo(formatOf(target), v.bits);
    // In C++ rounding is no loss, but not to an infinity.
    const bool is_lost = u.options.lang.isCXX()
                             ? !f.isInfinite(v.bits) && to.isInfinite(converted)
                             : !f.isNaN(v.bits) && to.convertTo(formatOf(source), converted) != v.bits;
    return is_lost ? Narrowing::Value : Narrowing::None;
  }
  if (target->isFloat()) {
    const NodeId value = u.nodes.rvalue(cx, e);
    if (value == Bad || !u.constants.evaluate(cx, cx.body(), value, v))
      return Narrowing::Type;
    SoftFloat f(formatOf(target));
    unsigned __int128 back;
    return f.toInteger(f.fromInteger(v.bits, isSigned(source)), 128, true, back) && back == v.bits ? Narrowing::None
                                                                                                   : Narrowing::Value;
  }
  const unsigned a = widthOf(source), b = widthOf(target);
  const bool fits = isSigned(source) == isSigned(target) ? a <= b : !isSigned(source) && a < b;
  if (fits && !(target->isBool() && !source->isBool()))
    return Narrowing::None;
  if (from->isEnum() && !from->enumeration->is_fixed && !target->isBool()) {
    // Its values are those of the smallest bit-field for all enumerators.
    unsigned width = 1;
    bool is_signed = false;
    for (const EnumConstant *c : from->enumeration->constants) {
      width = std::max(width, unsigned(std::bit_width(uint64_t(c->value < 0 ? ~c->value : c->value))));
      is_signed |= c->value < 0;
    }
    if (width + (is_signed || isSigned(target)) <= b && (!is_signed || isSigned(target)))
      return Narrowing::None;
  }
  // The width of a bit-field also bounds what an assignment to it gives, or a comma that ends with it.
  NodeId named = e;
  while (cx.node(named).isLValue() && (cx.node(named).is(NodeKind::Comma) || cx.node(named).is(NodeKind::Assign) ||
                                       cx.node(named).is(NodeKind::Update)))
    named = cx.node(named).is(NodeKind::Comma) ? cx.node(named).b : cx.node(named).a;
  if (cx.node(named).is(NodeKind::Member) && isBitField(cx, named)) {
    const Field *f = as<Field>(cx.node(named).decl);
    const unsigned bits = target->isBool() ? 1 : b;
    if ((!isSigned(source) || isSigned(target)) && f->bit_width + (!isSigned(source) && isSigned(target)) <= bits)
      return Narrowing::None;
  }
  NodeId value = u.nodes.rvalue(cx, e);
  if (cx.failed())
    return Narrowing::None;
  if (!u.constants.evaluate(cx, cx.body(), value, v) || v.kind != ConstantValue::Int || v.isBase())
    return Narrowing::Type;
  return wrap(v.bits, target) != v.bits || (target->isBool() && v.bits > 1) ? Narrowing::Value : Narrowing::None;
}

NodeId Initialization::initializeDirect(const Cx &cx, QualType type, std::span<const NodeId> args, SourceLoc loc,
                                        bool is_base) {
  if (std::ranges::find(args, Bad) != args.end())
    return Bad;
  if (type->is_dependent || std::ranges::any_of(args, [&](NodeId a) { return u.nodes.isOpen(cx, a); }))
    return u.nodes.open(cx, loc);
  if (args.empty())
    return initializeValue(cx, type, loc);
  // [dcl.init.general]/16: only objects of classes and elements of arrays are initialized with a list in parentheses.
  if (args.size() == 1 && cx.node(args[0]).is(NodeKind::BracedList) && !type->isRecord() && !type->isArray())
    return cx.fail(loc, std::string("cannot initialize ") + (type->isReference() ? "reference" : "non-class") +
                            " type '" + u.print(type) + "' with a parenthesized initializer list");
  if (type->isReference() && args.size() == 1) {
    NodeId value = bindReference(cx, type, args[0], loc, /*with_explicit=*/true);
    if (value != Bad && cx.initialized_variable)
      extendTemporaries(cx, value, !as<Variable>(cx.initialized_variable)->is_local);
    return value;
  }
  type = u.types.unqualified(type->kind == TypeKind::Atomic ? type.element() : type);
  if (type->isRecord()) {
    if (args.size() == 1 && cx.typeOf(args[0])->isRecord() && cx.typeOf(args[0])->record == type->record &&
        u.nodes.requireComplete(cx, type, loc))
      return is_base && !cx.node(args[0]).isLValue() ? constructFrom(cx, type, args, /*with_explicit=*/true, loc)
                                                     : copyClass(cx, type, args[0], loc, /*with_explicit=*/true);
    if (!u.nodes.requireComplete(cx, type, loc) || !u.classes.checkConcrete(cx, type, loc))
      return Bad;
    auto convert = [&](const Conversion &c) {
      const NodeId value = cx.failed() ? Bad : convertByFunction(cx, args[0], c, type, loc);
      const bool is_copied = is_base && value != Bad && !c.function->type.element()->isReference();
      return is_copied ? initializeDirect(cx, type, {&value, 1}, loc, is_base) : value;
    };
    if (args.size() == 1 && u.since(LangOptions::CXX17) && !is_base)
      if (const Conversion c = conversionToValue(cx, args[0], type); c || cx.failed())
        return convert(c);
    if (type->record->is_aggregate && u.since(LangOptions::CXX20)) {
      // C++20: parentheses initialize members if no constructor fits.
      SmallVector<Decl *> constructors;
      SmallVector<Candidate> candidates;
      constructorsOf(*type->record, constructors);
      u.overloading.addCandidates(cx, constructors, NodeId::None, args, {}, true, candidates);
      if (candidates.empty() && !cx.failed())
        return aggregateList(cx, type, args, loc, loc, /*is_braced=*/false, /*checks_narrowing=*/false);
    }
    return constructFrom(cx, type, args, /*with_explicit=*/true, loc, is_base);
  }
  if (args.size() != 1) {
    if (type->isArray() && u.since(LangOptions::CXX20)) {
      QualType array = type;
      return initializeArray(cx, array, bracedList(cx, args, loc), loc, /*is_braced=*/false);
    }
    return cx.fail(loc, "excess elements in " +
                            std::string(type->isArray()    ? "array"
                                        : type->isRecord() ? (type->record->is_union ? "union" : "struct")
                                                           : "scalar") +
                            " initializer");
  }
  if (type->isArray()) {
    QualType array = type;
    const bool is_element = u.since(LangOptions::CXX20) && !cx.typeOf(args[0])->isArray();
    return initializeArray(cx, array, is_element ? bracedList(cx, args, loc) : args[0], loc, !is_element);
  }
  if (type->isBool() && cx.typeOf(args[0])->kind != TypeKind::NullPtr)
    return contextualBool(cx, args[0]);
  if (type->isBool())
    return u.nodes.constant(cx, 0, type, loc);
  if (cx.typeOf(args[0])->isRecord()) {
    const Conversion c = u.overloading.userConversion(cx, args[0], type, /*with_explicit=*/true);
    if (!c)
      return noConversion(cx, args[0], type, "initializing", loc);
    return convertByFunction(cx, args[0], c, type, loc);
  }
  return convertCopy(cx, type, args[0], "initializing", loc);
}

//===----------------------------------------------------------------------===//
// Types that the initializer gives
//===----------------------------------------------------------------------===//

bool Initialization::containsAuto(QualType t) {
  for (;;) {
    if (t->isAuto())
      return true;
    if (!t->isPointer() && !t->isReference() && !t->isArray() && !t->isFunction() && !t->isMemberPointer() &&
        t->kind != TypeKind::Atomic)
      return false;
    t = t.element();
  }
}

QualType Initialization::replaceAuto(QualType t, QualType with) {
  if (!containsAuto(t))
    return t;
  if (t->isAuto())
    return with->isFunction() ? with : u.types.qualified(with, t.quals());
  return u.types.withElement(t, replaceAuto(t.element(), with));
}

// What auto stands for in `pattern` if the whole is `type`; null if they do not match.
static QualType matchAuto(TypeTable &types, QualType pattern, QualType type) {
  for (;;) {
    if (pattern->isAuto()) {
      // The array has the qualifiers of its elements.
      const unsigned quals = type.quals() & ~pattern.quals();
      return quals == type.quals() ? type : types.unqualified(type).with(quals);
    }
    if (pattern->kind != type->kind)
      return {};
    if (pattern->isFunction() && pattern->params.size() != type->params.size())
      return {};
    // No const auto * for a function, but const auto &.
    if (pattern->isPointer() && pattern.element()->isAuto() && pattern.element().quals() &&
        type.element()->isFunction())
      return {};
    pattern = pattern.element(), type = type.element();
  }
}

QualType Initialization::typeOfParameter(QualType pattern, QualType type) {
  const QualType with = matchAuto(u.types, pattern, type);
  if (!with)
    return {};
  const QualType own = replaceAuto(pattern, with).unqualified();
  const bool fits = own->is_dependent || u.overloading.isSame(own, type.unqualified()) ||
                    (own.element() && std::ranges::equal(own->params, type->params) &&
                     u.overloading.isReferenceCompatible(own.element(), type.element()));
  return fits ? own : QualType();
}

bool Initialization::checkTypeConstraint(const Cx &cx, const NameTree &constraint, QualType type) {
  ArgList args{TemplateArg::ofType(type)};
  Tmpl *t = u.templates.conceptOf(cx, constraint, args);
  return t && u.templates.isSatisfied(cx, *t, args, cx.loc(constraint.extent));
}

bool Initialization::checkDeduced(const Cx &cx, const TypeTree *declared, QualType with) {
  while (declared && declared->kind != TypeTreeKind::Auto)
    declared = declared->element;
  if (!declared || !declared->name || with->is_dependent)
    return true;
  const NameTree &constraint = *declared->name;
  if (checkTypeConstraint(cx, constraint, with))
    return true;
  if (cx.failed())
    return false;
  return cx.failTo(cx.locOfType(*declared), "deduced type '" + u.print(with) + "' does not satisfy '" +
                                                textOf(cx.base, constraint.extent) + "'");
}

// auto (*p)(int) = &f: the only function of several that fits `type`, or null. [temp.deduct.call]/6.
Function *Initialization::onlyFunctionFor(const Cx &cx, QualType type, NodeId e) {
  SmallVector<Decl *> found;
  u.overloading.collectOverloads(u.overloading.overloadsOf(cx, e).decls, found);
  Function *only = nullptr;
  for (Decl *d : found) {
    Function *const f = d->kind == DeclKind::Function ? u.overloading.signatureOf(*d) : nullptr;
    if (!f)
      return nullptr;
    if (!u.deduction.satisfiesConstraints(*f))
      continue;
    const QualType own = f->parent && !f->is_static_member ? u.types.memberPointerTo(f->type, f->parent->type)
                         : type->isReference()             ? f->type
                                                           : u.types.pointerTo(f->type);
    if (!typeOfParameter(type->isReference() ? type.element() : type.unqualified(), own))
      continue;
    if (only)
      return nullptr;
    only = f;
  }
  return only;
}

QualType Initialization::deduceAuto(const Cx &cx, QualType type, NodeId e, SourceLoc loc, const TypeTree *declared) {
  if (e == Bad)
    return {};
  const Decl *const v = cx.initialized_variable;
  auto mismatch = [&]() -> QualType {
    if (!cx.failed())
      cx.fail(loc, "variable " + (v && v->name ? "'" + std::string(v->name->name) + "' " : std::string()) +
                       "with type '" + u.print(type) + "' has incompatible initializer of type '" +
                       u.print(cx.typeOf(e)) + "'");
    return {};
  };
  if (type->kind == TypeKind::DecltypeAuto) {
    if (cx.node(e).is(NodeKind::BracedList))
      return mismatch();
    const QualType with = decltypeOf(cx, e);
    return with && checkDeduced(cx, declared, with) ? with : QualType();
  }
  if (cx.node(e).is(NodeKind::OverloadSet)) {
    Function *f = u.overloading.onlyFunction(cx, e);
    if (!f && !cx.failed())
      f = onlyFunctionFor(cx, type, e);
    if (!f) {
      if (!cx.failed())
        cx.fail(loc, "reference to overloaded function could not be resolved");
      return {};
    }
    e = u.operators.functionValue(cx, *f, e, loc);
    if (e == Bad)
      return {};
  }
  QualType from = cx.typeOf(e);
  if (from->isVoid() && !type->isAuto())
    return mismatch();
  QualType with;
  if (type->isReference()) {
    const QualType target = type.element();
    if (type->kind == TypeKind::RValueReference && target->isAuto() && !target.quals() && cx.node(e).isLValue() &&
        !cx.node(e).isXValue())
      with = u.types.referenceTo(from, false);
    else
      with = matchAuto(u.types, target, from);
  } else {
    if (from->isArray())
      from = u.types.pointerTo(u.types.qualified(from.element(), from.quals()));
    else if (from->isFunction())
      from = u.types.pointerTo(from);
    // _Atomic auto x = value; but as in clang no atomic value.
    const bool is_atomic = type->kind == TypeKind::Atomic;
    if (!is_atomic || from->kind != TypeKind::Atomic)
      with = matchAuto(u.types, (is_atomic ? type.element() : type).unqualified(), from.unqualified());
  }
  if (!with)
    return mismatch();
  return checkDeduced(cx, declared, with) ? replaceAuto(type, with) : QualType();
}

bool Initialization::checkSameAuto(const Cx &cx, DeducedAuto &first, QualType declared, const VariableTree &t,
                                   QualType type) {
  const bool is_class = declared->kind == TypeKind::TemplateId;
  if ((!is_class && !containsAuto(declared)) || type->is_dependent)
    return true;
  if (declared->isReference())
    declared = declared.element(), type = type.element();
  const QualType with = is_class ? type.unqualified() : matchAuto(u.types, declared.unqualified(), type.unqualified());
  if (!with || !t.name || with->is_dependent)
    return true;
  if (first.type && first.type->canonical != with->canonical)
    return cx.failTo(cx.locOfType(*t.type), (is_class                           ? "template arguments deduced as '"
                                             : declared->kind == TypeKind::Auto ? "'auto' deduced as '"
                                                                                : "'decltype(auto)' deduced as '") +
                                                u.print(first.type) + "' in declaration of '" +
                                                std::string(first.name->name) + "' and deduced as '" + u.print(with) +
                                                "' in declaration of '" + std::string(t.name->name) + "'");
  if (!first.type)
    first = {with, t.name};
  return true;
}

bool Initialization::deduceInitialized(const Cx &cx, QualType &type, std::span<const NodeId> args, bool is_list,
                                       InitKind kind, SourceLoc loc, const TypeTree *declared) {
  if (std::ranges::find(args, Bad) != args.end())
    return false;
  auto set = [&](QualType deduced) {
    if (deduced)
      type = deduced;
    return bool(deduced);
  };
  if (type->kind == TypeKind::TemplateId) {
    if (!u.since(LangOptions::CXX17))
      return bool(u.type_trees.failDeduced(cx, type, loc, ""));
    const QualType own = u.deduction.deduceClass(cx, u.templates.templateOf(*type->decl), args, is_list, kind, loc);
    return own && set(own.with(type.quals()));
  }
  if (type->isArray() && type.element()->kind == TypeKind::TemplateId)
    return cx.unsupported(loc, "array of a deduced class"), false;
  if (args.size() != 1)
    return cx.failTo(loc, "initializer for variable with deduced type contains multiple expressions");
  if (!is_list)
    return set(deduceAuto(cx, type, args[0], loc, declared));
  const SmallVector<NodeId> items = listOf(cx, args[0]);
  if (kind == InitKind::Direct && items.size() == 1)
    return set(deduceAuto(cx, type, items[0], loc, declared));
  const bool is_reference = type->isReference() && type.element()->isAuto();
  QualType element;
  for (NodeId item : items) {
    // [temp.deduct.call]/1: {2} in {S{1}, {2}} is not deduced from.
    if (cx.node(item).is(NodeKind::BracedList))
      continue;
    const QualType own = deduceAuto(cx, u.types.get(TypeKind::Auto), item, loc);
    if (!own)
      return false;
    if (element && own->canonical != element->canonical)
      return cx.failTo(loc, "deduced conflicting types ('" + u.print(element) + "' vs '" + u.print(own) +
                                "') for initializer list element type");
    element = own;
  }
  if (!element || (!is_reference && type.unqualified()->kind != TypeKind::Auto))
    return cx.failTo(loc, "cannot deduce actual type for variable with type 'auto' from initializer list");
  const QualType list = u.templates.initializerListOf(cx, element, loc);
  return list && set(is_reference ? replaceAuto(type, list) : list.with(type.quals()));
}

QualType Initialization::decltypeOf(const Cx &cx, NodeId e) {
  if (e == Bad)
    return {};
  // (f) is an expression, not the name of f.
  if (cx.node(e).is(NodeKind::OverloadSet) && cx.node(e).flags & Node::Paren) {
    e = u.operators.resolveName(cx, e);
    if (e == Bad)
      return {};
    cx.node(e).flags |= Node::Paren;
  }
  const Node n = cx.node(e);
  if (n.is(NodeKind::MemberAccess) && u.operators.resolveName(cx, e) == Bad)
    return {};
  if (!(n.flags & Node::Paren)) {
    // p->s, where s is a static member, a variable template or an enumerator.
    if (n.is(NodeKind::Comma) && n.flags & Node::Implicit)
      return decltypeOf(cx, n.b);
    if (n.is(NodeKind::OverloadSet)) {
      Function *f = u.overloading.onlyFunction(cx, e);
      if (!f) {
        if (!cx.failed())
          cx.fail(n.loc, "reference to overloaded function could not be resolved");
        return {};
      }
      if (!u.decls.result(as<Fn>(*f), cx, n.loc) ||
          !u.operators.checkAccess(cx, *f, n.loc, u.overloading.overloadsOf(cx, e).naming))
        return {};
      if (f->is_deleted)
        return cx.fail(n.loc, "attempt to use a deleted function"), QualType();
      if (!(n.extra & AddressTaken)) {
        if (f->parent && (!f->is_static_member || f->hasExplicitObject()))
          return cx.fail(n.loc, "reference to non-static member function must be called"), QualType();
        return u.decls.isNoexcept(*f), f->type;
      }
      const NodeId value = u.operators.resolveName(cx, e);
      return value == Bad ? QualType() : cx.typeOf(value);
    }
    // What is captured has the type that it has outside.
    if (u.operators.isInLambda(cx))
      if (const Node &m = n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::Load) ? cx.node(cx.node(n.a).a) : n;
          m.is(NodeKind::Member))
        for (const Capture &c : u.operators.currentCaptures(cx))
          if (c.field == m.decl && c.variable) {
            if (c.variable->is_binding) {
              // decltype(auto) y = x; only asks for the type: the object that x is a part of is not captured.
              Cx unevaluated = cx;
              unevaluated.is_unevaluated = true;
              return decltypeOf(unevaluated, u.operators.nameBinding(unevaluated, *c.variable, n.loc));
            }
            const QualType element = as<Var>(c.variable)->tuple_element();
            return element ? element : c.variable->type;
          }
    if (n.is(NodeKind::DeclRef) || n.is(NodeKind::Member))
      return n.decl->kind != DeclKind::Function && !(n.flags & Node::Binding) ? n.decl->type : n.type;
    // The object of a reference.
    if (n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::Load) && cx.typeOf(n.a)->isReference() &&
        (cx.node(cx.node(n.a).a).is(NodeKind::DeclRef) || cx.node(cx.node(n.a).a).is(NodeKind::Member))) {
      const Decl *d = cx.node(cx.node(n.a).a).decl;
      const QualType element = d->kind == DeclKind::Variable ? as<Var>(d)->tuple_element() : QualType();
      return element ? element : cx.typeOf(n.a);
    }
    // nameVariable() replaces a reference to an object with static storage by its value.
    if (n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::Cast) && cx.typeOf(n.a)->isReference() &&
        !n.type->isFunction())
      return cx.typeOf(n.a);
    // An element of an array.
    if (n.flags & Node::Binding)
      return n.type;
  } else if (!n.isXValue()) {
    // What would be captured has the type of the member.
    const bool is_reference = n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::Load) && cx.typeOf(n.a)->isReference();
    const Node &named = is_reference ? cx.node(cx.node(n.a).a) : n;
    if (named.is(NodeKind::DeclRef) && named.decl->kind == DeclKind::Variable) {
      const auto &v = as<Variable>(*named.decl);
      const bool is_automatic = v.function && (v.is_local || v.is_parameter);
      const bool is_in_lambda = cx.state->lambda || u.operators.isInLambda(cx);
      if (const QualType type = is_automatic && !is_in_lambda ? u.operators.typeInSignature(v, cx) : QualType())
        return u.types.referenceTo(type, false);
    }
  }
  if (n.isXValue())
    return u.types.referenceTo(n.type, true);
  if (n.isLValue() || n.type->isFunction())
    return u.types.referenceTo(n.type, false);
  return n.type;
}
} // namespace lamvil::front
