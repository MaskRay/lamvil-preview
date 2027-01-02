//===- Classes.cpp - Objects of classes -----------------------------------===//
#include "Lower/FunctionLowering.h"

using namespace lamvil;
using namespace lamvil::hir;
using HK = hir::TypeKind;

namespace {} // namespace

static uint64_t countOf(QualType t) {
  uint64_t count = 1;
  for (; t->isArray(); t = t.element())
    count *= t->count;
  return count;
}

bool FunctionLowering::needsDestructor(QualType t) {
  t = elementOf(t);
  return t->isRecord() && !t->record->has_trivial_destructor;
}

static bool mayThrow(const Function &f) { return !f.type.isNoexcept() && !f.attrs.nothrow; }

//===----------------------------------------------------------------------===//
// Bases and virtual tables
//===----------------------------------------------------------------------===//

OpId FunctionLowering::tablePointer(OpId object) { return loadValue(l.ptr, object, 8, false, l.vtable_tag); }

// The offset of a virtual base is in the virtual table.
Address FunctionLowering::virtualBaseAddress(Address object, const Record &r, const Record &base) {
  OpId p = materialize(object);
  OpId offset = loadValue(l.i64, pointerOffset(tablePointer(p), findVirtualBase(r, &base)->vbase_offset), 8);
  return {append(Opcode::GEP, l.ptr, InBounds, {p, offset}, 1), 0};
}

// Whether no other object can have the object `n` as a base.
bool FunctionLowering::isCompleteObject(NodeId id) const {
  const Node &n = body[id];
  if (n.is(NodeKind::DeclRef) || n.is(NodeKind::Member) || n.is(NodeKind::CompoundLiteral))
    return true;
  // The object of a complete constructor or destructor.
  const bool is_structor =
      fn.function_kind == FunctionKind::Constructor || fn.function_kind == FunctionKind::Destructor;
  return is_structor && variant == Variant::Complete && n.is(NodeKind::Deref) && body[n.a].is(NodeKind::Load) &&
         body[body[n.a].a].is(NodeKind::DeclRef) && body[body[n.a].a].decl == fn.this_param;
}

// `n`: ToBase.
Place FunctionLowering::baseOf(const Node &n) {
  std::vector<uint32_t> path{uint32_t(n.b)};
  NodeId root = n.a;
  for (; body[root].is(NodeKind::ToBase); root = body[root].a)
    path.push_back(uint32_t(body[root].b));
  const Record &complete = *body[root].type->record;
  const bool is_complete = isCompleteObject(root);
  Place p = lvalue(root);
  const Address object = p.address;
  const Record *r = &complete;
  for (size_t i = path.size(); i--;) {
    const BaseClass &b = r->bases[path[i]];
    if (!b.is_virtual) {
      p = part(p, b.record->type, b.offset);
    } else {
      p.address = is_complete
                      ? Address{object.base, object.offset + int64_t(findVirtualBase(complete, b.record)->offset)}
                      : virtualBaseAddress(p.address, *r, *b.record);
      p.align = b.record->nonvirtual_align;
    }
    r = b.record;
  }
  p.type = n.type;
  p.outer = nullptr;
  return p;
}

// The part of the table of tables that the constructor or destructor of a base takes.
OpId FunctionLowering::partOfVTT(Subobject base) {
  const Record &r = *fn.parent;
  const uint32_t index = vttLayout(r).partOf(base);
  return variant == Variant::Base ? pointerOffset(vtt, 8 * index) : symbolAddress(l.tableOfTablesSymbol(r), 8 * index);
}

void FunctionLowering::setTablePointers() {
  const Record &r = *fn.parent;
  OpId object = loadValue(l.ptr, slotOf(*fn.this_param), 8);
  const VTableGroup &group = l.groupOf(r);
  const bool uses_vtt = variant == Variant::Base && !r.virtual_bases.empty();
  const VTTLayout layout = uses_vtt ? vttLayout(r) : VTTLayout();
  for (const VTablePointer &p : vtablePointers(r)) {
    Address to{object, int64_t(p.base.offset)};
    OpId table;
    if (uses_vtt && (p.nearest_virtual || !p.base.record->virtual_bases.empty()))
      table = loadValue(l.ptr, pointerOffset(vtt, 8 * layout.pointerOf(p.base)), 8);
    else
      table = symbolAddress(l.tableSymbol(r), 8 * group.addressPoint(p.base));
    if (uses_vtt && p.nearest_virtual) {
      to = virtualBaseAddress({object, 0}, r, *p.nearest_virtual);
      to.offset = p.offset_from_virtual;
    }
    storeValue(table, materialize(to), 8, false, l.vtable_tag);
  }
}

//===----------------------------------------------------------------------===//
// Construction
//===----------------------------------------------------------------------===//

void FunctionLowering::nullMemberPointers(const Place &to, QualType type, bool is_base) {
  auto store = [&](uint64_t at) {
    storeValue(longInteger(-1), materialize(part(to, to.type, at).address), std::min(8u, to.align));
  };
  forEachMemberPointer(type, 0, store, is_base);
}

// Nothing refers to `to` yet.
void FunctionLowering::construct(const Node &n, const Place &to) {
  const Function &f = *as<Function>(n.decl);
  const bool is_base = n.extra & BaseVariant;
  if (n.extra & ZeroFirst) {
    if (const uint64_t size = is_base ? f.parent->nonvirtual_size : writableSizeOf(to); size && !f.parent->is_empty)
      setMemory(materialize(to.address), integer(l.i8, 0), longInteger(size), to.align);
    nullMemberPointers(to, n.type, is_base);
  }
  const std::span<const NodeId> args = body.argsOf(n);
  if (f.is_trivial) {
    if (!args.empty())
      copyObject(to, {pointer(args[0]), n.type, alignOf(n.type)});
    return;
  }
  Variant v = is_base ? Variant::Base : Variant::Complete;
  Callee callee{.type = f.type, .function = &f};
  callee.object = materialize(to.address);
  if (is_base && !f.parent->virtual_bases.empty())
    callee.vtt = partOfVTT(current_part);
  if (&n == delegate) {
    v = variant;
    callee.vtt = vtt;
  }
  callee.address = symbolAddress(l.symbolOf(f, v));
  call(callee, args, f.type.element(), nullptr);
}

// `to`: the first element. Gives those from `first` on the value; void for what is done to each. `done`: the slot of
// the cleanup of an array around them, which has `num_before` innermost elements in front of `to`.
void FunctionLowering::fillArray(const Place &to, OpId first, OpId count, NodeId value, NodeId index, OpId done,
                                 uint64_t num_before) {
  if (f[first].opc == Opcode::ConstInt && f[count].opc == Opcode::ConstInt && f.constBits(first) >= f.constBits(count))
    return;
  const bool is_effect = body[value].type->isVoid();
  const QualType element = to.type;
  const uint64_t size = is_effect ? 0 : sizeOf(element);
  OpId base = is_effect ? OpId::None : materialize(to.address);
  const LabelId head = newLabel(), start = newLabel(), end = newLabel();
  const size_t outer = cleanups.size();
  const uint64_t num_inner = countOf(element);
  auto inner_elements = [&](OpId n) {
    if (num_inner != 1)
      n = arithmetic(Opcode::Mul, n, longInteger(num_inner));
    return num_before ? arithmetic(Opcode::Add, n, longInteger(num_before)) : n;
  };
  if (done == OpId::None && !is_effect && canLeaveExpressions() && needsDestructor(element))
    done = pushDestroyElements(element, base, inner_elements(first));
  const size_t inner = cleanups.size();
  const BlockId outer_conditional = std::exchange(conditional_block, BlockId::None);
  const BlockId before = block;
  branch(head);
  place(head, true);
  OpId op = f.createPhi(l.i64, 0, 2);
  f.append(block, op);
  incoming.push({op, before, first});
  branch(compare(Pred::EQ, op, count), end, start);
  place(start);
  if (index != NodeId::None)
    opaque_values.push_back({index, {op, OpId::None}});
  if (is_effect) {
    discard(value);
  } else {
    OpId address = append(Opcode::GEP, l.ptr, InBounds, {base, op}, uint32_t(size));
    initialize({{address, 0}, element, uint32_t(std::min<uint64_t>(to.align, size & -size))}, value);
  }
  requireBlock();
  if (index != NodeId::None)
    opaque_values.pop_back();
  popCleanups(inner);
  requireBlock();
  OpId next = arithmetic(Opcode::Add, op, longInteger(1));
  if (done != OpId::None)
    storeValue(inner_elements(next), done, 8);
  incoming.push({op, block, next});
  branch(head);
  place(end);
  requireBlock();
  conditional_block = outer_conditional;
  while (cleanups.size() > outer)
    deactivate(cleanups.size() - 1);
}

void FunctionLowering::fill(const Node &n, const Place &to) {
  Place p = to;
  p.type = n.type.element();
  if (n.type->isArray() && (body[n.a].type->isVoid() || sizeOf(n.type)))
    fillArray(p, longInteger(0), longInteger(n.type->count), n.a, n.b);
}

//===----------------------------------------------------------------------===//
// Destruction
//===----------------------------------------------------------------------===//

// `part`: which base of the object of this function it is.
void FunctionLowering::callDestructor(const Record &r, OpId object, Variant v, Subobject part) {
  if (r.has_trivial_destructor || !r.destructor)
    return;
  const uint32_t symbol = l.symbolOf(*r.destructor, v);
  const bool may_unwind = mayThrow(*r.destructor);
  if (v != Variant::Base || r.virtual_bases.empty())
    simpleCall(symbol, l.structorResult(v), {object}, may_unwind);
  else
    simpleCall(symbol, l.structorResult(v), {object, part.record == fn.parent ? vtt : partOfVTT(part)}, may_unwind);
}

void FunctionLowering::destroy(QualType type, Address address, Variant v, Subobject part) {
  if (type->isArray())
    destroyElements(elementOf(type), materialize(address), longInteger(countOf(type)));
  else
    callDestructor(*type->record, materialize(address), v, part);
}

// From the last to the first.
void FunctionLowering::destroyElements(QualType element, OpId begin, OpId count) {
  if (const uint64_t inner = countOf(element); element->isArray()) {
    count = arithmetic(Opcode::Mul, count, longInteger(inner));
    element = elementOf(element);
  }
  const Record &r = *element->record;
  if (r.has_trivial_destructor)
    return;
  const uint64_t size = sizeOf(element);
  if (mayThrow(*r.destructor)) {
    // It goes on with the others if one throws.
    OpId destructor = symbolAddress(l.symbolOf(*r.destructor, Variant::Complete));
    runtimeCall("__cxa_vec_dtor", l.void_type, {begin, count, longInteger(size), destructor}, true);
    return;
  }
  const LabelId head = newLabel(), start = newLabel(), end = newLabel();
  const BlockId before = block;
  branch(head);
  place(head, true);
  OpId op = f.createPhi(l.i64, 0, 2);
  f.append(block, op);
  incoming.push({op, before, count});
  branch(compare(Pred::EQ, op, longInteger(0)), end, start);
  place(start);
  OpId next = arithmetic(Opcode::Sub, op, longInteger(1));
  callDestructor(r, append(Opcode::GEP, l.ptr, InBounds, {begin, next}, uint32_t(size)), Variant::Complete);
  incoming.push({op, block, next});
  branch(head);
  place(end);
}

// `n`: Destroy.
void FunctionLowering::destroyNode(const Node &n) {
  const Function &destructor = *as<Function>(n.decl);
  OpId object = materialize(lvalue(n.a).address);
  if (!n.extra)
    return callDestructor(*destructor.parent, object, Variant::Complete);
  callVirtualDestructor(destructor, object, Variant::Complete);
}

void FunctionLowering::callVirtualDestructor(const Function &destructor, OpId object, Variant v) {
  const int64_t slot = l.tableOffset(destructor) + (v == Variant::Deleting ? 8 : 0);
  OpId address = loadValue(l.ptr, pointerOffset(tablePointer(object), slot), 8);
  const Param param{l.ptr, Extension::None, false, 0, 0};
  CallInfo info;
  const TypeId result = l.structorResult(v);
  info.abi = info.signature =
      l.signatureId({&param, 1}, {result, Extension::None, false, 0, 0}, false, destructor.type->convention);
  info.may_unwind = l.options.exceptions && mayThrow(destructor);
  callOrInvoke(result, std::array{object, address}, info);
}

//===----------------------------------------------------------------------===//
// The parts of an object in constructors and destructors
//===----------------------------------------------------------------------===//

// The object of Initialize or DestroyLater. Virtual bases are where the complete object has them.
Place FunctionLowering::partOfThis(const Node &n, Subobject &base) {
  const Place p = lvalue(n.a);
  base = {};
  if (n.extra & OfDelegate)
    base = {fn.parent, 0};
  if (!(n.extra & OfBase))
    return p;
  const Record &r = *p.type->record;
  uint64_t offset = 0;
  if (n.extra & OfVirtualBase) {
    offset = findVirtualBase(*fn.parent, &r)->offset;
  } else {
    for (const BaseClass &b : fn.parent->bases)
      if (!b.is_virtual && b.record == &r)
        offset = b.offset;
  }
  base = {&r, offset};
  return p;
}

void FunctionLowering::initializePart(const Node &n) {
  if (n.extra & OfVirtualBase && variant != Variant::Complete)
    return;
  Subobject base;
  const Place p = partOfThis(n, base);
  const Subobject outer = std::exchange(current_part, base);
  if (n.extra & OfDelegate) {
    delegate = &body[n.b];
    while (delegate->is(NodeKind::FullExpr))
      delegate = &body[delegate->a];
  }
  NodeId value = n.b;
  while (body[value].is(NodeKind::FullExpr))
    value = body[value].a;
  if (const Record *r = base.record;
      r && body[value].is(NodeKind::Call) && r->has_trivial_copy && r->size != r->data_size) {
    // The function may write to the padding, where something else is.
    const Place whole = temporary(p.type);
    initialize(whole, n.b);
    copyObject(p, whole);
  } else {
    initialize(p, n.b);
  }
  current_part = outer;
  requireBlock();
}

void FunctionLowering::destroyPartLater(const Node &n) {
  if (n.extra & OfVirtualBase && variant != Variant::Complete)
    return;
  Subobject base;
  const Place p = partOfThis(n, base);
  const Variant v = n.extra & OfDelegate ? variant : n.extra & OfBase ? Variant::Base : Variant::Complete;
  const bool is_destructor = fn.function_kind == FunctionKind::Destructor;
  if (!is_destructor && !l.options.exceptions)
    return;
  Cleanup c{.kind = Cleanup::Destroy, .scope = scope};
  c.is_normal = is_destructor, c.is_unwinding = true;
  c.type = p.type, c.address = p.address, c.variant = v, c.part = base;
  pushCleanup(std::move(c));
}

//===----------------------------------------------------------------------===//
// Static variables
//===----------------------------------------------------------------------===//

void FunctionLowering::registerDestructor(const Variable &v) {
  if (!needsDestructor(v.type) || v.attrs.no_destroy || v.has_constant_destruction)
    return;
  const uint32_t destructor =
      v.type->isArray() ? l.arrayDestructorSymbol(v.type) : l.symbolOf(*v.type->record->destructor, Variant::Complete);
  runtimeCall(v.tls == TLSKind::None ? "__cxa_atexit"
              : m.target.isMacOS()   ? "_tlv_atexit"
                                     : "__cxa_thread_atexit",
              l.i32, {symbolAddress(destructor), entityAddress(v, true), symbolAddress(l.handleSymbol())});
}

// Initializes a variable of the file, or one of a function when control reaches it for the first time.
void FunctionLowering::guardedInit(const Node &n) {
  const Variable &v = *as<Variable>(n.decl);
  const bool is_local = v.linkage == hir::Linkage::None, is_thread = v.tls != TLSKind::None;
  if (is_thread && !is_local)
    l.addThreadInitializer(v, l.symbolOf(fn));
  auto run = [&] {
    if (n.a != NodeId::None) {
      const Place p{{entityAddress(v, true), 0}, v.type, std::max(alignOf(v.type), v.attrs.align)};
      initialize(p, n.a);
      requireBlock();
    }
  };
  if (!is_local && l.linkageOf(v) != DataLinkage::LinkOnce) {
    run();
    return registerDestructor(v);
  }
  OpId guard = symbolAddress(l.guardSymbol(v));
  if (is_thread)
    guard = intrinsic(Intrinsic::ThreadLocalAddress, l.ptr, {guard});
  const bool uses_lock = is_local && !is_thread && l.options.threadsafe_statics;
  const LabelId first = newLabel(), start = newLabel(), end = newLabel();
  OpId state = uses_lock ? atomicLoad(l.i8, guard, 2) : loadValue(l.i8, guard, 8);
  branch(compare(Pred::EQ, state, integer(l.i8, 0)), first, end);
  place(first);
  if (!uses_lock) {
    if (!is_local)
      storeValue(integer(l.i8, 1), guard, 8);
    run();
    registerDestructor(v);
    if (is_local)
      storeValue(integer(l.i8, 1), guard, 8);
    branch(end);
    return place(end);
  }
  OpId is_mine = runtimeCall("__cxa_guard_acquire", l.i32, {guard});
  branch(compare(Pred::NE, is_mine, integer(l.i32, 0)), start, end);
  place(start);
  const size_t index = cleanups.size();
  Cleanup c{.kind = Cleanup::AbortGuard, .scope = scope};
  c.is_normal = false, c.is_unwinding = true;
  c.value = guard;
  pushCleanup(std::move(c));
  run();
  registerDestructor(v);
  if (index != cleanups.size())
    deactivate(index);
  runtimeCall("__cxa_guard_release", l.void_type, {guard});
  branch(end);
  place(end);
}

//===----------------------------------------------------------------------===//
// new and delete
//===----------------------------------------------------------------------===//

// The call that frees memory, as a cleanup; size and align are only used if the function takes them.
FunctionLowering::Cleanup FunctionLowering::freeing(const Function &function, unsigned flags, OpId pointer, OpId size,
                                                    uint32_t align) {
  Cleanup c{.kind = Cleanup::Free, .scope = scope};
  c.is_unwinding = true;
  c.function = &function, c.value = pointer;
  const Param param{l.i64, Extension::None, false, 0, 0};
  if (flags & DeleteSized)
    c.args.push_back(size), c.params.push_back(param);
  if (flags & DeleteAligned)
    c.args.push_back(longInteger(align)), c.params.push_back(param);
  return c;
}

void FunctionLowering::callDestroyingDelete(const Function &function, unsigned flags, OpId object, const Record &r) {
  Address p{object, 0};
  SmallVector<uint32_t> path;
  findBasePath(r, *function.parent, path);
  const Record *from = &r;
  for (uint32_t i : path) {
    const BaseClass &b = from->bases[i];
    b.is_virtual ? void(p = virtualBaseAddress(p, *from, *b.record)) : void(p.offset += b.offset);
    from = b.record;
  }
  // The tag has no bytes.
  Cleanup c = freeing(function, flags, materialize(p), longInteger(sizeOf(r.type)), alignOf(r.type));
  c.may_unwind = mayThrow(function);
  runCleanup(c);
}

// The function of the library that only gives back its argument.
static bool isPlacementNew(const Function &f) {
  return !f.parent && f.type->params.size() == 2 && f.type->params[1]->isPointer() &&
         f.type->params[1].element()->isVoid() && !f.type->params[1].element().quals();
}

// Calls operator new. `align`: 0 if it does not get that. `out`: all that it gets.
OpId FunctionLowering::allocate(const Function &function, OpId bytes, uint32_t align, std::span<const NodeId> placement,
                                PassedArgs &out) {
  ArgRegs regs{.convention = function.type->convention};
  --regs.num_gp;
  out.values.push_back(bytes);
  out.params.push_back({l.i64, Extension::None, false, 0, 0});
  if (align) {
    --regs.num_gp;
    out.values.push_back(longInteger(align));
    out.params.push_back({l.i64, Extension::None, false, 0, 0});
  }
  passArguments(placement, placement.size(), regs, out);
  if (!out.cleanups.empty())
    return fail("argument of operator new that it destroys", l.ptr);
  CallInfo call;
  const Param result{l.ptr, Extension::None, false, 0, 0};
  call.abi = call.signature = l.signatureId(out.params, result, function.type->is_variadic, function.type->convention);
  call.may_unwind = l.options.exceptions && mayThrow(function);
  call.returns_no_alias = !function.parent && placement.empty();
  SmallVector<OpId, 8> operands = out.values;
  operands.push_back(entityAddress(function));
  return callOrInvoke(l.ptr, operands, call);
}

OpId FunctionLowering::newObject(const Node &n) {
  const NewInfo &info = body.news[uint32_t(n.a)];
  const uint64_t size = sizeOf(info.type);
  const uint32_t align = alignOf(info.type);
  const bool is_array = info.count != NodeId::None;
  OpId count = OpId::None, bytes = longInteger(size);
  if (is_array) {
    count = scalar(info.count);
    const uint64_t most = (INT64_MAX - info.cookie) / std::max<uint64_t>(size, 1);
    // The front end does not refuse an invalid length that is no constant expression: (f(), -1).
    if (f[count].opc == Opcode::ConstInt && f.constBits(count) >= info.num_inits && f.constBits(count) <= most) {
      bytes = longInteger(f.constBits(count) * size + info.cookie);
    } else {
      OpId is_invalid = compare(Pred::UGT, count, longInteger(most));
      if (info.num_inits)
        is_invalid = arithmetic(Opcode::Or, is_invalid, compare(Pred::ULT, count, longInteger(info.num_inits)));
      // As by clang, the allocation function gets a size that is never there. [expr.new]/8 wants
      // std::bad_array_new_length, but the call that throws it makes other functions be inlined: 7-Zip gets 8% larger.
      bytes = arithmetic(Opcode::Add, arithmetic(Opcode::Mul, count, longInteger(size)), longInteger(info.cookie));
      bytes = select(is_invalid, longInteger(-1), bytes);
    }
  }

  PassedArgs placement;
  const OpId pointer = isPlacementNew(*info.allocate)
                           ? scalar(info.placement[0])
                           : allocate(*info.allocate, bytes, info.has_align ? align : 0, info.placement, placement);

  const bool has_value = info.init != NodeId::None || info.filler != NodeId::None;
  const bool may_be_null = info.may_return_null && (has_value || info.cookie);
  const LabelId start = newLabel(), end = newLabel();
  const BlockId before = block, outer_conditional = conditional_block;
  if (may_be_null) {
    if (conditional_block == BlockId::None)
      conditional_block = block;
    branch(compare(Pred::EQ, pointer, f.getConst(Opcode::ConstNull, l.ptr, 0)), end, start);
    place(start);
  }
  const size_t index = cleanups.size();
  const bool is_freed = info.free && has_value && l.options.exceptions && !isPlacementNew(*info.allocate);
  if (is_freed) {
    Cleanup c = freeing(*info.free, info.frees_with_size * DeleteSized | info.frees_with_align * DeleteAligned, pointer,
                        bytes, align);
    c.is_normal = false;
    if (!info.placement.empty()) {
      c.args.assign(placement.values.begin() + 1, placement.values.end());
      c.params.assign(placement.params.begin() + 1, placement.params.end());
    }
    pushCleanup(std::move(c));
  }
  OpId object = pointer;
  if (info.cookie) {
    object = pointerOffset(pointer, info.cookie);
    // The number of the innermost elements.
    const uint64_t inner = countOf(info.type);
    const OpId num = inner == 1 ? count : arithmetic(Opcode::Mul, count, longInteger(inner));
    if (m.target.isMacOS()) {
      storeValue(longInteger(sizeOf(elementOf(info.type))), pointer, 8);
      storeValue(num, pointerOffset(pointer, 8), 8);
    } else {
      storeValue(num, pointerOffset(object, -8), 8);
    }
  }
  if (!is_array) {
    Place p{{object, 0}, info.type, align};
    p.is_whole_object = info.placement.empty();
    if (info.init != NodeId::None)
      initialize(p, info.init);
  } else {
    const size_t elements = cleanups.size();
    OpId done = OpId::None;
    if (info.init != NodeId::None) {
      if (info.filler != NodeId::None && canLeaveExpressions() && needsDestructor(info.type))
        done = pushDestroyElements(info.type, object, longInteger(0));
      initialize({{object, 0}, body[info.init].type, align}, info.init);
      requireBlock();
      if (done != OpId::None)
        storeValue(longInteger(info.num_inits * countOf(info.type)), done, 8);
    }
    if (info.filler != NodeId::None) {
      const Node &filler = body[info.filler];
      const bool is_zero = ((filler.is(NodeKind::IntConst) || filler.is(NodeKind::FloatConst)) && !filler.int_value) ||
                           (filler.is(NodeKind::InitList) && body.initsOf(filler).empty());
      if (is_zero && !hasMemberPointer(info.type)) {
        OpId rest =
            arithmetic(Opcode::Mul, arithmetic(Opcode::Sub, count, longInteger(info.num_inits)), longInteger(size));
        setMemory(pointerOffset(object, info.num_inits * size), integer(l.i8, 0), rest, 1);
      } else {
        fillArray({{object, 0}, info.type, align}, longInteger(info.num_inits), count, info.filler, NodeId::None, done);
      }
    }
    if (done != OpId::None)
      deactivate(elements);
  }
  requireBlock();
  if (is_freed)
    deactivate(index);
  if (!may_be_null)
    return object;
  conditional_block = outer_conditional;
  const Incoming values[] = {{OpId::None, before, f.getConst(Opcode::ConstNull, l.ptr, 0)},
                             {OpId::None, block, object}};
  branch(end);
  place(end);
  return phi(l.ptr, values);
}

void FunctionLowering::deleteObject(const Node &n) {
  const Function &function = *as<Function>(n.decl);
  // The number that is stored is that of the innermost elements.
  const QualType type = elementOf(body[n.a].type.element());
  OpId pointer = scalar(n.a);
  const LabelId start = newLabel(), end = newLabel();
  branch(compare(Pred::EQ, pointer, f.getConst(Opcode::ConstNull, l.ptr, 0)), end, start);
  place(start);
  const size_t count = cleanups.size();
  const uint64_t size = isComplete(type) && !type->isVoid() ? sizeOf(type) : 0;
  const uint32_t align = size ? alignOf(type) : 1;
  if (n.extra & DeleteArray) {
    const uint32_t cookie = uint32_t(n.b);
    OpId allocated = pointerOffset(pointer, -int64_t(cookie)), num = OpId::None, bytes = OpId::None;
    if (cookie) {
      num = loadValue(l.i64, pointerOffset(pointer, m.target.isMacOS() ? 8 - int64_t(cookie) : -8), 8);
      bytes = arithmetic(Opcode::Add, arithmetic(Opcode::Mul, num, longInteger(size)), longInteger(cookie));
    }
    pushCleanup(freeing(function, n.extra & (cookie ? ~0u : ~unsigned(DeleteSized)), allocated, bytes, align));
    if (needsDestructor(type))
      destroyElements(type, pointer, num);
  } else {
    const Record *r = type->isRecord() && needsDestructor(type) ? type->record : nullptr;
    const bool is_virtual = r && r->destructor->is_virtual && !r->is_final && !r->destructor->is_final;
    if (is_virtual && !(n.extra & DeleteGlobal)) {
      callVirtualDestructor(*r->destructor, pointer, Variant::Deleting);
    } else if (n.extra & DeleteDestroying) {
      callDestroyingDelete(function, n.extra, pointer, *type->record);
    } else {
      OpId whole = pointer;
      if (is_virtual) {
        OpId offset = loadValue(l.i64, pointerOffset(tablePointer(pointer), -16), 8);
        whole = append(Opcode::GEP, l.ptr, InBounds, {pointer, offset}, 1);
      }
      pushCleanup(freeing(function, n.extra, whole, longInteger(size), align));
      if (is_virtual)
        callVirtualDestructor(*r->destructor, pointer, Variant::Complete);
      else if (r)
        callDestructor(*r, pointer, Variant::Complete);
    }
  }
  popCleanups(count);
  branch(end);
  place(end);
  requireBlock();
}

//===----------------------------------------------------------------------===//
// Types at run time
//===----------------------------------------------------------------------===//

// What the compiler knows of the way from the class `to` to its base `from`, for the runtime library.
static int64_t castHint(const Record &from, const Record &to) {
  unsigned num_public = 0;
  bool has_virtual = false;
  int64_t offset = 0;
  auto visit = [&](auto &self, const Record &r, int64_t at, bool is_virtual, bool is_public) -> void {
    if (&r == &from) {
      if (is_public)
        has_virtual |= is_virtual, offset = at, ++num_public;
      return;
    }
    for (const BaseClass &b : r.bases)
      self(self, *b.record, at + int64_t(b.offset), is_virtual || b.is_virtual,
           is_public && b.access == Access::Public);
  };
  visit(visit, to, 0, false, true);
  if (has_virtual)
    return -1;
  return num_public == 0 ? -2 : num_public > 1 ? -3 : offset;
}

OpId FunctionLowering::dynamicCast(const Node &n) {
  const QualType from = body[n.a].type.element(), to = n.type.element();
  OpId pointer = scalar(n.a), null = f.getConst(Opcode::ConstNull, l.ptr, 0);
  const bool is_reference = n.extra;
  const LabelId start = newLabel(), end = newLabel();
  OwnedVec<Incoming> values;
  if (!is_reference) {
    values.push({OpId::None, block, null});
    branch(compare(Pred::EQ, pointer, null), end, start);
    place(start);
  }
  OpId v;
  if (to->isVoid()) {
    OpId offset = loadValue(l.i64, pointerOffset(tablePointer(pointer), -16), 8);
    v = append(Opcode::GEP, l.ptr, InBounds, {pointer, offset}, 1);
  } else {
    v = runtimeCall("__dynamic_cast", l.ptr,
                    {pointer, symbolAddress(l.typeInfoSymbol(from.unqualified())),
                     symbolAddress(l.typeInfoSymbol(to.unqualified())),
                     longInteger(castHint(*from->record, *to->record))});
  }
  if (is_reference) {
    branch(compare(Pred::EQ, v, null), start, end);
    place(start);
    runtimeCall("__cxa_bad_cast", l.void_type, {}, true);
    unreachable();
    place(end);
    return v;
  }
  values.push({OpId::None, block, v});
  branch(end);
  place(end);
  return phi(l.ptr, {values.begin(), values.size()});
}

// The std::type_info for `n`.
Place FunctionLowering::typeInfoOf(const Node &n) {
  Place p{{}, n.type, 8};
  if (n.a == NodeId::None) {
    p.address.base = symbolAddress(l.typeInfoSymbol(body[n.b].type));
    return p;
  }
  OpId object = materialize(lvalue(n.a).address);
  NodeId last = n.a;
  while (body[last].is(NodeKind::Comma))
    last = body[last].b;
  if (body[last].is(NodeKind::Deref)) {
    const LabelId start = newLabel(), end = newLabel();
    branch(compare(Pred::EQ, object, f.getConst(Opcode::ConstNull, l.ptr, 0)), start, end);
    place(start);
    runtimeCall("__cxa_bad_typeid", l.void_type, {}, true);
    unreachable();
    place(end);
  }
  p.address.base = loadValue(l.ptr, pointerOffset(tablePointer(object), -8), 8);
  return p;
}

//===----------------------------------------------------------------------===//
// Pointers to members
//===----------------------------------------------------------------------===//

// The function for the object, which it adjusts.
OpId FunctionLowering::methodAddress(NodeId pointer, OpId &object) {
  const Place p = aggregate(pointer);
  OpId target = loadValue(l.i64, materialize(p.address), 8);
  OpId adjustment = loadValue(l.i64, materialize(part(p, p.type, 8).address), 8);
  const bool is_arm = m.target.isMacOS();
  OpId flags = is_arm ? adjustment : target;
  if (is_arm)
    adjustment = arithmetic(Opcode::AShr, adjustment, longInteger(1));
  object = append(Opcode::GEP, l.ptr, 0, {object, adjustment}, 1);
  const LabelId from_table = newLabel(), direct = newLabel(), end = newLabel();
  branch(compare(Pred::NE, arithmetic(Opcode::And, flags, longInteger(1)), longInteger(0)), from_table, direct);
  place(from_table);
  OpId table = tablePointer(object);
  OpId offset = is_arm ? arithmetic(Opcode::And, target, longInteger(UINT32_MAX))
                       : arithmetic(Opcode::Sub, target, longInteger(1));
  OpId slot = append(Opcode::GEP, l.ptr, 0, {table, offset}, 1);
  OwnedVec<Incoming> values;
  values.push({OpId::None, block, loadValue(l.ptr, slot, 8)});
  branch(end);
  place(direct);
  values.push({OpId::None, block, append(Opcode::IntToPtr, l.ptr, 0, {target})});
  branch(end);
  place(end);
  return phi(l.ptr, {values.begin(), values.size()});
}

// A pointer to a member function; those to data are numbers.
void FunctionLowering::memberConstant(const Node &n, const Place &to) {
  const auto *function = as<Function>(targetOf(const_cast<Decl *>(n.decl)));
  const auto [word, adjustment] = l.methodWords(function, int32_t(uint32_t(n.b)));
  OpId target = function && !function->is_virtual ? append(Opcode::PtrToInt, l.i64, 0, {entityAddress(*function)})
                                                  : longInteger(word);
  storeValue(target, materialize(to.address), 8);
  storeValue(longInteger(adjustment), materialize(part(to, to.type, 8).address), 8);
}

// The address of a base, or of the object that has it; null stays null.
OpId FunctionLowering::adjustPointer(const Node &n) {
  OpId pointer = scalar(n.a), null = f.getConst(Opcode::ConstNull, l.ptr, 0);
  const LabelId start = newLabel(), end = newLabel();
  OwnedVec<Incoming> values;
  values.push({OpId::None, block, null});
  branch(compare(Pred::EQ, pointer, null), end, start);
  place(start);
  opaque_values.push_back({n.d, {pointer, OpId::None}});
  values.push({OpId::None, block, scalar(n.c)});
  opaque_values.pop_back();
  values[1].pred = block;
  branch(end);
  place(end);
  return phi(l.ptr, {values.begin(), values.size()});
}

// a <=> b of scalars: the class has one number, -1, 0, 1 or what stands for unordered.
void FunctionLowering::threeWay(const Node &n, const Place &to) {
  const QualType type = body[n.a].type;
  OpId a = scalar(n.a), b = scalar(n.b), less, equal, v = integer(l.i8, 1);
  if (type->isFloat()) {
    less = compareFloat(OLT, a, b), equal = compareFloat(OEQ, a, b);
    v = select(compareFloat(OGT, a, b), v, integer(l.i8, uint8_t(n.extra)));
  } else {
    less = compare(type->isInteger() && isSigned(type) ? Pred::SLT : Pred::ULT, a, b), equal = compare(Pred::EQ, a, b);
  }
  v = select(less, integer(l.i8, 0xff), v);
  v = select(equal, integer(l.i8, 0), v);
  const uint64_t size = sizeOf(n.type);
  if (size > 1)
    v = append(Opcode::SExt, l.integerType(8 * size), 0, {v});
  storeValue(v, materialize(to.address), size);
}

//===----------------------------------------------------------------------===//
// Functions that the source does not have
//===----------------------------------------------------------------------===//

// `is_result`: from the class to its base. Otherwise from the base to the class of the function.
Address FunctionLowering::adjusted(Address p, Adjustment a, bool is_result) {
  if (!is_result)
    p.offset += a.constant;
  if (a.table_offset) {
    OpId object = materialize(p);
    OpId offset = loadValue(l.i64, pointerOffset(tablePointer(object), a.table_offset), 8);
    p = {append(Opcode::GEP, l.ptr, InBounds, {object, offset}, 1), 0};
  }
  if (is_result)
    p.offset += a.constant;
  return p;
}

OpId FunctionLowering::adjustResult(OpId v, Adjustment a) {
  if (result_type->isReference())
    return materialize(adjusted({v, 0}, a, true));
  const OpId null = f.getConst(Opcode::ConstNull, l.ptr, 0);
  const LabelId start = newLabel(), end = newLabel();
  OwnedVec<Incoming> values;
  values.push({OpId::None, block, null});
  branch(compare(Pred::EQ, v, null), end, start);
  place(start);
  v = materialize(adjusted({v, 0}, a, true));
  values.push({OpId::None, block, v});
  branch(end);
  place(end);
  return phi(l.ptr, {values.begin(), values.size()});
}

void FunctionLowering::runCopy(Adjustment object, Adjustment result) {
  object_adjustment = object, result_adjustment = result;
  run();
}

// Calls the function with the same arguments for another object.
void FunctionLowering::runThunk(Adjustment object, Adjustment result) {
  object_adjustment = object;
  addArguments();
  enterFirstBlock();
  std::vector<OpId> operands;
  for (uint32_t i = 0; i != f.num_args; ++i)
    operands.push_back(OpId(i));
  OpId &self = operands[result_info.kind == PassInfo::Memory];
  self = materialize(adjusted({self, 0}, object, false));
  operands.push_back(symbolAddress(l.symbolOf(fn, variant)));
  CallInfo call;
  call.abi = call.signature = info.signature;
  call.may_unwind = l.options.exceptions && mayThrow(fn);
  const TypeId type = info.result;
  OpId v = append(Opcode::Call, type, 0, operands, l.callId(call));
  if (result)
    v = adjustResult(v, result);
  if (type == l.void_type)
    append(Opcode::Ret, l.void_type, 0, {});
  else
    append(Opcode::Ret, l.void_type, 0, {v});
  block = BlockId::None;
  finishBlocks();
}

// The destructor for delete.
void FunctionLowering::runDeletingDestructor() {
  addArguments();
  enterFirstBlock();
  OpId object = OpId(0);
  const Record &r = *fn.parent;
  if (fn.deallocate_flags() & DeleteDestroying) {
    callDestroyingDelete(*fn.deallocate(), fn.deallocate_flags(), object, r);
  } else {
    if (fn.deallocate())
      pushCleanup(freeing(*fn.deallocate(), fn.deallocate_flags(), object, longInteger(r.size), r.align));
    callDestructor(r, object, Variant::Complete);
    popCleanups(0);
  }
  append(Opcode::Ret, l.void_type, 0, {});
  block = BlockId::None;
  finishBlocks();
}

// The address of the variable behind its initialization, if there is any.
void FunctionLowering::runThreadWrapper(const Variable &v, uint32_t initializer, bool is_known) {
  addArguments();
  enterFirstBlock();
  if (initializer != ~0u) {
    OpId function = symbolAddress(initializer);
    const LabelId start = newLabel(), end = newLabel();
    // Another file has a variable that needs no code.
    branch(is_known ? integer(l.i1, 1) : compare(Pred::NE, function, f.getConst(Opcode::ConstNull, l.ptr, 0)), start,
           end);
    place(start);
    CallInfo call;
    call.abi = call.signature = l.signatureId({}, {l.void_type, Extension::None, false, 0, 0}, false);
    append(Opcode::Call, l.void_type, 0, {function}, l.callId(call));
    branch(end);
    place(end);
  }
  append(Opcode::Ret, l.void_type, 0, {entityAddress(v, true)});
  block = BlockId::None;
  finishBlocks();
}

// The first argument is the array.
void FunctionLowering::runArrayDestructor(QualType array) {
  addArguments();
  enterFirstBlock();
  destroy(array, {OpId(0), 0}, Variant::Complete);
  append(Opcode::Ret, l.void_type, 0, {});
  block = BlockId::None;
  finishBlocks();
}

// Its type is void(void *), whatever that of `fn` is.
void FunctionLowering::runNoopCoroutine() {
  enterWithFrame();
  returnNothing();
  finishBlocks();
}

// Makes the function run at exit.
void FunctionLowering::runExitRegistration() {
  addArguments();
  enterFirstBlock();
  if (!fn.type.element()->isVoid())
    fail("destructor function with a result", l.void_type);
  runtimeCall(
      "__cxa_atexit", l.i32,
      {symbolAddress(l.symbolOf(fn)), f.getConst(Opcode::ConstNull, l.ptr, 0), symbolAddress(l.handleSymbol())});
  append(Opcode::Ret, l.void_type, 0, {});
  block = BlockId::None;
  finishBlocks();
}
