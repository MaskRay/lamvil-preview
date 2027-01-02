//===- Function.cpp - Blocks, parameters and the result -------------------===//
#include "Lower/FunctionLowering.h"

namespace lamvil::hir {
//===----------------------------------------------------------------------===//
// Blocks
//===----------------------------------------------------------------------===//

OpId FunctionLowering::append(Opcode opc, TypeId type, unsigned flags, std::span<const OpId> operands, uint32_t extra) {
  if (body.is_strict_fp &&
      (opc == Opcode::FCmp || (opc >= Opcode::FAdd && opc <= Opcode::FRem) || (opc >= Opcode::FPToUI && opc <= Opcode::FPExt)))
    return strictFloat(opc, type, operands);
  OpId id = f.create(opc, type, flags, operands, extra);
  f.append(block, id);
  f.attachments[id].loc = loc;
  return id;
}

void FunctionLowering::setSuccessors(std::span<const LabelId> targets) {
  edges[block] = {succ_labels.size(), uint32_t(targets.size())};
  for (LabelId t : targets) {
    succ_labels.push(t);
    ++labels[t].num_uses;
    if (labels[t].is_finite_loop)
      f.attachments[f.last(block)].meta = FiniteLoop;
  }
  block = BlockId::None;
  is_dead_block = false;
}

void FunctionLowering::branch(LabelId to) {
  if (block == BlockId::None)
    return;
  append(Opcode::Br, l.void_type, 0, {});
  setSuccessors({&to, 1});
}

void FunctionLowering::branch(OpId condition, LabelId if_true, LabelId if_false, Likelihood likelihood) {
  if (block == BlockId::None)
    return;
  if (f[condition].opc == Opcode::ConstInt)
    return branch(f.constBits(condition) ? if_true : if_false);
  // clang gives [[likely]] the branch weights of __builtin_expect, 2000 to 1.
  const uint32_t p = likelihood == Likelihood::Unknown ? 0 : toProbability(2000, 1);
  append(Opcode::CondBr, l.void_type, 0, {condition}, likelihood == Likelihood::Unlikely ? invertProbability(p) : p);
  setSuccessors(std::array{if_true, if_false});
}

void FunctionLowering::place(LabelId label, bool is_forced) {
  LabelState &state = labels[label];
  if (!is_forced && !state.num_uses)
    return; // What is before goes on, if there is something.
  if (block != BlockId::None)
    branch(label);
  has_dead_blocks |= !state.num_uses;
  block = state.block = f.addBlock();
  edges.push({});
}

void FunctionLowering::unreachable() {
  append(Opcode::Unreachable, l.void_type, 0, {});
  block = BlockId::None;
  is_dead_block = false;
}

void FunctionLowering::requireBlock() {
  if (block != BlockId::None)
    return;
  block = f.addBlock();
  edges.push({});
  is_dead_block = has_dead_blocks = true;
}

void FunctionLowering::leaveDeadBlock() {
  if (is_dead_block && block != BlockId::None)
    unreachable();
}

OpId FunctionLowering::phi(TypeId type, std::span<const Incoming> values) {
  if (values.empty())
    return poison(type);
  if (values.size() == 1)
    return values[0].value;
  OpId id = f.createPhi(type, 0, values.size());
  f.append(block, id);
  for (const Incoming &i : values)
    incoming.push({id, i.pred, i.value});
  return id;
}

OpId FunctionLowering::fail(std::string_view reason, TypeId type) {
  l.fail(reason);
  return poison(type);
}

// Gives the blocks their edges and the phis their operands.
void FunctionLowering::connectBlocks() {
  OwnedVec<BlockId> targets;
  for (uint32_t b = 0; b != f.numBlocks(); ++b) {
    const Edges e = edges[BlockId(b)];
    targets.clear();
    for (LabelId t : succ_labels.slice(e.first, e.count)) {
      const BlockId to = labels[t].block;
      if (to == BlockId::None)
        return l.fail("jump to a label that nothing else reaches");
      targets.push(to);
    }
    f.setSuccs(BlockId(b), {targets.begin(), targets.size()});
  }
  f.linkPreds();
  // Values come in about the order of the predecessors, of which a block behind a large switch has many. So each search
  // starts where the one before ended.
  uint32_t next = 0;
  for (const Incoming &i : incoming) {
    BlockRange block_preds = f.preds(f[i.phi].block);
    assert(block_preds.size() == f[i.phi].numOperands());
    for (uint32_t k = 0; k != block_preds.size(); ++k, ++next) {
      next = next < block_preds.size() ? next : 0;
      if (block_preds[next] == i.pred && f.operand(i.phi, next) == OpId::None) {
        f.initOperand(i.phi, next++, i.value);
        break;
      }
    }
  }
  // The slots of a coroutine need a block of their own.
  if (frame)
    return;
  // Most blocks end in a branch to a block without another predecessor.
  for (uint32_t i = 0; i != f.numBlocks(); ++i)
    for (const BlockId b = BlockId(i); f.first(b) != OpId::None && f[f.last(b)].opc == Opcode::Br;) {
      const BlockId s = f.succs(b)[0];
      if (s == b || f.numPreds(s) != 1 || f[f.first(s)].opc == Opcode::Phi)
        break;
      f.mergeSuccessor(b);
    }
}

//===----------------------------------------------------------------------===//
// Parameters and the result
//===----------------------------------------------------------------------===//

// Stores what arrives in the arguments from `first_arg` on to the variable. `type`: that of the argument.
void FunctionLowering::addParameter(const Variable &v, QualType type, const PassInfo &pass, uint32_t first_arg) {
  if (pass.kind == PassInfo::Memory || pass.kind == PassInfo::Reference) {
    v.slot = first_arg;
    // The caller does not know the alignment of the variable or of a typedef.
    const uint32_t align = std::max(pass.kind == PassInfo::Memory ? 8u : 1u, alignOf(type->canonical));
    if (alignOfSlot(v) <= align || (type->isRecord() && !type->record->is_passed_as_bytes))
      return;
    const Place from{{OpId(first_arg), 0}, v.type, align};
    v.slot = uint32_t(newSlot(slotType(v.type), alignOfSlot(v)));
    return copyObject({{OpId(v.slot), 0}, v.type, alignOfSlot(v)}, from);
  }
  Place slot{{}, v.type, alignOfSlot(v)};
  if (pass.kind == PassInfo::Parts) {
    // Whole registers are stored.
    v.slot = uint32_t(newSlot(m.getBytesType((sizeOf(v.type) + 7) & -8), slot.align));
    slot.address.base = OpId(v.slot);
    slot.is_whole_object = true;
    for (unsigned i = 0; i != pass.num_parts; ++i)
      storePart(OpId(first_arg + i), pass, i, slot);
  } else if (pass.kind == PassInfo::Direct) {
    slot.address.base = slotOf(v);
    OpId arg = OpId(first_arg);
    if (type->isComplex() || type->isVector())
      return storeValue(arg, slot.address.base, slot.align);
    if (type->isBitInt() && f[arg].type != l.valueType(type))
      arg = append(Opcode::Trunc, l.valueType(type), 0, {arg});
    // A parameter of a definition without prototype was promoted.
    store(slot, cast(arg, type, v.type));
  }
}

// The bytes that a reference to `t` or this can access, or 0 if they are not known. The object may be a base.
static uint64_t sizeOfReferenced(QualType t) {
  if (t->isFunction() || !isComplete(t))
    return 0;
  return t->isRecord() ? std::max<uint64_t>(t->record->nonvirtual_size, 1) : sizeOf(t);
}

std::vector<FunctionLowering::Passed> FunctionLowering::addArguments() {
  result_type = fn.type.element();
  f.is_null_valid = l.options.is_null_valid;
  const CallConv convention = fn.type->convention;
  if (convention == CallConv::MS && fn.type->is_variadic)
    l.fail("variadic function with the attribute 'ms_abi'");
  result_info = l.classifyResult(result_type, convention);
  SmallVector<Param, 8> params;
  ArgRegs regs{.convention = convention};
  Param result{l.void_type, Extension::None, false, 0, 0};
  auto add_arg = [&](TypeId type, unsigned flags, uint64_t size) {
    OpId id = f.create(Opcode::Arg, type, flags, {}, params.size());
    f.setDereferenceable(id, std::min<uint64_t>(size, UINT32_MAX));
  };
  if (result_info.kind == PassInfo::Memory) {
    add_arg(l.ptr, unsigned(std::countr_zero(alignOf(result_type))) | NoAlias, sizeOf(result_type));
    params.push_back({l.ptr, Extension::None, true, 0, 0});
    --regs.num_gp;
  } else if (result_info.kind != PassInfo::Ignore) {
    result.type = l.typeOfParts(result_info);
    result.ext = result_info.ext;
  } else if (isStructor(fn)) {
    result.type = l.structorResult(variant);
  }

  auto add_reference = [&](QualType t, unsigned flags) {
    const uint64_t size = sizeOfReferenced(t);
    if (size)
      flags |= std::countr_zero(t->isRecord() ? t->record->nonvirtual_align : alignOf(t));
    add_arg(l.ptr, flags, size);
  };

  std::vector<Passed> passed;
  passed.reserve(fn.params.size() + 1);
  if (isMethod(fn)) {
    PassInfo p{.kind = PassInfo::Direct, .num_parts = 1, .parts = {l.ptr}};
    if (fn.this_param)
      passed.push_back({fn.this_param, fn.this_param->type, p, uint32_t(params.size())});
    // That of a thunk is the object of a base, which may be smaller.
    if (object_adjustment)
      add_arg(l.ptr, 0, 0);
    else
      add_reference(fn.parent->type, 0);
    params.push_back({l.ptr, Extension::None, false, 0, 0});
    --regs.num_gp;
    if (isStructor(fn) && variant == Variant::Base && !fn.parent->virtual_bases.empty()) {
      vtt = OpId(params.size());
      add_arg(l.ptr, 0, 0);
      params.push_back({l.ptr, Extension::None, false, 0, 0});
      --regs.num_gp;
    }
  }
  const bool has_prototype = fn.type->has_prototype;
  // Only definitions in C have parameters that are not in the type.
  for (size_t i = 0; i != (has_prototype ? fn.type->params.size() : fn.params.size()); ++i) {
    const Variable *v = i < fn.params.size() ? fn.params[i] : nullptr;
    QualType type = v ? v->type : QualType();
    // The type table outlives the function, but it is not here: the promoted types are those of the arithmetic.
    PassInfo p;
    if (has_prototype)
      type = fn.type.raw()->canonical->params[i];
    p = l.classifyArgument(type, regs);
    if (!has_prototype &&
        (type->isInteger() ? !type->isBitInt() && widthOf(type) < 32 : type->kind == TypeKind::Float)) {
      p.parts[0] = type->isInteger() ? l.i32 : l.f64;
      p.ext = Extension::None;
      type = {};
    }
    passed.push_back({v, type, p, uint32_t(params.size())});
    if (p.kind == PassInfo::Reference) {
      add_arg(l.ptr, std::countr_zero(alignOf(type)), sizeOf(type));
      params.push_back({l.ptr, Extension::None, false, 0, 0});
      continue;
    }
    if (p.kind == PassInfo::Memory) {
      const QualType object = v ? v->type : type;
      const uint64_t size = sizeOf(object);
      const uint8_t align = std::countr_zero(std::max(8u, alignOf(object->canonical)));
      add_arg(l.ptr, align | NoAlias | ByVal, size);
      params.push_back({l.ptr, Extension::None, false, uint32_t(size), align});
      continue;
    }
    const bool is_restrict = v && (v->type.quals() & QualType::Restrict);
    for (unsigned j = 0; j != p.num_parts; ++j) {
      if (type && type->isReference())
        add_reference(type.element(), is_restrict ? NoAlias : 0);
      else
        add_arg(p.parts[j], is_restrict ? NoAlias : 0, 0);
      params.push_back({p.parts[j], p.ext, false, 0, 0, l.groupedParts(p, j)});
    }
  }
  f.num_args = params.size();
  info.abi = info.signature = l.signatureId(params, result, fn.type->is_variadic, convention);
  info.result = result.type;
  info.no_cf_check = fn.type->no_cf_check;
  info.no_tail_recursion = fn.type->is_variadic || info.no_tail_calls;
  return passed;
}

// The first block has only the slots of variables.
void FunctionLowering::enterFirstBlock() {
  const LabelId start = newLabel();
  f.addBlock();
  edges.push({});
  block = BlockId(0);
  branch(start);
  place(start);
  if (result_info.kind == PassInfo::Memory)
    result_slot = OpId(0);
}

void FunctionLowering::prologue() {
  std::vector<Passed> passed = addArguments();
  enterFirstBlock();
  if (object_adjustment && fn.this_param)
    passed[0].first_arg = uint32_t(materialize(adjusted({OpId(passed[0].first_arg), 0}, object_adjustment, false)));
  for (size_t i = 0; i != passed.size(); ++i) {
    // Without a name, the body can use the object, and that of a defaulted function its parameter.
    const Variable *const p = passed[i].variable;
    const bool is_used = p && (p->name || p == fn.this_param || p->is_object || fn.is_defaulted || fn.inherited() ||
                               body.coroutine || (p->type->isRecord() && p->type->record->isDestroyedByCallee()));
    if (!is_used) {
      if (p && function_entry)
        l.debug->addLocal(*p, scope);
      continue;
    }
    const Variable &v = *p;
    if (passed[i].type) {
      addParameter(v, passed[i].type, passed[i].info, passed[i].first_arg);
      recordVariable(v);
      continue;
    }
    OpId arg = OpId(passed[i].first_arg);
    if (v.type->isFloat())
      arg = append(Opcode::FPTrunc, l.valueType(v.type), 0, {arg});
    else
      arg = v.type->isBool() ? isNotZero(arg, v.type) : append(Opcode::Trunc, l.valueType(v.type), 0, {arg});
    store({{slotOf(v), 0}, v.type, alignOfSlot(v)}, arg);
    recordVariable(v);
  }
}

void FunctionLowering::recordVariable(const Variable &v) {
  const uint32_t entry = function_entry ? l.debug->addLocal(v, scope) : 0;
  if (block == BlockId::None)
    return;
  OpId slot = slotOf(v);
  const Op &def = f[slot];
  const bool is_object = def.opc == Opcode::Alloca ? !def.numOperands() && (def.flags & AlignMask) <= 4
                                                   : def.opc == Opcode::Arg && def.flags & ByVal;
  // Also without debug info, as the code does not depend on it.
  if (!is_object) {
    const OpId address = std::exchange(slot, newSlot(l.ptr, 8));
    storeValue(address, slot, 8);
  }
  if (!entry)
    return;
  // Parameters come before the first statement. Their copies in other functions need a location, too.
  const uint32_t at = loc ? loc : l.locationId(v.loc, scopeEntry(scope));
  DebugRecord r{};
  r.value = slot, r.instance = f.addInstance({entry, at});
  r.is_address = true, r.is_indirect = !is_object;
  f.addRecord(r, f.last(block), block);
  // The names of a structured binding are in the object, or in the one that it refers to. Those of a tuple have no
  // alias: they are variables of their own.
  for (const Variable *b : l.debug->bindingsOf(v))
    if (const std::optional<uint64_t> offset = offsetInVariable(v, b->alias())) {
      r.instance = f.addInstance({l.debug->addLocal(*b, scope), at});
      r.is_indirect = !is_object || v.type->isReference();
      r.offset = r.is_indirect ? 0 : *offset, r.pointee_offset = r.is_indirect ? *offset : 0;
      f.addRecord(r, f.last(block), block);
    }
}

// Of a part of `v`, or of what the reference `v` refers to. None for bit-fields and what is behind another pointer.
std::optional<uint64_t> FunctionLowering::offsetInVariable(const Variable &v, NodeId id) const {
  if (id == NodeId::None)
    return std::nullopt;
  const Node &n = body[id];
  switch (n.kind) {
  case NodeKind::DeclRef:
    return n.decl == &v ? std::optional<uint64_t>(0) : std::nullopt;
  case NodeKind::Load:
    return body[n.a].is(NodeKind::DeclRef) ? offsetInVariable(v, n.a) : std::nullopt;
  case NodeKind::Decay:
  case NodeKind::Deref:
  case NodeKind::AddressOf:
    return offsetInVariable(v, n.a);
  case NodeKind::Member: {
    const Field &field = *as<Field>(n.decl);
    const std::optional<uint64_t> offset = offsetInVariable(v, n.a);
    return offset && !field.is_bit_field ? std::optional(*offset + field.bit_offset / 8) : std::nullopt;
  }
  case NodeKind::ToBase: {
    const auto &base = body[n.a].type->record->bases[uint32_t(n.b)];
    const std::optional<uint64_t> offset = offsetInVariable(v, n.a);
    return offset && !base.is_virtual ? std::optional(*offset + base.offset) : std::nullopt;
  }
  case NodeKind::PointerAdd: {
    const std::optional<uint64_t> offset = offsetInVariable(v, n.a);
    const Node &index = body[n.b];
    return offset && index.is(NodeKind::IntConst)
               ? std::optional(*offset + uint64_t(index.int_value) * sizeOf(n.type.element()))
               : std::nullopt;
  }
  default:
    return std::nullopt;
  }
}

// The end of the body.
void FunctionLowering::epilogue() {
  if (block != BlockId::None) {
    // The end of main returns 0.
    const bool is_main = fn.is_main && fn.linkage == hir::Linkage::External;
    if (result_info.kind == PassInfo::Direct && result_type->isInteger())
      returned.push({OpId::None, block, is_main ? integer(result_info.parts[0], 0) : poison(result_info.parts[0])});
    else if (result_info.kind == PassInfo::Direct)
      returned.push({OpId::None, block, poison(result_info.parts[0])});
    if (return_label != LabelId::None)
      branch(return_label);
  }
  if (return_label != LabelId::None)
    place(return_label);
  if (block == BlockId::None)
    return;
  if (result_info.kind == PassInfo::Ignore || result_info.kind == PassInfo::Memory) {
    if (info.result == l.void_type)
      append(Opcode::Ret, l.void_type, 0, {});
    else // The object of a constructor or destructor.
      append(Opcode::Ret, l.void_type, 0, {OpId(0)});
    block = BlockId::None;
    return;
  }
  OpId v;
  if (result_info.kind == PassInfo::Direct) {
    v = phi(result_info.parts[0], {returned.begin(), returned.size()});
  } else {
    const Place slot = resultPlace();
    if (result_info.num_parts == 1) {
      v = loadPart(slot, result_info, 0);
    } else {
      std::array<OpId, 4> parts;
      for (unsigned i = 0; i != result_info.num_parts; ++i)
        parts[i] = loadPart(slot, result_info, i);
      v = structOf(info.result, {parts.data(), result_info.num_parts});
    }
  }
  if (result_adjustment)
    v = adjustResult(v, result_adjustment);
  append(Opcode::Ret, l.void_type, 0, {v});
  block = BlockId::None;
}

// Of noexcept and throw(...).
void FunctionLowering::limitExceptions() {
  if ((l.options.is_cxx && fn.type.isNoexcept()) || body.limits_exceptions) {
    Cleanup c{.kind = body.limits_exceptions ? Cleanup::Filter : Cleanup::Terminate, .scope = scope};
    c.is_normal = false, c.is_unwinding = true;
    pushCleanup(std::move(c));
  }
}

void FunctionLowering::run(const CoroutineFrame *coroutine) {
  if (info.subprogram != ~0u)
    function_entry = m.subprograms[info.subprogram].entry;
  prologue();
  limitExceptions();
  if (!fn.passesParametersOn())
    for (const Variable *p : fn.params)
      if (p->type->isRecord() && p->type->record->isDestroyedByCallee())
        pushDestroy(p->type, {slotOf(*p), 0}, /*is_normal=*/true);
  if (coroutine)
    startCoroutine(*coroutine);
  else if (body.root != NodeId::None)
    statement(body.root);
  moveTo(fn.end_loc);
  popCleanups(0);
  if (num_returns == 1 && block == BlockId::None)
    loc = return_loc;
  epilogue();
  finishBlocks();
}

// The ends of the ways of exceptions; then the edges.
void FunctionLowering::finishBlocks() {
  if (resume_label != LabelId::None) {
    place(resume_label);
    OpId exception = loadValue(l.ptr, exception_slot, 8), selector = loadValue(l.i32, selector_slot, 4);
    append(Opcode::Resume, l.void_type, 0, {pair(l.pairType(l.ptr, l.i32), exception, selector)});
    block = BlockId::None;
  }
  if (terminate_label != LabelId::None) {
    landingPad(terminate_label, 0, /*catches_all=*/true);
    terminate();
  }
  if (!l.unsupported.empty())
    return;
  connectBlocks();
  if (has_dead_blocks && l.unsupported.empty()) {
    Vec<BlockId> rpo;
    computeRPO(f, f.temp(), rpo);
    removeUnreachable(f, rpo);
    f.temp().reset();
  }
}

void lowerFunction(Lowering &l, const Function &fn, const Body &body, Variant variant, FunctionInfo &info, Func &out,
                   const CoroutineFrame *coroutine) {
  FunctionLowering(l, fn, body, variant, info, out).run(coroutine);
}

void lowerThunk(Lowering &l, const Function &fn, const Body *body, Variant variant, Adjustment object,
                Adjustment result, FunctionInfo &info, Func &out) {
  if (body)
    FunctionLowering(l, fn, *body, variant, info, out).runCopy(object, result);
  else
    FunctionLowering(l, fn, Body(), variant, info, out).runThunk(object, result);
}

void lowerDeletingDestructor(Lowering &l, const Function &fn, FunctionInfo &info, Func &out) {
  FunctionLowering(l, fn, Body(), Variant::Deleting, info, out).runDeletingDestructor();
}

void lowerThreadWrapper(Lowering &l, const Variable &v, uint32_t initializer, bool is_known, FunctionInfo &info,
                        Func &out) {
  FunctionLowering(l, *v.thread_wrapper(), Body(), Variant::Complete, info, out)
      .runThreadWrapper(v, initializer, is_known);
}

void lowerArrayDestructor(Lowering &l, const Function &fn, QualType array, FunctionInfo &info, Func &out) {
  FunctionLowering(l, fn, Body(), Variant::Complete, info, out).runArrayDestructor(array);
}

void lowerExitRegistration(Lowering &l, const Function &fn, FunctionInfo &info, Func &out) {
  FunctionLowering(l, fn, Body(), Variant::Complete, info, out).runExitRegistration();
}

void lowerNoopCoroutine(Lowering &l, const Function &user, FunctionInfo &info, Func &out) {
  FunctionLowering(l, user, Body(), Variant::Complete, info, out).runNoopCoroutine();
}
} // namespace lamvil::hir
