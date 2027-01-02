//===- Bridge.cpp - Between LLVM IR and lamvil --------------------------===//
#include "Bridge.h"
#include "IR/DomTree.h"
#include "llvm/Analysis/ConstantFolding.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/BinaryFormat/Dwarf.h"
#include "llvm/IR/AttributeMask.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/DebugProgramInstruction.h"
#include "llvm/IR/GetElementPtrTypeIterator.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/IntrinsicsX86.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IR/ProfDataUtils.h"
#include "llvm/Target/TargetMachine.h"

using namespace llvm;

namespace lamvil {
// Flags that change the code are left to LLVM, and so are unknown ones.
static const char *unsupportedModuleFlag(const Module &m) {
  static constexpr StringRef known[] = {"wchar_size",
                                        "PIC Level",
                                        "PIE Level",
                                        "uwtable",
                                        "frame-pointer",
                                        "Debug Info Version",
                                        "Dwarf Version",
                                        "DWARF64",
                                        "Code Model",
                                        "MaxTLSAlign",
                                        "RtLibUseGOT",
                                        "openmp",
                                        "ThinLTO",
                                        "EnableSplitLTOUnit",
                                        "min_enum_size",
                                        "SemanticInterposition",
                                        "long-double-type",
                                        "debugger-tuning",
                                        "direct-access-external-data",
                                        "debug-info-assignment-tracking",
                                        "cf-protection-branch",
                                        "cf-protection-return",
                                        "probe-stack",
                                        "UnifiedLTO"};
  SmallVector<Module::ModuleFlagEntry, 8> flags;
  m.getModuleFlagsMetadata(flags);
  for (const Module::ModuleFlagEntry &flag : flags)
    if (!is_contained(known, flag.Key->getString()))
      return "module flag";
  return m.getCodeModel().value_or(CodeModel::Small) == CodeModel::Small ? nullptr : "code model";
}

// Returns `c` with zeros for the elements that are undef.
static Constant *replaceUndef(Constant *c) {
  if (isa<UndefValue>(c) && !isa<PoisonValue>(c))
    return Constant::getNullValue(c->getType());
  if (!isa<ConstantAggregate>(c))
    return c;
  SmallVector<Constant *> elements;
  for (Use &u : c->operands())
    elements.push_back(replaceUndef(cast<Constant>(u)));
  if (std::ranges::equal(elements, c->operand_values()))
    return c;
  if (auto *t = dyn_cast<StructType>(c->getType()))
    return ConstantStruct::get(t, elements);
  if (auto *t = dyn_cast<ArrayType>(c->getType()))
    return ConstantArray::get(t, elements);
  return ConstantVector::get(elements);
}

Bridge::Bridge(Module &m, const TargetMachine *tm) : m(m), dl(m.getDataLayout()), tm(tm) {
  for (GlobalVariable &v : m.globals())
    if (v.hasInitializer())
      v.setInitializer(replaceUndef(v.getInitializer()));
  typeId(Type::getVoidTy(m.getContext())); // void_type
  if (tm)
    unsupported_module = unsupportedModuleFlag(m);
  const llvm::Triple &triple = m.getTargetTriple();
  info.has_relative_tables = !m.getCodeModel() && (triple.empty() || triple.isX86_64() || triple.isAArch64(64)) &&
                             !triple.isOSDarwin() && dl.getPointerSizeInBits() == 64;
  for (auto [flag, bit] : {std::pair("cf-protection-branch", 1), std::pair("cf-protection-return", 2)})
    if (m.getModuleFlag(flag))
      info.cf_protection |= bit;
  info.tbaa_tags.push({~0u, ~0u, 0});
  if (NamedMDNode *n = m.getNamedMetadata("llvm.errno.tbaa"); n && n->getNumOperands() == 1)
    info.errno_tag = tagId(n->getOperand(0));
}

TypeId Bridge::typeId(Type *t) {
  if (auto it = type_ids.find(t); it != type_ids.end())
    return TypeId(it->second);
  TypeInfo new_type{TypeKind::Other, 0, 0};
  if (t->isSized() && !t->isScalableTy())
    new_type.size = dl.getTypeAllocSize(t);
  if (t->isVoidTy()) {
    new_type.kind = TypeKind::Void;
  } else if (t->isIntegerTy() && t->getIntegerBitWidth() <= 64) {
    new_type.kind = TypeKind::Int, new_type.bits = t->getIntegerBitWidth();
  } else if (t->isFloatTy() || t->isDoubleTy()) {
    new_type.kind = TypeKind::Float, new_type.bits = t->getPrimitiveSizeInBits();
  } else if (t->isPointerTy() && !t->getPointerAddressSpace()) {
    new_type.kind = TypeKind::Ptr, new_type.bits = dl.getTypeSizeInBits(t);
  } else if (auto *vt = dyn_cast<FixedVectorType>(t)) {
    new_type.element = typeId(vt->getElementType());
    const TypeInfo &element = info.types[new_type.element];
    if (element.bits && element.bits == 8 * element.size && new_type.size == element.size * vt->getNumElements())
      new_type.kind = TypeKind::Vector, new_type.bits = 8 * new_type.size;
  } else if (auto *st = dyn_cast<StructType>(t); st && new_type.size) {
    SmallVector<Field> fields;
    for (auto [n, element] : enumerate(st->elements()))
      fields.push_back({typeId(element), uint32_t(dl.getStructLayout(st)->getElementOffset(n))});
    new_type.first_field = info.fields.size(), new_type.num_fields = fields.size();
    if (all_of(fields, [&](Field f) { return info.types[f.type].size != 0; }))
      new_type.kind = TypeKind::Struct;
    for (Field f : fields)
      info.fields.push(f);
  } else if (auto *it = dyn_cast<IntegerType>(t)) {
    new_type.kind = TypeKind::WideInt, new_type.num_fields = it->getBitWidth();
  } else if (t->isX86_FP80Ty()) {
    new_type.kind = TypeKind::X87;
  } else if (auto *at = dyn_cast<ArrayType>(t); at && new_type.size && isUInt<32>(at->getNumElements())) {
    new_type.kind = TypeKind::Array, new_type.num_fields = at->getNumElements();
    new_type.element = typeId(at->getElementType());
  }
  type_ids.try_emplace(t, types.size());
  types.push_back(t);
  return info.types.push(new_type);
}

Type *Bridge::type(TypeId id) {
  while (types.size() <= uint32_t(id)) {
    const TypeInfo &t = info.types[TypeId(types.size())];
    LLVMContext &ctx = m.getContext();
    Type *type;
    if (t.kind == TypeKind::Int)
      type = Type::getIntNTy(ctx, t.bits);
    else if (t.kind == TypeKind::Bytes)
      type = ArrayType::get(Type::getInt8Ty(ctx), t.size);
    else
      type = FixedVectorType::get(types[uint32_t(t.element)], t.bits / info.types[t.element].bits);
    types.push_back(type);
  }
  return types[uint32_t(id)];
}

// The offset of `gep` from a global value if that is what a ConstSymbol can hold.
static std::optional<int32_t> symbolOffset(const GEPOperator &gep, const DataLayout &dl) {
  APInt offset(dl.getIndexTypeSizeInBits(gep.getType()), 0);
  if (!isa<GlobalValue>(gep.getPointerOperand()) || gep.getInRange() || !gep.accumulateConstantOffset(dl, offset) ||
      !offset.isSignedIntN(32))
    return std::nullopt;
  return offset.getSExtValue();
}

bool isUncaptured(const GlobalVariable &gv, const DenseSet<const Function *> &functions) {
  if (!gv.hasLocalLinkage())
    return false;
  SmallVector<const Value *, 8> worklist{&gv};
  while (!worklist.empty())
    for (const Use &u : worklist.pop_back_val()->uses()) {
      const User *user = u.getUser();
      if (auto *i = dyn_cast<Instruction>(user); i && !functions.contains(i->getFunction()))
        return false;
      // The passes do not see the variable in another constant.
      if (isa<ConstantExpr>(user) &&
          !(isa<GEPOperator>(user) && symbolOffset(*cast<GEPOperator>(user), gv.getDataLayout())))
        return false;
      if (isa<GEPOperator>(user))
        worklist.push_back(user);
      else if (auto *store = dyn_cast<StoreInst>(user); store ? !u.getOperandNo() : !isa<LoadInst, MemIntrinsic>(user))
        return false; // Also a comparison: GVN replaces equal values.
    }
  return true;
}

// Writes the content of memory that holds `c` at `offset` of `bytes`, which
// are 0. Returns false if it has no such form.
bool Bridge::writeConstant(const Constant *c, uint64_t offset, MutableArrayRef<uint8_t> bytes,
                           SmallVectorImpl<lamvil::DataReloc> &relocs) {
  if (isa<UndefValue, ConstantPointerNull, ConstantAggregateZero>(c))
    return true;
  Type *t = c->getType();
  if (isa<ConstantInt, ConstantFP>(c) && !t->isVectorTy()) {
    auto *ci = dyn_cast<ConstantInt>(c);
    APInt v = ci ? ci->getValue() : cast<ConstantFP>(c)->getValueAPF().bitcastToAPInt();
    for (uint64_t i = 0, e = divideCeil(v.getBitWidth(), 8); i != e; ++i)
      bytes[offset + i] = v.extractBitsAsZExtValue(std::min<unsigned>(8, v.getBitWidth() - 8 * i), 8 * i);
    return true;
  }
  if (auto *st = dyn_cast<StructType>(t)) {
    for (unsigned i = 0; i != st->getNumElements(); ++i)
      if (const Constant *e = c->getAggregateElement(i);
          !e || !writeConstant(e, offset + dl.getStructLayout(st)->getElementOffset(i), bytes, relocs))
        return false;
    return true;
  }
  Type *element = nullptr;
  uint64_t count = 0;
  if (auto *at = dyn_cast<ArrayType>(t))
    element = at->getElementType(), count = at->getNumElements();
  else if (auto *vt = dyn_cast<FixedVectorType>(t); vt && dl.typeSizeEqualsStoreSize(vt->getElementType()))
    element = vt->getElementType(), count = vt->getNumElements();
  if (element) {
    if (auto *data = dyn_cast<ConstantDataSequential>(c)) {
      StringRef raw = data->getRawDataValues();
      memcpy(&bytes[offset], raw.data(), raw.size());
      return true;
    }
    uint64_t stride = t->isVectorTy() ? dl.getTypeStoreSize(element) : dl.getTypeAllocSize(element);
    for (uint64_t i = 0; i != count; ++i)
      if (const Constant *e = c->getAggregateElement(i); !e || !writeConstant(e, offset + i * stride, bytes, relocs))
        return false;
    return true;
  }
  if (dl.getTypeSizeInBits(t) != 64)
    return false;
  if (auto *ce = dyn_cast<ConstantExpr>(c); ce && ce->getOpcode() == Instruction::IntToPtr)
    return writeConstant(ce->getOperand(0), offset, bytes, relocs);
  GlobalValue *base;
  APInt addend(64, 0);
  if (!IsConstantOffsetFromGlobal(const_cast<Constant *>(c), base, addend, dl))
    return false;
  relocs.push_back({uint32_t(offset), symbolId(base), addend.getSExtValue()});
  return true;
}

// Sets what the object file says about the symbol.
void Bridge::setLinkage(lamvil::SymbolInfo &s, const GlobalValue &gv) {
  using lamvil::Linkage;
  if (gv.isDeclarationForLinker())
    s.linkage = gv.hasExternalWeakLinkage() ? Linkage::UndefinedWeak : Linkage::Undefined;
  else if (gv.hasPrivateLinkage())
    s.linkage = Linkage::Private;
  else if (gv.hasLocalLinkage())
    s.linkage = Linkage::Internal;
  else if (gv.hasCommonLinkage())
    s.linkage = Linkage::Common;
  else
    s.linkage = gv.isWeakForLinker() ? Linkage::Weak : Linkage::External;
  s.visibility = gv.hasHiddenVisibility()      ? lamvil::Visibility::Hidden
                 : gv.hasProtectedVisibility() ? lamvil::Visibility::Protected
                                               : lamvil::Visibility::Default;
  s.is_bound_locally = s.is_dso_local && gv.canBenefitFromLocalAlias() && m.getPIELevel() == PIELevel::Default;
  StringRef name = gv.getName();
  // The name of an asm label.
  if (!name.consume_front("\1") && gv.hasPrivateLinkage())
    name = saver.save(".L" + name);
  s.name = {name.data(), name.size()};
}

uint32_t Bridge::symbolId(Value *v) {
  if (auto it = symbol_ids.find(v); it != symbol_ids.end())
    return it->second;
  lamvil::SymbolInfo s{};
  // This may create symbols, so it comes before the new number.
  if (auto *c = dyn_cast<Constant>(v); c && !isa<GlobalValue>(c) && c->getType()->isSized()) {
    s.size = dl.getTypeAllocSize(c->getType());
    s.align = Log2(dl.getPrefTypeAlign(c->getType()));
    auto *bytes = constant_bytes.Allocate<uint8_t>(s.size);
    memset(bytes, 0, s.size);
    SmallVector<lamvil::DataReloc, 4> relocs;
    if (s.size <= UINT32_MAX && writeConstant(c, 0, {bytes, size_t(s.size)}, relocs)) {
      s.data = bytes;
      s.first_reloc = info.data_relocs.size(), s.num_relocs = relocs.size();
      for (const lamvil::DataReloc &r : relocs)
        info.data_relocs.push(r);
    }
    s.is_dso_local = true;
  }
  auto [it, is_new] = symbol_ids.try_emplace(v, symbols.size());
  if (is_new) {
    assert(symbols.size() == info.symbols.size());
    symbols.push_back(v);
    if (auto *gv = dyn_cast<GlobalValue>(v); gv && tm) {
      s.is_dso_local = tm->shouldAssumeDSOLocal(gv);
      if (gv->isThreadLocal()) {
        llvm::TLSModel::Model model = tm->getTLSModel(gv);
        s.tls = model == llvm::TLSModel::LocalExec     ? TLSModel::LocalExec
                : model == llvm::TLSModel::InitialExec ? TLSModel::InitialExec
                                                       : TLSModel::GeneralDynamic;
      }
      setLinkage(s, *gv);
      if (auto *f = dyn_cast<Function>(gv))
        s.no_plt = !s.is_dso_local && f->hasFnAttribute(Attribute::NonLazyBind);
    }
    if (auto *go = dyn_cast<GlobalObject>(v)) {
      s.is_object = !isa<GlobalIFunc>(go);
      s.is_non_null = !go->hasExternalWeakLinkage() && !go->isAbsoluteSymbolRef() && !go->getAddressSpace();
      s.is_near = s.is_object && s.is_non_null && !go->isThreadLocal() && !(go->hasLocalLinkage() && go->hasComdat()) &&
                  (tm ? s.is_dso_local : go->isDSOLocal());
    }
    if (auto *gv = dyn_cast<GlobalVariable>(v)) {
      s.is_constant = gv->isConstant();
      s.is_uncaptured = isUncaptured(*gv, imported);
      s.align = Log2(gv->getPointerAlignment(dl));
      if (gv->getValueType()->isSized() && !gv->hasExternalWeakLinkage())
        s.size = dl.getTypeStoreSize(gv->getValueType()).getFixedValue();
      if (gv->isConstant() && gv->hasDefinitiveInitializer())
        if (auto *data = dyn_cast<ConstantDataSequential>(gv->getInitializer()))
          s.data = data->getRawDataValues().bytes_begin();
    }
    info.symbols.push(s);
  }
  return it->second;
}

GlobalValue *Bridge::symbolValue(uint32_t id) {
  if (const SymbolInfo &s = info.symbols[id]; s.created) {
    GlobalVariable *&gv = created_variables[id];
    if (!gv) {
      Type *int32 = Type::getInt32Ty(m.getContext()), *int64 = Type::getInt64Ty(m.getContext());
      Constant *c = s.num_addresses
                        ? nullptr
                        : ConstantDataArray::getRaw(StringRef(reinterpret_cast<const char *>(s.data), s.size), s.size,
                                                    Type::getInt8Ty(m.getContext()));
      gv = new GlobalVariable(m, c ? c->getType() : ArrayType::get(int32, s.num_addresses), /*isConstant=*/true,
                              GlobalValue::PrivateLinkage, c);
      if (!c) {
        SmallVector<Constant *> entries;
        for (uint32_t i = 0; i != s.num_addresses; ++i) {
          const auto &a = info.relative_addresses[s.first_address + i];
          if (a.symbol == ~0u) {
            entries.push_back(ConstantInt::get(int32, 0));
            continue;
          }
          Constant *to = symbolValue(a.symbol);
          if (a.offset)
            to = ConstantExpr::getPtrAdd(to, ConstantInt::getSigned(int64, a.offset));
          entries.push_back(ConstantExpr::getTrunc(
              ConstantExpr::getSub(ConstantExpr::getPtrToInt(to, int64), ConstantExpr::getPtrToInt(gv, int64)), int32));
        }
        gv->setInitializer(ConstantArray::get(cast<ArrayType>(gv->getValueType()), entries));
      }
      gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
      gv->setAlignment(Align(uint64_t(1) << s.align));
    }
    return gv;
  }
  if (id >= symbols.size()) {
    StringRef name = info.symbols[id].name;
    if (GlobalValue *gv = m.getNamedValue(name))
      return gv;
    return Function::Create(FunctionType::get(Type::getVoidTy(m.getContext()), false), GlobalValue::ExternalLinkage,
                            name, m);
  }
  if (auto *gv = dyn_cast<GlobalValue>(symbols[id]))
    return gv;
  auto *c = cast<Constant>(symbols[id]);
  auto *gv = new GlobalVariable(m, c->getType(), /*isConstant=*/true, GlobalValue::PrivateLinkage, c, ".Lconst");
  gv->setUnnamedAddr(GlobalValue::UnnamedAddr::Global);
  symbols[id] = gv;
  return gv;
}

uint32_t Bridge::nodeId(MDNode *n) {
  if (!n)
    return 0;
  auto [it, is_new] = node_ids.try_emplace(n, nodes.size());
  if (is_new)
    nodes.push_back(n);
  return it->second;
}

// Index of a type node in the old format; ~0 for anything else.
uint32_t Bridge::tbaaType(const MDNode *n) {
  if (!n || !n->getNumOperands() || !isa_and_nonnull<MDString>(n->getOperand(0)))
    return ~0u;
  if (auto it = tbaa_type_ids.find(n); it != tbaa_type_ids.end())
    return it->second;
  // Fields come first: a node is a child of the types that it names.
  SmallVector<TBAAField> fields;
  for (unsigned i = 1; i < n->getNumOperands(); i += 2) {
    uint32_t t = tbaaType(dyn_cast_or_null<MDNode>(n->getOperand(i)));
    if (t == ~0u)
      return tbaa_type_ids[n] = ~0u;
    ConstantInt *offset = nullptr;
    if (i + 1 != n->getNumOperands())
      offset = mdconst::dyn_extract<ConstantInt>(n->getOperand(i + 1));
    fields.push_back({t, offset ? offset->getZExtValue() : 0});
  }
  uint32_t begin = info.tbaa_fields.extend(fields.size());
  llvm::copy(fields, &info.tbaa_fields.begin()[begin]);
  uint32_t id = info.tbaa_types.size();
  info.tbaa_types.push({begin, uint32_t(fields.size()), fields.empty() ? id : info.tbaa_types[fields[0].type].root});
  return tbaa_type_ids[n] = id;
}

uint32_t Bridge::tagId(MDNode *n) {
  if (!n)
    return 0;
  auto [it, is_new] = tag_ids.try_emplace(n, tags.size());
  if (is_new) {
    tags.push_back(n);
    TBAATag tag{~0u, ~0u, 0};
    if (n->getNumOperands() == 3 || n->getNumOperands() == 4) {
      tag.base = tbaaType(dyn_cast_or_null<MDNode>(n->getOperand(0)));
      tag.access = tbaaType(dyn_cast_or_null<MDNode>(n->getOperand(1)));
      if (auto *c = mdconst::dyn_extract<ConstantInt>(n->getOperand(2)))
        tag.offset = c->getZExtValue();
      if (tag.access == ~0u)
        tag.base = ~0u;
    }
    info.tbaa_tags.push(tag);
  }
  return it->second;
}

static unsigned getFMF(const Instruction &i) {
  if (!isa<FPMathOperator>(i))
    return 0;
  FastMathFlags f = i.getFastMathFlags();
  return f.allowReassoc() | f.noNaNs() << 1 | f.noInfs() << 2 | f.noSignedZeros() << 3 | f.allowReciprocal() << 4 |
         f.allowContract() << 5 | f.approxFunc() << 6;
}

static void setFMF(Instruction &i, unsigned flags) {
  if (!(flags & FMFMask))
    return;
  FastMathFlags f;
  f.setAllowReassoc(flags & 1);
  f.setNoNaNs(flags & 2);
  f.setNoInfs(flags & 4);
  f.setNoSignedZeros(flags & 8);
  f.setAllowReciprocal(flags & 16);
  f.setAllowContract(flags & 32);
  f.setApproxFunc(flags & 64);
  i.setFastMathFlags(f);
}

CallInfo getCallInfo(const CallBase &cb) {
  CallInfo info;
  // Inaccessible memory is not what a load or store can reach.
  MemoryEffects effects = cb.getMemoryEffects().getWithoutLoc(IRMemLocation::InaccessibleMem);
  info.reads = isRefSet(effects.getModRef());
  info.writes_hidden = isModSet(cb.getMemoryEffects().getModRef(IRMemLocation::InaccessibleMem));
  // This includes the lifetime markers: the contents are lost.
  info.writes = isModSet(effects.getModRef());
  info.arg_mem_only = effects.onlyAccessesArgPointees();
  info.writes_only_errno = info.writes && !isModSet(effects.getWithoutLoc(IRMemLocation::ErrnoMem).getModRef());
  info.may_not_return = !cb.willReturn();
  info.may_unwind = !cb.doesNotThrow();
  info.may_free = !cb.onlyReadsMemory() && !cb.hasFnAttr(Attribute::NoFree);
  info.is_intrinsic = isa<IntrinsicInst>(cb);
  info.no_inline = cb.isNoInline();
  info.always_inline = cb.hasFnAttr(Attribute::AlwaysInline);
  info.returns_twice = cb.hasFnAttr(Attribute::ReturnsTwice);
  if (auto *ci = dyn_cast<CallInst>(&cb))
    info.no_tail = ci->isNoTailCall();
  info.must_tail = cb.isMustTailCall();
  info.is_pinned = info.must_tail || info.returns_twice || cb.cannotDuplicate() || isa<NoAliasScopeDeclInst>(cb) ||
                   cb.getIntrinsicID() == llvm::Intrinsic::vastart ||
                   cb.getIntrinsicID() == llvm::Intrinsic::localescape;
  info.speculatable =
      cb.hasFnAttr(Attribute::Speculatable) && cb.getMemoryEffects().doesNotAccessMemory() && !cb.hasUBImplyingAttrs();
  info.returns_no_alias = cb.hasRetAttr(Attribute::NoAlias);
  // Copies of a scope would have to get new names.
  info.no_duplicate = cb.cannotDuplicate() || cb.isConvergent() || isa<NoAliasScopeDeclInst>(cb);
  for (unsigned i = 0; i != cb.arg_size() && i != 32; ++i)
    if (cb.getArgOperand(i)->getType()->isPointerTy()) {
      info.no_capture |= uint32_t(cb.doesNotCapture(i)) << i;
      info.no_write |= uint32_t(cb.onlyReadsMemory(i)) << i;
    }
  if (auto *mi = dyn_cast<MemIntrinsic>(&cb)) {
    info.dst_align = Log2(mi->getDestAlign().valueOrOne());
    if (auto *mt = dyn_cast<MemTransferInst>(mi))
      info.src_align = Log2(mt->getSourceAlign().valueOrOne());
  }
  if (const Function *callee = cb.getCalledFunction();
      callee && callee->isDeclaration() && isa<CallInst>(cb) && !cb.isNoBuiltin() && !cb.isStrictFP()) {
    LLVMContext &c = cb.getContext();
    Type *number = Type::getDoubleTy(c), *ptr = PointerType::get(c, 0), *i32 = Type::getInt32Ty(c),
         *size = Type::getInt64Ty(c);
    auto is = [&](StringRef name, Type *result, ArrayRef<Type *> params) {
      return callee->getName() == name && cb.getFunctionType() == FunctionType::get(result, params, /*isVarArg=*/false);
    };
    if (is("pow", number, {number, number}))
      info.kind = Intrinsic::Pow;
    else if (is("memcmp", i32, {ptr, ptr, size}) || is("bcmp", i32, {ptr, ptr, size}))
      info.kind = Intrinsic::Memcmp;
    else if (is("strcmp", i32, {ptr, ptr}))
      info.kind = Intrinsic::Strcmp;
    else if (is("strcpy", ptr, {ptr, ptr}))
      info.kind = Intrinsic::Strcpy;
    else if (is("strlen", size, {ptr}))
      info.kind = Intrinsic::Strlen;
    else if (is("strncmp", i32, {ptr, ptr, size}))
      info.kind = Intrinsic::Strncmp;
    else if (is("strnlen", size, {ptr, size}))
      info.kind = Intrinsic::Strnlen;
  }
  switch (cb.getIntrinsicID()) {
  case llvm::Intrinsic::not_intrinsic:
    if (cb.isInlineAsm())
      info.kind = Intrinsic::InlineAsm;
    break;
#define INTRINSIC(Name, LLVMName)                                                                                      \
  case llvm::Intrinsic::LLVMName:                                                                                      \
    info.kind = Intrinsic::Name;                                                                                       \
    break;
#include "IR/Intrinsics.def"
  default:
    info.kind = Intrinsic::Unknown;
    break;
  }
  return info;
}

uint32_t Bridge::signatureId(FunctionType *t, unsigned calling_conv) {
  return signature_ids.try_emplace({t, calling_conv}, signature_ids.size()).first->second;
}

// The attributes that must be equal for inlining.
static std::string getFeatures(const Function &f) {
  std::string s;
  raw_string_ostream os(s);
  for (Attribute a : f.getAttributes().getFnAttrs())
    if (a.isStringAttribute()) {
      StringRef kind = a.getKindAsString();
      if (kind == "target-cpu" || kind == "target-features" || kind.starts_with("denormal") ||
          kind.starts_with("no-builtin") || kind == "use-sample-profile" || kind.starts_with("sign-return-address") ||
          kind == "branch-protection-pauth-lr")
        os << kind << '=' << a.getValueAsString() << ';';
    } else if (a.isEnumAttribute()) {
      StringRef name = Attribute::getNameFromAttrKind(a.getKindAsEnum());
      if (name.starts_with("sanitize") || name == "strictfp" || name == "safestack" || name == "shadowcallstack" ||
          name == "noprofile")
        os << name << ';';
    } else if (a.getAsString().starts_with("denormal")) {
      os << a.getAsString() << ';';
    }
  return s;
}

uint32_t Bridge::addABI(lamvil::ABIInfo abi, ArrayRef<lamvil::ParamInfo> params) {
  auto is_plain = [](const lamvil::ParamInfo &p) {
    return p.extension == lamvil::Extension::None && !p.is_sret && !p.is_byval;
  };
  while (!params.empty() && is_plain(params.back()))
    params = params.drop_back();
  if (params.empty() && abi.result == lamvil::Extension::None && !abi.is_vararg && !abi.unsupported &&
      abi.convention != lamvil::CallConv::PreserveNone)
    return 0;
  abi.first_param = info.params.size(), abi.num_params = params.size();
  for (const lamvil::ParamInfo &p : params)
    info.params.push(p);
  return info.abis.push(abi);
}

template <class T> static lamvil::Extension getExtension(const T &has_attr) {
  return has_attr(Attribute::SExt)   ? lamvil::Extension::Sign
         : has_attr(Attribute::ZExt) ? lamvil::Extension::Zero
                                     : lamvil::Extension::None;
}

static bool isUnsupportedParamAttr(Attribute::AttrKind kind) {
  switch (kind) {
  case Attribute::ByRef:
  case Attribute::InAlloca:
  case Attribute::InReg:
  case Attribute::Nest:
  case Attribute::Preallocated:
  case Attribute::SwiftAsync:
  case Attribute::SwiftError:
  case Attribute::SwiftSelf:
    return true;
  default:
    return false;
  }
}

static bool hasUnsupportedParamAttr(const AttributeList &attrs, unsigned num_params) {
  for (unsigned i = 0; i != num_params; ++i)
    for (Attribute a : attrs.getParamAttrs(i))
      if (!a.isStringAttribute() && isUnsupportedParamAttr(a.getKindAsEnum()))
        return true;
  return false;
}

uint32_t Bridge::abiId(const CallBase &cb) {
  lamvil::ABIInfo abi;
  abi.is_vararg = cb.getFunctionType()->isVarArg();
  abi.result = getExtension([&](Attribute::AttrKind k) { return cb.hasRetAttr(k); });
  if (cb.getCallingConv() == CallingConv::PreserveNone) {
    abi.convention = lamvil::CallConv::PreserveNone;
    info.uses_preserve_none = true;
  }
  if (cb.getCallingConv() != CallingConv::C && cb.getCallingConv() != CallingConv::PreserveNone)
    abi.unsupported = "call kind";
  else if (hasUnsupportedParamAttr(cb.getAttributes(), cb.arg_size()))
    abi.unsupported = "call attribute";
  SmallVector<lamvil::ParamInfo, 8> params;
  for (unsigned i = 0; i != cb.arg_size(); ++i) {
    lamvil::ParamInfo p{};
    p.extension = getExtension([&](Attribute::AttrKind k) { return cb.paramHasAttr(i, k); });
    p.is_sret = cb.paramHasAttr(i, Attribute::StructRet);
    if (cb.paramHasAttr(i, Attribute::ByVal)) {
      p.is_byval = true;
      p.size = dl.getTypeAllocSize(cb.getParamByValType(i));
      MaybeAlign align = cb.getParamStackAlign(i);
      p.align = Log2(align ? *align : cb.getParamAlign(i).valueOrOne());
    }
    params.push_back(p);
  }
  return addABI(abi, params);
}

// What the code generators cannot do for `f`, or null.
static const char *unsupportedByCodeGen(const Function &f) {
  if ((f.getCallingConv() != CallingConv::C && f.getCallingConv() != CallingConv::PreserveNone) || f.hasGC() ||
      f.hasPrefixData() || f.hasPrologueData())
    return "function kind";
  if (hasUnsupportedParamAttr(f.getAttributes(), f.arg_size()))
    return "parameter attribute";
  if (f.hasMetadata(LLVMContext::MD_kcfi_type) || f.hasMetadata(LLVMContext::MD_pcsections))
    return "function metadata";
  static constexpr StringRef known[] = {"alloc-family",
                                        "frame-pointer",
                                        "min-legal-vector-width",
                                        "no-trapping-math",
                                        "stack-protector-buffer-size",
                                        "probe-stack",
                                        "target-cpu",
                                        "tune-cpu",
                                        "no-builtins",
                                        "no-infs-fp-math",
                                        "no-nans-fp-math",
                                        "no-signed-zeros-fp-math",
                                        "approx-func-fp-math",
                                        "unsafe-fp-math",
                                        "less-precise-fpmad",
                                        "disable-tail-calls",
                                        "no-jump-tables",
                                        "no-inline-line-tables",
                                        "sample-profile-suffix-elision-policy"};
  for (Attribute a : f.getAttributes().getFnAttrs()) {
    if (a.isStringAttribute()) {
      // Features only add instructions.
      if (StringRef k = a.getKindAsString();
          !is_contained(known, k) && !k.starts_with("no-builtin-") && k != "target-features")
        return "function attribute";
      continue;
    }
    switch (a.getKindAsEnum()) {
    case Attribute::AlwaysUniform:
    case Attribute::Convergent:
    case Attribute::DenormalFPEnv:
    case Attribute::FnRetThunkExtern:
    case Attribute::HybridPatchable:
    case Attribute::JumpTable:
    case Attribute::Naked:
    case Attribute::NoCfCheck:
    case Attribute::NoImplicitFloat:
    case Attribute::PresplitCoroutine:
    case Attribute::SafeStack:
    case Attribute::SanitizeMemTag:
    case Attribute::ShadowCallStack:
    case Attribute::SpeculativeLoadHardening:
    case Attribute::StackAlignment:
    case Attribute::StackProtect:
    case Attribute::StackProtectReq:
    case Attribute::StackProtectStrong:
    case Attribute::StrictFP:
      return "function attribute";
    default:
      break;
    }
  }
  return nullptr;
}

uint32_t Bridge::abiId(const Function &f) {
  lamvil::ABIInfo abi;
  abi.is_vararg = f.isVarArg();
  if (f.getCallingConv() == CallingConv::PreserveNone)
    abi.convention = lamvil::CallConv::PreserveNone;
  abi.result = getExtension([&](Attribute::AttrKind k) { return f.hasRetAttribute(k); });
  SmallVector<lamvil::ParamInfo, 8> params;
  for (const Argument &a : f.args()) {
    lamvil::ParamInfo p{};
    p.extension = getExtension([&](Attribute::AttrKind k) { return a.hasAttribute(k); });
    p.is_sret = a.hasStructRetAttr();
    if (a.hasByValAttr()) {
      p.is_byval = true;
      p.size = dl.getTypeAllocSize(a.getParamByValType());
      MaybeAlign align = a.getParamStackAlign();
      p.align = Log2(align ? *align : a.getParamAlign().valueOrOne());
    }
    params.push_back(p);
  }
  return addABI(abi, params);
}

void Bridge::declare(ArrayRef<Function *> functions) {
  imported.insert(functions.begin(), functions.end());
  DenseMap<AttributeSet, uint32_t> ids;
  std::map<std::string, uint32_t> feature_ids;
  for (Function *f : functions) {
    FunctionInfo i;
    i.signature = signatureId(f->getFunctionType(), f->getCallingConv());
    auto [it, is_new] = ids.try_emplace(f->getAttributes().getFnAttrs(), 0);
    if (is_new)
      it->second = feature_ids.try_emplace(getFeatures(*f), feature_ids.size()).first->second;
    i.features = it->second;
    i.personality = f->hasPersonalityFn() ? symbolId(f->getPersonalityFn()) + 1 : 0;
    i.no_inline = f->isInterposable() || f->hasFnAttribute(Attribute::NoInline) ||
                  f->hasFnAttribute(Attribute::OptimizeNone) || f->hasFnAttribute(Attribute::Naked) ||
                  f->isPresplitCoroutine() || f->hasGC();
    i.is_exact = f->isDefinitionExact() && !f->hasFnAttribute(Attribute::OptimizeNone) &&
                 !f->hasFnAttribute(Attribute::Naked) && !f->isPresplitCoroutine();
    i.always_inline = f->hasFnAttribute(Attribute::AlwaysInline);
    i.inline_hint = f->hasFnAttribute(Attribute::InlineHint);
    i.is_cold = f->hasFnAttribute(Attribute::Cold);
    i.is_local =
        f->hasLocalLinkage() || (f->hasLinkOnceODRLinkage() && f->hasFnAttribute(Attribute::LikelyModuleLocal));
    i.is_discardable = f->isDiscardableIfUnused() && (!f->hasComdat() || f->getComdat()->getUsers().size() == 1) &&
                       all_of(f->uses(), [&](const Use &u) {
                         auto *cb = dyn_cast<CallBase>(u.getUser());
                         return cb && (cb->isCallee(&u) || cb->isArgOperand(&u)) &&
                                imported.contains(cb->getFunction());
                       });
    if (tm) {
      info.probes_stack |= f->hasFnAttribute("probe-stack");
      i.abi = abiId(*f);
      i.unsupported = unsupported_module ? unsupported_module : unsupportedByCodeGen(*f);
      i.has_unwind_table = f->needsUnwindTableEntry();
    }
    i.result = typeId(f->getReturnType());
    i.no_red_zone = f->hasFnAttribute(Attribute::NoRedZone);
    i.no_tail_calls = i.no_tail_recursion = f->isVarArg() || f->getFnAttribute("disable-tail-calls").getValueAsBool();
    i.no_jump_tables = f->getFnAttribute("no-jump-tables").getValueAsBool();
    i.optimizes_size = f->hasOptSize();
    i.no_vectorize = f->hasFnAttribute(Attribute::NoImplicitFloat) || f->hasOptSize() ||
                     f->hasFnAttribute(Attribute::OptimizeNone) ||
                     !hasVectorRegisters(f->getParent()->getTargetTriple().str(),
                                         f->getFnAttribute("target-features").getValueAsString());
    uint32_t symbol = symbolId(f);
    info.editSymbol(symbol).function = info.functions.push(i);
  }
}

uint32_t Bridge::callInfoId(const CallBase &cb) {
  auto *ci = dyn_cast<CallInst>(&cb);
  // It may define errno itself.
  bool is_freestanding = cb.getFunction()->hasFnAttribute("no-builtins");
  // The op has "tail".
  auto tail_kind = ci && ci->getTailCallKind() != CallInst::TCK_Tail ? ci->getTailCallKind() : CallInst::TCK_None;
  // Its attributes hold even if its type is not that of the call.
  auto *callee = dyn_cast<Function>(cb.getCalledOperand());
  auto [it, is_new] =
      call_info_ids.try_emplace(CallInfo{cb.getFunctionType(), cb.getAttributes(), callee, cb.getCallingConv(),
                                         unsigned(tail_kind), getFMF(cb), is_freestanding, !ci},
                                call_infos.size());
  if (is_new) {
    call_infos.push_back(&it->first);
    lamvil::CallInfo call = getCallInfo(cb);
    if (is_freestanding) {
      call.writes_only_errno = false;
      if (isLibraryFunction(call.kind))
        call.kind = Intrinsic::None;
    }
    call.signature = signatureId(cb.getFunctionType(), cb.getCallingConv());
    if (callee)
      call.callee = symbolId(callee);
    if (tm)
      call.abi = abiId(cb);
    info.has_expect |= call.kind == Intrinsic::Expect || call.kind == Intrinsic::ExpectWithProbability;
    info.calls.push(call);
  }
  return it->second;
}

// Passes see a call of an unknown function.
uint32_t Bridge::atomicId(const Instruction &i) {
  Instruction *copy = i.clone();
  for (Use &u : copy->operands())
    u.set(PoisonValue::get(u->getType()));
  atomics.emplace_back(copy);
  auto it =
      call_info_ids.try_emplace(CallInfo{nullptr, {}, nullptr, 0, 0, 0, false, false, copy}, call_infos.size()).first;
  call_infos.push_back(&it->first);
  lamvil::CallInfo new_info;
  new_info.may_not_return = i.isVolatile();
  new_info.may_unwind = false;
  new_info.is_intrinsic = true;
  using lamvil::Intrinsic;
  lamvil::AtomicInfo &atomic = new_info.atomic;
  auto set_access = [&](Type *t, Align align, AtomicOrdering ordering) {
    atomic.is_unaligned = align.value() < dl.getTypeStoreSize(t);
    atomic.is_seq_cst = ordering == AtomicOrdering::SequentiallyConsistent;
  };
  if (auto *l = dyn_cast<LoadInst>(&i)) {
    new_info.kind = Intrinsic::AtomicLoad;
    set_access(l->getType(), l->getAlign(), l->getOrdering());
  } else if (auto *s = dyn_cast<StoreInst>(&i)) {
    new_info.kind = Intrinsic::AtomicStore;
    set_access(s->getValueOperand()->getType(), s->getAlign(), s->getOrdering());
  } else if (auto *rmw = dyn_cast<AtomicRMWInst>(&i)) {
    new_info.kind = Intrinsic::AtomicRMW;
    set_access(rmw->getType(), rmw->getAlign(), rmw->getOrdering());
    if (rmw->getOperation() <= AtomicRMWInst::UMin)
      atomic.op = lamvil::AtomicOp(rmw->getOperation());
  } else if (auto *cx = dyn_cast<AtomicCmpXchgInst>(&i)) {
    new_info.kind = Intrinsic::CmpXchg;
    set_access(cx->getCompareOperand()->getType(), cx->getAlign(), cx->getSuccessOrdering());
  } else {
    auto &fence = cast<FenceInst>(i);
    new_info.kind = Intrinsic::Fence;
    atomic.is_seq_cst = fence.getOrdering() == AtomicOrdering::SequentiallyConsistent &&
                        fence.getSyncScopeID() != SyncScope::SingleThread;
  }
  info.calls.push(new_info);
  return it->second;
}

static bool isSupportedType(Type *t) { return !t->isTokenTy() && !t->isTargetExtTy() && !t->isScalableTy(); }

// An llvm.assume that only has operand bundles. The import leaves it out.
static bool isBundleAssume(const Instruction &i) {
  auto *assume = dyn_cast<AssumeInst>(&i);
  return assume && assume->hasOperandBundles() && isa<ConstantInt>(assume->getArgOperand(0)) &&
         cast<ConstantInt>(assume->getArgOperand(0))->isOne();
}

const char *Bridge::unsupportedReason(const Function &f) const {
  for (const BasicBlock &bb : f) {
    if (bb.hasAddressTaken())
      return "address of a block";
    for (const Instruction &i : bb) {
      if (!isSupportedType(i.getType()))
        return "type";
      if (i.getNumOperands() >= 1u << 20)
        return "number of operands";
      switch (i.getOpcode()) {
      case Instruction::IndirectBr:
      case Instruction::CallBr:
      case Instruction::CleanupRet:
      case Instruction::CatchRet:
      case Instruction::CatchSwitch:
      case Instruction::CleanupPad:
      case Instruction::CatchPad:
      case Instruction::VAArg:
      case Instruction::BitInsert:
      case Instruction::BitExtract:
      case Instruction::UserOp1:
      case Instruction::UserOp2:
        return "opcode";
      case Instruction::Call:
      case Instruction::Invoke:
        if (cast<CallBase>(i).hasOperandBundles() && !isBundleAssume(i))
          return "operand bundle";
        break;
      case Instruction::Alloca: {
        auto &ai = cast<AllocaInst>(i);
        if (ai.isUsedWithInAlloca() || ai.isSwiftError() || ai.getAddressSpace())
          return "kind of alloca";
        break;
      }
      case Instruction::GetElementPtr: {
        if (!i.getType()->isPointerTy())
          return "vector of pointers";
        for (auto gti = gep_type_begin(i), e = gep_type_end(i); gti != e; ++gti)
          if (gti.isSequential())
            if (TypeSize stride = gti.getSequentialElementStride(dl);
                stride.isScalable() || !isUInt<32>(stride.getFixedValue()))
              return "gep scale";
        break;
      }
      case Instruction::ShuffleVector:
        if (cast<ShuffleVectorInst>(i).getShuffleMask().size() > Op::max_words)
          return "length of a shuffle mask";
        break;
      default:
        break;
      }
      for (const Value *v : i.operands())
        if (auto *mv = dyn_cast<MetadataAsValue>(v))
          if (isa<LocalAsMetadata, DIArgList>(mv->getMetadata()))
            return "metadata of a local value";
    }
  }
  return nullptr;
}

// Whether `node` asks for loops with a vectorize_width of 1.
static bool isWidthOne(const Metadata *node) {
  auto *option = dyn_cast_or_null<MDNode>(node);
  if (!option || option->getNumOperands() != 2)
    return false;
  auto *name = dyn_cast_or_null<MDString>(option->getOperand(0));
  auto *width = mdconst::dyn_extract_or_null<ConstantInt>(option->getOperand(1));
  return name && name->getString() == "llvm.loop.vectorize.width" && width && width->isOne();
}

static unsigned toFlags(GEPNoWrapFlags nw) {
  return (nw.isInBounds() ? InBounds : 0) | (nw.hasNoUnsignedSignedWrap() ? NSW : 0) |
         (nw.hasNoUnsignedWrap() ? NUW : 0);
}

static GEPNoWrapFlags toGEPFlags(unsigned flags) {
  GEPNoWrapFlags nw;
  if (flags & InBounds)
    nw |= GEPNoWrapFlags::inBounds();
  if (flags & NSW)
    nw |= GEPNoWrapFlags::noUnsignedSignedWrap();
  if (flags & NUW)
    nw |= GEPNoWrapFlags::noUnsignedWrap();
  return nw;
}

static unsigned getFlags(const Instruction &i) {
  unsigned flags = getFMF(i);
  if (auto *op = dyn_cast<OverflowingBinaryOperator>(&i))
    flags |= op->hasNoUnsignedWrap() * NUW | op->hasNoSignedWrap() * NSW;
  else if (auto *t = dyn_cast<TruncInst>(&i))
    flags |= t->hasNoUnsignedWrap() * NUW | t->hasNoSignedWrap() * NSW;
  else if (auto *e = dyn_cast<PossiblyExactOperator>(&i))
    flags |= e->isExact() * Exact;
  else if (auto *n = dyn_cast<PossiblyNonNegInst>(&i))
    flags |= n->hasNonNeg() * NNeg;
  return flags;
}

static void setFlags(Instruction &i, unsigned flags) {
  if (isa<FPMathOperator>(i))
    setFMF(i, flags);
  if (isa<OverflowingBinaryOperator>(i)) {
    i.setHasNoUnsignedWrap(flags & NUW);
    i.setHasNoSignedWrap(flags & NSW);
  } else if (auto *t = dyn_cast<TruncInst>(&i)) {
    t->setHasNoUnsignedWrap(flags & NUW);
    t->setHasNoSignedWrap(flags & NSW);
  } else if (isa<PossiblyExactOperator>(i)) {
    i.setIsExact(flags & Exact);
  } else if (isa<PossiblyNonNegInst>(i)) {
    i.setNonNeg(flags & NNeg);
  }
}

static Opcode toOpcode(unsigned opc) {
  switch (opc) {
#define CASE(Name)                                                                                                     \
  case Instruction::Name:                                                                                              \
    return Opcode::Name;
#define BINARY_AND_CAST(X)                                                                                             \
  X(Add)                                                                                                               \
  X(Sub)                                                                                                               \
  X(Mul)                                                                                                               \
  X(UDiv)                                                                                                              \
  X(SDiv)                                                                                                              \
  X(URem)                                                                                                              \
  X(SRem)                                                                                                              \
  X(Shl)                                                                                                               \
  X(LShr)                                                                                                              \
  X(AShr)                                                                                                              \
  X(And)                                                                                                               \
  X(Or)                                                                                                                \
  X(Xor)                                                                                                               \
  X(FAdd)                                                                                                              \
  X(FSub)                                                                                                              \
  X(FMul)                                                                                                              \
  X(FDiv)                                                                                                              \
  X(FRem)                                                                                                              \
  X(Trunc)                                                                                                             \
  X(ZExt)                                                                                                              \
  X(SExt)                                                                                                              \
  X(FPToUI)                                                                                                            \
  X(FPToSI) X(UIToFP) X(SIToFP) X(FPTrunc) X(FPExt) X(PtrToInt) X(PtrToAddr) X(IntToPtr) X(BitCast) X(AddrSpaceCast)
    BINARY_AND_CAST(CASE)
    CASE(FNeg)
    CASE(Select)
    CASE(Freeze)
    CASE(ExtractElement)
    CASE(InsertElement)
    CASE(Ret)
    CASE(Resume)
    CASE(Unreachable)
#undef CASE
  default:
    llvm_unreachable("opcode is handled elsewhere");
  }
}

static unsigned toLLVMOpcode(Opcode opc) {
  switch (opc) {
#define CASE(Name)                                                                                                     \
  case Opcode::Name:                                                                                                   \
    return Instruction::Name;
    BINARY_AND_CAST(CASE)
#undef CASE
  default:
    llvm_unreachable("not a binary operator or cast");
  }
}

//===----------------------------------------------------------------------===//
// Import
//===----------------------------------------------------------------------===//

class Importer {
  Bridge &b;
  Function &f;
  Func &out;
  DenseMap<const Value *, OpId> ids;
  // Indexed by the block numbers of LLVM.
  SmallVector<BlockId> block_ids;
  SmallVector<BasicBlock *> rpo;
  SmallVector<std::pair<PHINode *, OpId>> phis;
  SmallVector<OpId> operands;
  // Indices in Func::instances, by variable or label and inlined call.
  DenseMap<std::pair<const MDNode *, const DILocation *>, uint32_t> instances;

  BlockId &blockId(const BasicBlock *bb) { return block_ids[bb->getNumber()]; }
  void createBlocks();
  OpId constant(Constant *c);
  OpId use(Value *v);
  OpId create(Opcode opc, Instruction &i, unsigned flags, uint32_t extra);
  OpId createWithWords(Opcode opc, Instruction &i, ArrayRef<unsigned> words);
  OpId importGEP(GetElementPtrInst &gep);
  OpId importInst(Instruction &i);
  uint32_t instanceOf(const MDNode *variable, const DILocation *loc);
  void importRecord(const DbgRecord &dr, BlockId bb);

public:
  Importer(Bridge &b, Function &f, Func &out) : b(b), f(f), out(out) {}
  void run();
};

// Creates the blocks that the entry reaches, in the order of f, and their
// edges. A block with phis has its predecessors in the order of the first phi.
void Importer::createBlocks() {
  constexpr BlockId reached = BlockId(~1u);
  block_ids.assign(f.getMaxBlockNumber(), BlockId::None);
  SmallVector<std::pair<BasicBlock *, unsigned>> stack;
  stack.push_back({&f.getEntryBlock(), 0});
  blockId(&f.getEntryBlock()) = reached;
  while (!stack.empty()) {
    auto &[bb, next] = stack.back();
    Instruction *t = bb->getTerminator();
    if (next == t->getNumSuccessors()) {
      rpo.push_back(bb);
      stack.pop_back();
      continue;
    }
    BasicBlock *s = t->getSuccessor(next++);
    if (blockId(s) == BlockId::None) {
      blockId(s) = reached;
      stack.push_back({s, 0});
    }
  }
  std::reverse(rpo.begin(), rpo.end());

  for (BasicBlock &bb : f)
    if (blockId(&bb) != BlockId::None)
      blockId(&bb) = out.addBlock();
  SmallVector<BlockId> ids;
  for (BasicBlock *bb : rpo) {
    ids.clear();
    for (BasicBlock *s : successors(bb))
      ids.push_back(blockId(s));
    out.setSuccs(blockId(bb), {ids.data(), ids.size()});
  }
  out.linkPreds();
  for (BasicBlock *bb : rpo)
    if (auto *phi = dyn_cast<PHINode>(&bb->front())) {
      ids.clear();
      for (BasicBlock *p : phi->blocks())
        if (blockId(p) != BlockId::None)
          ids.push_back(blockId(p));
      out.orderPreds(blockId(bb), {ids.data(), ids.size()});
    }
}

OpId Importer::constant(Constant *c) {
  Type *t = c->getType();
  TypeId ty = b.typeId(t);
  if (auto *ci = dyn_cast<ConstantInt>(c); ci && t->isIntegerTy() && ci->getBitWidth() <= 64)
    return out.getConst(Opcode::ConstInt, ty, ci->getZExtValue());
  if (auto *cf = dyn_cast<ConstantFP>(c); cf && (t->isFloatTy() || t->isDoubleTy()))
    return out.getConst(Opcode::ConstFP, ty, cf->getValueAPF().bitcastToAPInt().getZExtValue());
  if (isa<ConstantPointerNull>(c) && t->isPointerTy())
    return out.getConst(Opcode::ConstNull, ty, 0);
  if (isa<PoisonValue>(c))
    return out.getConst(Opcode::ConstPoison, ty, 0);
  // undef => freeze poison, the same for all users of this type.
  if (isa<UndefValue>(c)) {
    const OpId poison = out.getConst(Opcode::ConstPoison, ty, 0);
    const OpId id = out.create(Opcode::Freeze, ty, 0, {&poison, 1});
    const BlockId entry = blockId(&f.getEntryBlock());
    if (const OpId first = out.first(entry); first != OpId::None)
      out.insertBefore(first, id);
    else
      out.append(entry, id);
    return id;
  }
  c = replaceUndef(c);
  if (isa<GlobalValue>(c))
    return out.getConst(Opcode::ConstSymbol, ty, uint64_t(b.symbolId(c)) << 32);
  if (auto *gep = dyn_cast<GEPOperator>(c))
    if (const std::optional<int32_t> offset = symbolOffset(*gep, b.dl))
      return out.getConst(Opcode::ConstSymbol, ty,
                          uint64_t(b.symbolId(gep->getPointerOperand())) << 32 | uint32_t(*offset),
                          toFlags(gep->getNoWrapFlags()));
  return out.getConst(Opcode::ConstOpaque, ty, uint64_t(b.symbolId(c)) << 32);
}

OpId Importer::use(Value *v) {
  auto [it, is_new] = ids.try_emplace(v, OpId::None);
  if (!is_new)
    return it->second;
  if (auto *c = dyn_cast<Constant>(v))
    return it->second = constant(c);
  assert((isa<MetadataAsValue, llvm::InlineAsm>(v)) && "use before the definition");
  return it->second = out.getConst(Opcode::ConstOpaque, b.typeId(v->getType()), uint64_t(b.symbolId(v)) << 32);
}

// Uses the content of operands.
OpId Importer::create(Opcode opc, Instruction &i, unsigned flags, uint32_t extra) {
  OpId id = out.create(opc, b.typeId(i.getType()), flags, {operands.data(), operands.size()}, extra);
  out.append(blockId(i.getParent()), id);
  return id;
}

OpId Importer::createWithWords(Opcode opc, Instruction &i, ArrayRef<unsigned> words) {
  return create(opc, i, words.size(), out.addWords({words.data(), words.size()}));
}

// One op for each variable index and for each run of constant indices.
OpId Importer::importGEP(GetElementPtrInst &gep) {
  unsigned flags = toFlags(gep.getNoWrapFlags());
  Type *index_ty = b.dl.getIndexType(gep.getType());
  OpId ptr = use(gep.getPointerOperand());
  int64_t offset = 0;
  auto add = [&](OpId index, uint32_t scale) {
    operands.assign({ptr, index});
    ptr = create(Opcode::GEP, gep, flags, scale);
  };
  auto add_offset = [&] {
    if (offset)
      add(out.getConst(Opcode::ConstInt, b.typeId(index_ty), offset), 1);
    offset = 0;
  };
  for (auto gti = gep_type_begin(gep), e = gep_type_end(gep); gti != e; ++gti) {
    Value *index = gti.getOperand();
    int64_t delta;
    uint32_t scale = 1;
    if (StructType *st = gti.getStructTypeOrNull()) {
      delta = b.dl.getStructLayout(st)->getElementOffset(cast<ConstantInt>(index)->getZExtValue());
    } else {
      scale = gti.getSequentialElementStride(b.dl).getFixedValue();
      if (!scale)
        continue;
      auto *ci = dyn_cast<ConstantInt>(index);
      if (!ci) {
        add_offset();
        OpId id = use(index);
        if (index->getType() != index_ty) {
          operands.assign({id});
          id = out.create(index->getType()->getIntegerBitWidth() > index_ty->getIntegerBitWidth() ? Opcode::Trunc
                                                                                                  : Opcode::SExt,
                          b.typeId(index_ty), 0, {operands.data(), 1});
          out.append(blockId(gep.getParent()), id);
        }
        add(id, scale);
        continue;
      }
      delta = int64_t(uint64_t(ci->getValue().sextOrTrunc(64).getSExtValue()) * scale);
    }
    if (AddOverflow(offset, delta, offset)) {
      offset -= delta;
      add_offset();
      offset = delta;
    }
  }
  add_offset();
  return ptr;
}

OpId Importer::importInst(Instruction &i) {
  operands.clear();
  switch (i.getOpcode()) {
  case Instruction::PHI: {
    OpId id = out.createPhi(b.typeId(i.getType()), getFMF(i), out.numPreds(blockId(i.getParent())));
    out.append(blockId(i.getParent()), id);
    phis.push_back({cast<PHINode>(&i), id});
    return id;
  }
  case Instruction::GetElementPtr:
    return importGEP(cast<GetElementPtrInst>(i));
  case Instruction::UncondBr:
    return create(Opcode::Br, i, 0, 0);
  case Instruction::CondBr: {
    operands.push_back(use(cast<CondBrInst>(i).getCondition()));
    uint64_t weight, other_weight;
    const bool is_known = extractBranchWeights(i, weight, other_weight);
    return create(Opcode::CondBr, i, 0, is_known ? lamvil::toProbability(weight, other_weight) : 0);
  }
  case Instruction::Switch: {
    auto &si = cast<SwitchInst>(i);
    operands.push_back(use(si.getCondition()));
    for (auto case_handle : si.cases())
      operands.push_back(use(case_handle.getCaseValue()));
    return create(Opcode::Switch, i, 0, 0);
  }
  case Instruction::Alloca: {
    auto &ai = cast<AllocaInst>(i);
    auto *size = dyn_cast<ConstantInt>(ai.getArraySize());
    if (!size || !size->isOne())
      operands.push_back(use(ai.getArraySize()));
    return create(Opcode::Alloca, i, Log2(ai.getAlign()), uint32_t(b.typeId(ai.getAllocatedType())));
  }
  default:
    break;
  }

  if (auto *minmax = dyn_cast<MinMaxIntrinsic>(&i);
      minmax && i.getType()->isIntegerTy() && i.getType()->getIntegerBitWidth() <= 64) {
    operands = {use(minmax->getLHS()), use(minmax->getRHS())};
    const llvm::Intrinsic::ID id = minmax->getIntrinsicID();
    return create(id == llvm::Intrinsic::smin   ? Opcode::SMin
                  : id == llvm::Intrinsic::smax ? Opcode::SMax
                  : id == llvm::Intrinsic::umin ? Opcode::UMin
                                                : Opcode::UMax,
                  i, 0, 0);
  }
  if (auto *cb = dyn_cast<CallBase>(&i)) {
    for (Value *v : cb->args())
      operands.push_back(use(v));
    operands.push_back(use(cb->getCalledOperand()));
    auto *ci = dyn_cast<CallInst>(&i);
    unsigned flags = ci && ci->getTailCallKind() == CallInst::TCK_Tail ? lamvil::Tail : 0;
    OpId call = create(isa<InvokeInst>(i) ? Opcode::Invoke : Opcode::Call, i, flags, b.callInfoId(*cb));
    if (uint32_t callee = calleeOf(out, b.info, call); callee != ~0u)
      out.addImportedCallee(callee);
    const OperandRange range = out.operands(call);
    for (const OpId v : range.first(range.size() - 1))
      if (const Op &def = out[v]; def.opc == Opcode::ConstSymbol)
        if (const uint32_t function = b.info.symbols[def.extra].function; function != ~0u)
          out.addImportedArgument(function);
    return call;
  }
  for (Value *v : i.operands())
    operands.push_back(use(v));
  if (i.isAtomic()) {
    operands.push_back(use(PoisonValue::get(PointerType::get(i.getContext(), 0)))); // The callee.
    return create(Opcode::Call, i, 0, b.atomicId(i));
  }
  switch (i.getOpcode()) {
  case Instruction::Load:
    return create(Opcode::Load, i, Log2(cast<LoadInst>(i).getAlign()) | i.isVolatile() * Volatile,
                  b.tagId(i.getMetadata(LLVMContext::MD_tbaa)));
  case Instruction::Store:
    return create(Opcode::Store, i, Log2(cast<StoreInst>(i).getAlign()) | i.isVolatile() * Volatile,
                  b.tagId(i.getMetadata(LLVMContext::MD_tbaa)));
  case Instruction::ICmp: {
    auto &cmp = cast<ICmpInst>(i);
    unsigned pred = cmp.getPredicate() - CmpInst::FIRST_ICMP_PREDICATE;
    return create(Opcode::ICmp, i, cmp.hasSameSign() * SameSign | pred << PredShift, 0);
  }
  case Instruction::FCmp:
    return create(Opcode::FCmp, i, getFMF(i) | unsigned(cast<FCmpInst>(i).getPredicate()) << PredShift, 0);
  case Instruction::ExtractValue:
    return createWithWords(Opcode::ExtractValue, i, cast<ExtractValueInst>(i).getIndices());
  case Instruction::InsertValue:
    return createWithWords(Opcode::InsertValue, i, cast<InsertValueInst>(i).getIndices());
  case Instruction::ShuffleVector: {
    ArrayRef<int> mask = cast<ShuffleVectorInst>(i).getShuffleMask();
    return createWithWords(Opcode::ShuffleVector, i, {reinterpret_cast<const unsigned *>(mask.data()), mask.size()});
  }
  case Instruction::LandingPad:
    return create(Opcode::LandingPad, i, cast<LandingPadInst>(i).isCleanup() * Cleanup, 0);
  default:
    // or disjoint x, y => add nuw nsw x, y
    if (const auto *d = dyn_cast<PossiblyDisjointInst>(&i); d && d->isDisjoint())
      return create(Opcode::Add, i, NUW | NSW, 0);
    return create(toOpcode(i.getOpcode()), i, getFlags(i), 0);
  }
}

uint32_t Importer::instanceOf(const MDNode *variable, const DILocation *loc) {
  auto [it, is_new] = instances.try_emplace({variable, loc->getInlinedAt()});
  if (is_new)
    it->second = out.addInstance({b.nodeId(const_cast<MDNode *>(variable)), b.nodeId(const_cast<DILocation *>(loc)),
                                  isa<DILabel>(variable)});
  return it->second;
}

// A location that is not understood becomes an unknown one.
void Importer::importRecord(const DbgRecord &dr, BlockId bb) {
  DebugRecord r{};
  r.value = OpId::None;
  if (auto *label = dyn_cast<DbgLabelRecord>(&dr)) {
    r.instance = instanceOf(label->getLabel(), dr.getDebugLoc());
    out.addRecord(r, out.last(bb), bb);
    return;
  }
  auto &dvr = cast<DbgVariableRecord>(dr);
  r.instance = instanceOf(dvr.getVariable(), dr.getDebugLoc());
  r.is_address = dvr.isDbgDeclare();
  bool is_known = (dvr.isDbgDeclare() || dvr.isDbgValue()) && !dvr.hasArgList() && !dvr.isKillLocation();
  for (auto op : dvr.getExpression()->expr_ops())
    if (op.getOp() == dwarf::DW_OP_plus_uconst && !r.is_indirect)
      r.offset += op.getArg(0);
    else if (op.getOp() == dwarf::DW_OP_plus_uconst && r.is_address && op.getArg(0) <= UINT32_MAX - r.pointee_offset)
      r.pointee_offset += op.getArg(0);
    else if (op.getOp() == dwarf::DW_OP_deref && !r.is_indirect)
      r.is_indirect = true;
    else if (op.getOp() != dwarf::DW_OP_stack_value && op.getOp() != dwarf::DW_OP_LLVM_fragment)
      is_known = false;
  if (auto fragment = dvr.getFragment()) {
    r.fragment_begin = fragment->OffsetInBits;
    r.fragment_size = fragment->SizeInBits;
  } else if (auto size = dvr.getVariable()->getSizeInBits(); size && *size <= UINT32_MAX) {
    r.fragment_size = *size;
  }
  if (is_known) {
    Value *v = dvr.getValue();
    if (auto it = ids.find(v); it != ids.end())
      r.value = it->second;
    else if (isa<Constant>(v))
      r.value = use(v);
  }
  out.addRecord(r, out.last(bb), bb);
}

void Importer::run() {
  for (Argument &a : f.args()) {
    unsigned flags = 0;
    uint64_t size = 0;
    if (a.getType()->isPointerTy()) {
      flags = Log2(a.getPointerAlignment(b.dl)) & AlignMask;
      if (a.hasNoAliasAttr() || a.hasByValAttr())
        flags |= NoAlias;
      if (a.hasByValAttr())
        flags |= ByVal;
      size = a.hasByValAttr() ? a.getPassPointeeByValueCopySize(b.dl) : a.getDereferenceableBytes();
    }
    OpId op = out.create(Opcode::Arg, b.typeId(a.getType()), flags, {}, a.getArgNo());
    out.setDereferenceable(op, std::min<uint64_t>(size, UINT32_MAX));
    ids[&a] = op;
  }
  out.num_args = f.arg_size();
  out.index = b.info.symbols[b.symbolId(&f)].function;
  createBlocks();

  DebugLoc last_loc;
  uint32_t last_loc_id = 0;
  SmallVector<std::pair<unsigned, MDNode *>> mds;
  for (BasicBlock *bb : rpo)
    for (Instruction &i : *bb) {
      for (DbgRecord &dr : i.getDbgRecordRange())
        importRecord(dr, blockId(bb));
      if (isBundleAssume(i))
        continue;
      uint32_t first = out.numOps();
      OpId id = importInst(i);
      if (!i.getType()->isVoidTy())
        ids[&i] = id;
      uint32_t meta = 0;
      if (i.hasMetadataOtherThanDebugLoc()) {
        mds.clear();
        i.getAllMetadataOtherThanDebugLoc(mds);
        // Without debug info, a loop that has only locations has no metadata.
        erase_if(mds, [&](auto &p) {
          if (p.first == LLVMContext::MD_prof)
            return isa<CondBrInst>(i) && out[id].extra;
          return p.first == LLVMContext::MD_tbaa ? isa<LoadInst, StoreInst>(i)
                                                 : p.first == LLVMContext::MD_loop &&
                                                       all_of(drop_begin(p.second->operands()),
                                                              [](auto &x) { return isa_and_nonnull<DILocation>(x); });
        });
        if (!mds.empty()) {
          auto get_id = [&] {
            auto [it, is_new] =
                b.metadata_ids.try_emplace(Bridge::MetadataList(mds.begin(), mds.end()), b.metadata.size());
            if (is_new)
              b.metadata.push_back(it->first);
            return it->second;
          };
          meta = get_id();
          if (MDNode *loop = i.getMetadata(LLVMContext::MD_loop)) {
            while (b.info.loop_facts.size() <= meta)
              b.info.loop_facts.push({});
            b.info.loop_facts[meta] = {.is_scalar = any_of(loop->operands(), isWidthOne),
                                       .is_finite = findOptionMDForLoopID(loop, "llvm.loop.mustprogress") != nullptr};
          }
          size_t size = mds.size();
          erase_if(mds, [](auto &p) {
            return p.first == LLVMContext::MD_alias_scope || p.first == LLVMContext::MD_noalias;
          });
          if (mds.size() != size)
            b.info.addScopedMeta(meta, mds.empty() ? 0 : get_id());
        }
      }
      if (i.getDebugLoc() != last_loc) {
        last_loc = i.getDebugLoc();
        last_loc_id = b.nodeId(last_loc.getAsMDNode());
      }
      // A GEP becomes several ops, or none.
      for (uint32_t j = first; j != out.numOps(); ++j)
        out.attachments[OpId(j)] = {last_loc_id, meta};
    }

  for (auto [phi, id] : phis) {
    BlockId to = blockId(phi->getParent());
    operands.clear();
    unsigned n = 0;
    // Another order than in the first phi is rare.
    for (BlockId p : out.preds(to)) {
      while (n != phi->getNumIncomingValues() && blockId(phi->getIncomingBlock(n)) == BlockId::None)
        ++n;
      unsigned at = n++;
      if (at >= phi->getNumIncomingValues() || blockId(phi->getIncomingBlock(at)) != p) {
        at = 0;
        while (blockId(phi->getIncomingBlock(at)) != p)
          ++at;
      }
      operands.push_back(use(phi->getIncomingValue(at)));
    }
    for (unsigned i = 0; i != operands.size(); ++i)
      out.initOperand(id, i, operands[i]);
  }
}

void Bridge::import(Function &f, Func &out) {
  out.is_null_valid = f.nullPointerIsDefined();
  Importer(*this, f, out).run();
  for (BasicBlock &bb : f)
    bb.dropAllReferences();
  while (!f.empty())
    f.begin()->eraseFromParent();
}

//===----------------------------------------------------------------------===//
// Export
//===----------------------------------------------------------------------===//

class Exporter {
  Bridge &b;
  const Func &in;
  Function &f;
  DenseMap<std::pair<MDNode *, DILocation *>, MDNode *> loop_ids;
  // Nodes of Func::inlinedLocs and inlinedCalls.
  LocationMap locations;
  OwnedVec<Value *, OpId> values;
  OwnedVec<BasicBlock *, BlockId> blocks;
  SmallVector<Value *> operands;
  // Only for debug records.
  DomTree dt;

  Value *constant(OpId op);
  Value *use(OpId op) {
    Value *&v = values[op];
    return v ? v : v = constant(op);
  }
  Type *type(TypeId id) { return b.type(id); }
  Instruction *createInst(OpId op, BlockId from);
  MDNode *loopId(MDNode *id, DILocation *branch);
  DbgRecord *createRecord(const DebugRecord &r, BlockId at);

public:
  Exporter(Bridge &b, const Func &in, Function &f) : b(b), in(in), f(f), locations(b, in) {}
  void run();
};

DILocation *LocationMap::get(uint32_t id) {
  if (id < Func::first_inlined_loc)
    return cast_or_null<DILocation>(b.nodes[id]);
  id -= Func::first_inlined_loc;
  if (!inlined_locs[id]) {
    const auto [loc, call, other_loc] = f.inlined_locs[id];
    if (call != ~0u && !inlined_calls[call]) {
      DILocation *at = get(f.inlined_calls[call]);
      inlined_calls[call] = DILocation::getDistinct(at->getContext(), at->getLine(), at->getColumn(), at->getScope(),
                                                    at->getInlinedAt(), at->isImplicitCode());
    }
    DILocation *at = get(loc);
    const bool has_line = !other_loc || (other_loc != ~0u && get(other_loc)->getLine() == at->getLine());
    inlined_locs[id] = DILocation::get(at->getContext(), has_line ? at->getLine() : 0, other_loc ? 0 : at->getColumn(),
                                       at->getScope(), call == ~0u ? at->getInlinedAt() : inlined_calls[call],
                                       at->isImplicitCode());
  }
  return inlined_locs[id];
}

Value *Exporter::constant(OpId op) {
  const Op &def = in[op];
  Type *t = type(def.type);
  uint64_t bits = in.constBits(op);
  switch (def.opc) {
  case Opcode::ConstInt:
    return ConstantInt::get(t, bits);
  case Opcode::ConstFP:
    return ConstantFP::get(t, APFloat(t->getFltSemantics(), APInt(t->getScalarSizeInBits(), bits)));
  case Opcode::ConstNull:
    return Constant::getNullValue(t);
  case Opcode::ConstSplat: {
    Type *element = t->getScalarType();
    return element->isIntegerTy()
               ? ConstantInt::get(t, bits)
               : ConstantFP::get(t, APFloat(element->getFltSemantics(), APInt(element->getScalarSizeInBits(), bits)));
  }
  case Opcode::ConstPoison:
    return PoisonValue::get(t);
  case Opcode::ConstSymbol: {
    auto *c = b.info.symbols[def.extra].created ? b.symbolValue(def.extra) : cast<Constant>(b.symbols[def.extra]);
    if (!in.symbolOffset(op))
      return c;
    Type *index_ty = b.dl.getIndexType(t);
    return ConstantExpr::getPtrAdd(c, ConstantInt::getSigned(index_ty, in.symbolOffset(op)), toGEPFlags(def.flags));
  }
  case Opcode::ConstOpaque:
    return b.symbols[def.extra];
  default:
    llvm_unreachable("use before the definition");
  }
}

Instruction *Exporter::createInst(OpId op, BlockId from) {
  const Op &def = in[op];
  LLVMContext &ctx = f.getContext();
  if (def.opc == Opcode::Phi)
    return PHINode::Create(type(def.type), def.numOperands());
  operands.clear();
  for (OpId v : in.operands(op))
    operands.push_back(use(v));
  auto succ = [&](unsigned i) { return blocks[in.succs(from)[i]]; };
  if (isBinary(def.opc))
    return BinaryOperator::Create(Instruction::BinaryOps(toLLVMOpcode(def.opc)), operands[0], operands[1]);
  if (isCast(def.opc))
    return CastInst::Create(Instruction::CastOps(toLLVMOpcode(def.opc)), operands[0], type(def.type));
  auto words = [&] {
    std::span<const uint32_t> w = in.words(op);
    return ArrayRef<unsigned>(w.data(), w.size());
  };
  switch (def.opc) {
  case Opcode::FNeg:
    return UnaryOperator::CreateFNeg(operands[0]);
  case Opcode::ICmp: {
    auto *cmp = new ICmpInst(CmpInst::Predicate((def.flags >> PredShift) + CmpInst::FIRST_ICMP_PREDICATE), operands[0],
                             operands[1]);
    cmp->setSameSign(def.flags & SameSign);
    return cmp;
  }
  case Opcode::FCmp:
    return new FCmpInst(CmpInst::Predicate(def.flags >> PredShift), operands[0], operands[1]);
  case Opcode::Select:
    return SelectInst::Create(operands[0], operands[1], operands[2]);
  case Opcode::Freeze:
    return new FreezeInst(operands[0]);
  case Opcode::GEP: {
    Type *t = Type::getInt8Ty(ctx);
    if (def.extra != 1)
      t = ArrayType::get(t, def.extra);
    return GetElementPtrInst::Create(t, operands[0], operands[1], toGEPFlags(def.flags));
  }
  case Opcode::ExtractValue:
    return ExtractValueInst::Create(operands[0], words());
  case Opcode::InsertValue:
    return InsertValueInst::Create(operands[0], operands[1], words());
  case Opcode::ExtractElement:
    return ExtractElementInst::Create(operands[0], operands[1]);
  case Opcode::InsertElement:
    return InsertElementInst::Create(operands[0], operands[1], operands[2]);
  case Opcode::ShuffleVector: {
    ArrayRef<unsigned> w = words();
    return new ShuffleVectorInst(operands[0], operands[1],
                                 ArrayRef<int>(reinterpret_cast<const int *>(w.data()), w.size()));
  }
  case Opcode::Alloca:
    return new AllocaInst(type(TypeId(def.extra)), 0, operands.empty() ? nullptr : operands[0],
                          Align(1ull << (def.flags & AlignMask)));
  case Opcode::Load:
    return new LoadInst(type(def.type), operands[0], "", def.flags & Volatile, Align(1ull << (def.flags & AlignMask)));
  case Opcode::Store:
    return new StoreInst(operands[0], operands[1], def.flags & Volatile, Align(1ull << (def.flags & AlignMask)));
  case Opcode::Call:
  case Opcode::Invoke: {
    Value *callee = operands.pop_back_val();
    if (def.extra >= b.call_infos.size()) {
      const CallInfo &created = b.info.calls[def.extra];
      const auto id = created.kind == Intrinsic::Sqrt    ? llvm::Intrinsic::sqrt
                      : created.kind == Intrinsic::Bswap ? llvm::Intrinsic::bswap
                      : created.kind == Intrinsic::Fshl  ? llvm::Intrinsic::fshl
                                                         : llvm::Intrinsic::not_intrinsic;
      if (id != llvm::Intrinsic::not_intrinsic)
        return CallInst::Create(llvm::Intrinsic::getOrInsertDeclaration(&b.m, id, operands[0]->getType()), operands);
      // One that was no intrinsic before has no callee.
      auto *function = dyn_cast<Function>(callee);
      Type *to = operands[0]->getType(), *size = operands[2]->getType();
      if (!function)
        function = created.kind == Intrinsic::Memset
                       ? llvm::Intrinsic::getOrInsertDeclaration(&b.m, llvm::Intrinsic::memset, {to, size})
                       : llvm::Intrinsic::getOrInsertDeclaration(&b.m, llvm::Intrinsic::memcpy,
                                                                 {to, operands[1]->getType(), size});
      auto *mi = cast<MemIntrinsic>(CallInst::Create(function, operands));
      mi->setDestAlignment(Align(1ull << created.dst_align));
      if (auto *mt = dyn_cast<MemTransferInst>(mi))
        mt->setSourceAlignment(Align(1ull << created.src_align));
      return mi;
    }
    const Bridge::CallInfo &info = *b.call_infos[def.extra];
    if (info.atomic) {
      Instruction *atomic = info.atomic->clone();
      for (unsigned i = 0; i != operands.size(); ++i)
        atomic->setOperand(i, operands[i]);
      return atomic;
    }
    if (auto *f = dyn_cast<Function>(callee);
        f && f->isIntrinsic() && !operands.empty() && operands[0]->getType()->isFloatingPointTy() &&
        operands[0]->getType() != info.type->getParamType(0))
      return CallInst::Create(
          llvm::Intrinsic::getOrInsertDeclaration(&b.m, f->getIntrinsicID(), operands[0]->getType()), operands);
    CallBase *cb;
    if (def.opc == Opcode::Invoke) {
      cb = InvokeInst::Create(info.type, callee, succ(0), succ(1), operands);
    } else {
      auto *ci = CallInst::Create(info.type, callee, operands);
      ci->setTailCallKind(info.tail_kind || !(def.flags & Tail) ? CallInst::TailCallKind(info.tail_kind)
                                                                : CallInst::TCK_Tail);
      cb = ci;
    }
    cb->setCallingConv(info.calling_conv);
    cb->setAttributes(info.attrs);
    setFMF(*cb, info.fmf);
    return cb;
  }
  case Opcode::LandingPad: {
    auto *lp = LandingPadInst::Create(type(def.type), operands.size());
    lp->setCleanup(def.flags & Cleanup);
    for (Value *v : operands)
      lp->addClause(cast<Constant>(v));
    return lp;
  }
  case Opcode::Ret:
    return ReturnInst::Create(ctx, operands.empty() ? nullptr : operands[0]);
  case Opcode::Br:
    return UncondBrInst::Create(succ(0));
  case Opcode::CondBr: {
    auto *br = CondBrInst::Create(operands[0], succ(0), succ(1));
    if (def.extra)
      br->setMetadata(LLVMContext::MD_prof,
                      MDBuilder(ctx).createBranchWeights(def.extra, lamvil::invertProbability(def.extra)));
    return br;
  }
  case Opcode::Switch: {
    auto *si = SwitchInst::Create(operands[0], succ(0), operands.size() - 1);
    for (unsigned i = 1; i != operands.size(); ++i)
      si->addCase(cast<ConstantInt>(operands[i]), succ(i));
    return si;
  }
  case Opcode::Resume:
    return ResumeInst::Create(operands[0]);
  case Opcode::Unreachable:
    return new UnreachableInst(ctx);
  default:
    llvm_unreachable("not an instruction");
  }
}

// The locations in the !llvm.loop of an inlined loop must be inlined at the
// same call as its branch.
MDNode *Exporter::loopId(MDNode *id, DILocation *branch) {
  if (none_of(id->operands(), [](const MDOperand &x) { return isa_and_nonnull<DILocation>(x); }))
    return id;
  DILocation *call = branch ? branch->getInlinedAt() : nullptr;
  MDNode *&copy = loop_ids[{id, call}];
  if (copy)
    return copy;
  SmallVector<Metadata *> operands{nullptr};
  for (const MDOperand &x : drop_begin(id->operands())) {
    auto *loc = dyn_cast_or_null<DILocation>(x);
    if (loc && loc->getInlinedAtScope()->getSubprogram() != f.getSubprogram()) {
      if (!call || loc->getInlinedAt())
        continue;
      operands.push_back(DILocation::get(f.getContext(), loc->getLine(), loc->getColumn(), loc->getScope(), call));
    } else {
      operands.push_back(x);
    }
  }
  copy = MDNode::getDistinct(f.getContext(), operands);
  copy->replaceOperandWith(0, copy);
  return copy;
}

// Returns null if there is nothing to say. The ops before the record have
// their values.
DbgRecord *Exporter::createRecord(const DebugRecord &r, BlockId at) {
  const VariableInstance &instance = in.instance(r.instance);
  DebugLoc loc(locations.get(instance.loc));
  if (auto *label = dyn_cast<DILabel>(b.nodes[instance.variable]))
    return new DbgLabelRecord(label, loc);
  auto *variable = cast<DILocalVariable>(b.nodes[instance.variable]);
  Value *v = nullptr;
  if (r.value != OpId::None && in[r.value].opc != Opcode::Dead) {
    // The passes keep the records of a value that no longer dominates them.
    BlockId def = in[r.value].block;
    if (def == BlockId::None)
      v = use(r.value);
    else if (def == at || dt.dominates(dt.number[def], dt.number[at]))
      v = values[r.value];
  }
  SmallVector<uint64_t> ops;
  if (r.is_address) {
    if (!v)
      return nullptr;
  } else if (v && !r.is_indirect && b.dl.getTypeSizeInBits(v->getType()).getFixedValue() < r.fragment_size) {
    v = nullptr;
  }
  if (v) {
    // Without a slot, the pointer is `v` itself, and the last deref only says that the variable is in memory.
    DIExpression::appendOffset(ops, r.is_address ? r.offset : r.offset + r.pointee_offset);
    if (r.is_indirect) {
      ops.push_back(dwarf::DW_OP_deref);
      if (r.is_address)
        DIExpression::appendOffset(ops, r.pointee_offset);
    } else if (r.offset && !r.is_address)
      ops.push_back(dwarf::DW_OP_stack_value);
  } else {
    v = PoisonValue::get(Type::getInt32Ty(f.getContext()));
  }
  if (r.fragment_begin || (r.fragment_size && r.fragment_size != variable->getSizeInBits()))
    ops.append({dwarf::DW_OP_LLVM_fragment, r.fragment_begin, r.fragment_size});
  auto *expression = DIExpression::get(f.getContext(), ops);
  return r.is_address ? DbgVariableRecord::createDVRDeclare(v, variable, expression, loc)
                      : DbgVariableRecord::createDbgVariableRecord(v, variable, expression, loc);
}

void Exporter::run() {
  if (in.hasRecords())
    dt.compute(in);
  values.assign(in.numOps(), nullptr);
  blocks.assign(in.numBlocks(), nullptr);
  for (uint32_t i = 0; i != in.num_args; ++i)
    values[OpId(i)] = f.getArg(i);
  Temp temp;
  Vec<BlockId> rpo;
  computeRPO(in, temp, rpo);
  for (BlockId id : rpo)
    blocks[id] = BasicBlock::Create(f.getContext());
  for (BasicBlock *bb : blocks)
    if (bb)
      bb->insertInto(&f);

  for (BlockId id : rpo) {
    uint32_t at_start = in.recordsAt(id), after_last = ~0u;
    for (OpId op : in.ops(id)) {
      Instruction *new_inst = createInst(op, id);
      new_inst->insertInto(blocks[id], blocks[id]->end());
      if (in.hasRecords()) {
        // LLVM's LoopSimplify does not support records before a landing pad.
        if (in[op].opc != Opcode::Phi && in[op].opc != Opcode::LandingPad)
          for (uint32_t list : {std::exchange(at_start, ~0u), after_last})
            in.forEachRecord(list, [&](const DebugRecord &r) {
              if (DbgRecord *dr = createRecord(r, id))
                blocks[id]->insertDbgRecordBefore(dr, new_inst->getIterator());
            });
        after_last = in.recordsAfter(op);
      }
      values[op] = new_inst;
      const Op &def = in[op];
      if (isBinary(def.opc) || isCast(def.opc))
        setFlags(*new_inst, def.flags);
      else if (def.opc == Opcode::FNeg || def.opc == Opcode::FCmp || def.opc == Opcode::Select ||
               def.opc == Opcode::Phi)
        setFMF(*new_inst, def.flags);
      else if (def.opc == Opcode::Load || def.opc == Opcode::Store)
        new_inst->setMetadata(LLVMContext::MD_tbaa, b.tags[def.extra]);
      Attachment a = in.attachments[op];
      if (a.loc)
        new_inst->setDebugLoc(DebugLoc(locations.get(a.loc)));
      if (a.meta)
        for (auto [kind, node] : b.metadata[a.meta])
          new_inst->setMetadata(kind, kind == LLVMContext::MD_loop ? loopId(node, new_inst->getDebugLoc()) : node);
    }
  }

  for (BlockId id : rpo)
    for (OpId op : in.phis(id)) {
      auto *phi = cast<PHINode>(values[op]);
      for (unsigned i = 0; i != in[op].numOperands(); ++i)
        if (BasicBlock *p = blocks[in.preds(id)[i]])
          phi->addIncoming(use(in.operand(op, i)), p);
    }
}

void Bridge::mergeAttributes(Function &caller, const Function &callee) {
  AttributeFuncs::mergeAttributesForInlining(caller, callee);
  if (!caller.hasPersonalityFn() && callee.hasPersonalityFn())
    caller.setPersonalityFn(callee.getPersonalityFn());
}

void Bridge::exportTo(const Func &in, Function &f) { Exporter(*this, in, f).run(); }
} // namespace lamvil
