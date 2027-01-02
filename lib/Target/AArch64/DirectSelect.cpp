//===- DirectSelect.cpp - Instructions of the direct code generator -------===//
#include "Target/AArch64/AArch64DirectCodeGen.h"
#include "Target/AArch64/AArch64InlineAsm.h"

namespace lamvil {
using namespace a64;

static CC toCC(Pred p) {
  static constexpr CC table[] = {CC::EQ, CC::NE, CC::HI, CC::HS, CC::LO, CC::LS, CC::GT, CC::GE, CC::LT, CC::LE};
  return table[unsigned(p)];
}

//===----------------------------------------------------------------------===//
// Moves
//===----------------------------------------------------------------------===//

void AArch64DirectCodeGen::move(Reg dst, Reg src) {
  if (dst == src)
    return;
  uses_frame |= src == X29;
  if (isFP(dst))
    isFP(src) ? e.fp(FMOV, true, dst, src) : e.convert(FMOVtoFP, true, true, dst, src);
  else if (isFP(src))
    e.convert(FMOVtoGP, true, true, dst, src);
  else if (dst == SP || src == SP)
    e.word(0x91000000 | src << 5 | dst);
  else
    e.inst(ORR, true, dst, XZR, src);
}

void AArch64DirectCodeGen::moveFPImm(Reg r, uint64_t bits, PartTy ty) {
  if (!bits)
    return e.word(0x2f00e400 | (r & 31)); // movi d, #0
  const bool is_double = ty.size == 8;
  // fmov has the sign, three bits of the exponent and four of the mantissa.
  const unsigned rest = is_double ? 48 : 19, exponent = bits >> (rest + 6) & (is_double ? 0x1ff : 0x3f);
  if (!(bits & ((uint64_t(1) << rest) - 1)) && std::has_single_bit((exponent + 1) & (is_double ? 0x1fe : 0x3e)) &&
      (exponent == (is_double ? 0x100 : 0x20) || exponent == (is_double ? 0xff : 0x1f))) {
    const uint32_t imm = (bits >> (ty.bits - 1) & 1) << 7 | (bits >> rest & 0x7f);
    return e.word(0x1e201000 | uint32_t(is_double) << 22 | imm << 13 | (r & 31));
  }
  e.moveImm(X17, bits);
  e.convert(FMOVtoFP, is_double, is_double, r, X17);
}

void AArch64DirectCodeGen::extend(Reg dst, Reg src, PartTy ty, bool is_signed) {
  if (ty.bits == 64)
    return move(dst, src);
  if (ty.bits == 32 && !is_signed)
    return e.inst(ORR, false, dst, XZR, src);
  e.bitfield(is_signed, is_signed || ty.is64(), dst, src, 0, ty.bits);
}

void AArch64DirectCodeGen::widen(Reg r, PartTy ty, bool is_signed) {
  if (ty.isNarrow())
    is_signed ? sext(r, ty) : zext(r, ty);
}

void AArch64DirectCodeGen::addImm(Reg dst, Reg src, int64_t imm) {
  imm ? e.instImm(ADD, true, dst, src, imm) : move(dst, src);
}

void AArch64DirectCodeGen::addScaled(Reg dst, Reg base, Reg index, int64_t stride) {
  if (std::has_single_bit(uint64_t(stride)))
    return e.shifted(ADD, true, dst, base, index, std::countr_zero(uint64_t(stride)));
  e.moveImm(X17, stride);
  e.inst(MADD, true, dst, index, X17, base);
}

bool AArch64DirectCodeGen::setCC(Reg r, Cond c) {
  if (failed())
    return false;
  e.select(CSINC, false, r, XZR, XZR, c.cc ^ 1);
  if (c.combine == Cond::And)
    e.select(CSEL, false, r, r, XZR, c.cc2);
  else if (c.combine == Cond::Or)
    e.select(CSINC, false, r, r, XZR, c.cc2 ^ 1);
  return true;
}

std::optional<int64_t> AArch64DirectCodeGen::constantInt(OpId v, bool is_signed) {
  const Op &def = (*f)[v];
  const TypeInfo &type = m.types[def.type];
  if (def.opc == Opcode::ConstNull && type.kind == TypeKind::Ptr)
    return 0;
  if (def.opc != Opcode::ConstInt || type.kind != TypeKind::Int)
    return std::nullopt;
  return is_signed ? signExtend(f->constBits(v), type.bits) : f->constBits(v);
}

// Loads that extend.
bool AArch64DirectCodeGen::foldsLoad(OpId user, OpId load) {
  const ValueTy &ty = typeOf(load);
  return (*f)[user].opc == Opcode::SExt && ty.isScalar() && ty.parts[0].hasExactSize() && typeOf(user).isScalar();
}

//===----------------------------------------------------------------------===//
// Compares
//===----------------------------------------------------------------------===//

DirectCodeGen::Cond AArch64DirectCodeGen::testBit0(Reg r) {
  e.instImm(ANDS, false, XZR, r, 1);
  return {Cond::One, CC::NE};
}

DirectCodeGen::Cond AArch64DirectCodeGen::compareImm(Reg r, bool is64, int64_t imm, bool greater) {
  e.instImm(SUBS, is64, XZR, r, imm);
  return {Cond::One, greater ? CC::GT : CC::EQ};
}

DirectCodeGen::Cond AArch64DirectCodeGen::compare(OpId op) {
  const Op &def = (*f)[op];
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (def.opc == Opcode::ICmp && isWide(l))
    return compareWide(op);
  const PartTy ty = scalarTy(l);
  if (failed())
    return {};
  if (def.opc == Opcode::FCmp) {
    // After fcmp, an unordered result has C and V set.
    static constexpr struct {
      Cond::CombineTy combine;
      CC cc, cc2;
    } conditions[] = {
        {}, // false
        {Cond::One, CC::EQ, CC::EQ},
        {Cond::One, CC::GT, CC::GT},
        {Cond::One, CC::GE, CC::GE},
        {Cond::One, CC::MI, CC::MI},
        {Cond::One, CC::LS, CC::LS},
        {Cond::Or, CC::MI, CC::GT},
        {Cond::One, CC::VC, CC::VC},
        {Cond::One, CC::VS, CC::VS},
        {Cond::Or, CC::EQ, CC::VS},
        {Cond::One, CC::HI, CC::HI},
        {Cond::One, CC::PL, CC::PL},
        {Cond::One, CC::LT, CC::LT},
        {Cond::One, CC::LE, CC::LE},
        {Cond::One, CC::NE, CC::NE},
    };
    const unsigned pred = def.flags >> PredShift;
    if (pred == FFalse || pred == FTrue || ty.size < 4) {
      fail("fcmp");
      return {};
    }
    const RegLock a = use(l), b = use(r);
    e.fp(FCMP, ty.size == 8, 0, a, b);
    return {conditions[pred].combine, conditions[pred].cc, conditions[pred].cc2};
  }
  const Pred p = getPred(def);
  const bool is64 = ty.is64(), is_signed = p >= Pred::SGT;
  const RegLock a = use(l);
  widen(a, ty, is_signed);
  if (std::optional<int64_t> imm = constantInt(r, is_signed || !ty.isNarrow())) {
    e.instImm(SUBS, is64, XZR, a, *imm);
  } else {
    const RegLock b = use(r);
    widen(b, ty, is_signed);
    e.inst(SUBS, is64, XZR, a, b);
  }
  return {Cond::One, toCC(p)};
}

DirectCodeGen::Cond AArch64DirectCodeGen::compareWide(OpId op) {
  Pred p = getPred((*f)[op]);
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(l).in_memory || typeOf(l).parts[1].bits != 64) {
    failType("icmp of a", (*f)[l].type);
    return {};
  }
  // l - r gives l < r; l > r is r < l.
  if (p == Pred::UGT || p == Pred::ULE || p == Pred::SGT || p == Pred::SLE) {
    std::swap(l, r);
    p = swapPred(p);
  }
  const RegLock l_lo = use(l, 0), l_hi = use(l, 1), r_lo = use(r, 0), r_hi = use(r, 1);
  e.inst(SUBS, true, XZR, l_lo, r_lo);
  if (p == Pred::EQ || p == Pred::NE)
    e.word(0xfa400000 | r_hi << 16 | l_hi << 5); // ccmp l_hi, r_hi, #0, eq
  else
    e.inst(SBCS, true, XZR, l_hi, r_hi);
  return {Cond::One, toCC(p)};
}

//===----------------------------------------------------------------------===//
// Integer and floating-point operations
//===----------------------------------------------------------------------===//

void AArch64DirectCodeGen::compileFP(OpId op, Inst i, std::span<const OpId> args) {
  const PartTy ty = scalarTy(op);
  if (ty.size < 4)
    fail("_Float16");
  if (failed())
    return;
  RegLock regs[3];
  for (size_t j = 0; j != args.size(); ++j)
    regs[j] = use(args[j]);
  RegLock r = alloc(true, hint(op));
  e.fp(i, ty.size == 8, r, regs[0], args.size() > 1 ? Reg(regs[1]) : Reg(0), args.size() > 2 ? Reg(regs[2]) : Reg(0));
  define(op, std::move(r));
}

void AArch64DirectCodeGen::compileBinary(OpId op) {
  const Op &def = (*f)[op];
  if (isWide(op))
    return compileWide(op);
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  Inst inst;
  switch (def.opc) {
  case Opcode::Add:
    inst = ADD;
    break;
  case Opcode::Sub:
    inst = SUB;
    break;
  case Opcode::And:
    inst = AND;
    break;
  case Opcode::Or:
    inst = ORR;
    break;
  case Opcode::Xor:
    inst = EOR;
    break;
  case Opcode::Mul:
    inst = MADD;
    break;
  case Opcode::FAdd:
    return compileFP(op, FADD, f->operands(op));
  case Opcode::FSub:
    return compileFP(op, FSUB, f->operands(op));
  case Opcode::FMul:
    return compileFP(op, FMUL, f->operands(op));
  case Opcode::FDiv:
    return compileFP(op, FDIV, f->operands(op));
  case Opcode::FRem:
    return callMath("fmod", f->operands(op), op);
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr:
    return compileShift(op, ty);
  default:
    return compileDivision(op, ty);
  }
  // Narrow integers are computed in 32 or 64 bits.
  const RegLock a = use(l);
  const std::optional<int64_t> imm = constantInt(r, true);
  const bool is_shift = inst == MADD && imm && std::has_single_bit(uint64_t(*imm));
  const bool has_imm = imm && (inst != MADD || is_shift);
  RegLock b;
  if (!has_imm)
    b = use(r);
  RegLock d = allocGP(hint(op));
  if (is_shift)
    e.shiftLeft(ty.is64(), d, a, std::countr_zero(uint64_t(*imm)));
  else if (has_imm)
    e.instImm(inst, ty.is64(), d, a, *imm);
  else
    e.inst(inst, ty.is64(), d, a, b, inst == MADD ? XZR : Reg(0));
  define(op, std::move(d), /*is_zext=*/ty.bits == 32);
}

void AArch64DirectCodeGen::compileShift(OpId op, PartTy ty) {
  const Opcode opc = (*f)[op].opc;
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  const bool is64 = ty.is64(), is_signed = opc == Opcode::AShr;
  const RegLock a = use(l);
  if ((*f)[r].opc == Opcode::ConstInt) {
    // Shifting by more is poison.
    const unsigned n = f->constBits(r) < ty.bits ? f->constBits(r) : 0;
    RegLock d = allocGP(hint(op));
    if (opc == Opcode::Shl)
      e.shiftLeft(is64, d, a, n);
    else
      e.bitfield(is_signed, is64, d, a, n, ty.bits - n);
    return define(op, std::move(d), ty.bits == 32 || opc == Opcode::LShr);
  }
  if (opc != Opcode::Shl)
    widen(a, ty, is_signed);
  const RegLock count = use(r);
  RegLock d = allocGP(hint(op));
  e.inst(opc == Opcode::Shl ? LSLV : is_signed ? ASRV : LSRV, is64, d, a, count);
  define(op, std::move(d), ty.bits == 32 || opc == Opcode::LShr);
}

void AArch64DirectCodeGen::compileDivision(OpId op, PartTy ty) {
  const Opcode opc = (*f)[op].opc;
  const bool is_signed = opc == Opcode::SDiv || opc == Opcode::SRem, is64 = ty.is64();
  const RegLock a = use(f->operand(op, 0));
  widen(a, ty, is_signed);
  const RegLock b = use(f->operand(op, 1));
  widen(b, ty, is_signed);
  RegLock d = allocGP(hint(op));
  e.inst(is_signed ? SDIV : UDIV, is64, d, a, b);
  if (opc == Opcode::URem || opc == Opcode::SRem)
    e.inst(MSUB, is64, d, d, b, a);
  define(op, std::move(d), ty.bits == 32 || !is_signed);
}

// Integers of 128 bits.
void AArch64DirectCodeGen::compileWide(OpId op) {
  const Op &def = (*f)[op];
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(op).in_memory || typeOf(op).parts[1].bits != 64)
    return failType("arithmetic on a", def.type);
  Inst op_lo, op_hi;
  switch (def.opc) {
  case Opcode::Add:
    op_lo = ADDS, op_hi = ADC;
    break;
  case Opcode::Sub:
    op_lo = SUBS, op_hi = SBC;
    break;
  case Opcode::And:
    op_lo = op_hi = AND;
    break;
  case Opcode::Or:
    op_lo = op_hi = ORR;
    break;
  case Opcode::Xor:
    op_lo = op_hi = EOR;
    break;
  case Opcode::UDiv:
    return callLibrary("__udivti3", f->operands(op), op, def.type);
  case Opcode::SDiv:
    return callLibrary("__divti3", f->operands(op), op, def.type);
  case Opcode::URem:
    return callLibrary("__umodti3", f->operands(op), op, def.type);
  case Opcode::SRem:
    return callLibrary("__modti3", f->operands(op), op, def.type);
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr:
    return compileWideShift(op);
  case Opcode::Mul: {
    // The low halves give a 128-bit product; the cross products add to its high
    // half.
    const RegLock l_lo = use(l, 0), l_hi = use(l, 1), r_lo = use(r, 0), r_hi = use(r, 1);
    RegLock lo = allocGP(hint(op)), hi = allocGP();
    e.inst(UMULH, true, hi, l_lo, r_lo, 31);
    e.inst(MADD, true, hi, l_lo, r_hi, hi);
    e.inst(MADD, true, hi, l_hi, r_lo, hi);
    e.inst(MADD, true, lo, l_lo, r_lo, XZR);
    define(op, std::move(lo), false, 0);
    return define(op, std::move(hi), false, 1);
  }
  default:
    return fail("i128 operator");
  }
  // Loading the operands must not come between the two operations.
  const RegLock l_lo = use(l, 0), l_hi = use(l, 1), r_lo = use(r, 0), r_hi = use(r, 1);
  RegLock lo = allocGP(hint(op)), hi = allocGP();
  e.inst(op_lo, true, lo, l_lo, r_lo);
  e.inst(op_hi, true, hi, l_hi, r_hi);
  define(op, std::move(lo), false, 0);
  define(op, std::move(hi), false, 1);
}

void AArch64DirectCodeGen::compileWideShift(OpId op) {
  const Opcode opc = (*f)[op].opc;
  // Bits move from the half `from` to the half `to`.
  const bool is_left = opc == Opcode::Shl;
  const unsigned from_part = !is_left;
  const OpId l = f->operand(op, 0);
  const RegLock from = use(l, from_part), to = use(l, !from_part), count = use(f->operand(op, 1));
  const Inst shift = is_left ? LSLV : opc == Opcode::LShr ? LSRV : ASRV;
  RegLock far = allocGP(), near = allocGP(), t = allocGP();
  // The bits that cross, shifted by 1 and then by 63 - count.
  if (is_left)
    e.bitfield(/*is_signed=*/false, true, near, from, 1, 63);
  else
    e.shiftLeft(true, near, from, 1);
  e.inst(ORN, true, t, XZR, count);
  e.inst(is_left ? LSRV : LSLV, true, near, near, t);
  e.inst(is_left ? LSLV : LSRV, true, t, to, count);
  e.inst(ORR, true, near, near, t);
  e.inst(shift, true, far, from, count);
  Reg fill = XZR;
  if (opc == Opcode::AShr)
    fillSign(t, from), fill = t;
  // From 64 on, all bits come from the other half.
  e.instImm(ANDS, true, XZR, count, 64);
  e.select(CSEL, true, near, far, near, uint8_t(CC::NE));
  e.select(CSEL, true, far, fill, far, uint8_t(CC::NE));
  define(op, std::move(far), false, from_part);
  define(op, std::move(near), false, !from_part);
}

void AArch64DirectCodeGen::compileFPCast(OpId op, PartTy from, PartTy to) {
  const Opcode opc = (*f)[op].opc;
  if ((from.is_fp && from.size < 4) || (to.is_fp && to.size < 4))
    return fail("_Float16");
  const RegLock x = use(f->operand(op, 0));
  if (!from.is_fp)
    widen(x, from, opc == Opcode::SIToFP);
  RegLock r = alloc(to.is_fp, hint(op));
  switch (opc) {
  case Opcode::SIToFP:
  case Opcode::UIToFP:
    e.convert(opc == Opcode::SIToFP ? SCVTF : UCVTF, from.is64(), to.size == 8, r, x);
    break;
  case Opcode::FPToSI:
  case Opcode::FPToUI:
    e.convert(opc == Opcode::FPToSI ? FCVTZS : FCVTZU, to.is64(), from.size == 8, r, x);
    break;
  case Opcode::FPExt:
    e.fp(FCVTds, false, r, x);
    break;
  case Opcode::FPTrunc:
    e.fp(FCVTsd, false, r, x);
    break;
  default:
    return fail("cast");
  }
  define(op, std::move(r));
}

void AArch64DirectCodeGen::compileScalarSelect(OpId op) {
  const RegLock t = use(f->operand(op, 1)), other = use(f->operand(op, 2));
  const PartTy ty = typeOf(op).parts[0];
  RegLock d = alloc(ty.is_fp, hint(op));
  // Comes last, as materializing the operands may change the flags.
  const Cond c = condition(f->operand(op, 0));
  if (failed())
    return;
  auto select = [&](Reg a, Reg b, uint8_t cc) {
    if (ty.is_fp)
      e.fpSelect(true, d, a, b, cc);
    else
      e.select(CSEL, true, d, a, b, cc);
  };
  select(t, other, c.cc);
  if (c.combine == Cond::And)
    select(d, other, c.cc2);
  else if (c.combine == Cond::Or)
    select(t, d, c.cc2);
  define(op, std::move(d));
}

void AArch64DirectCodeGen::compileDynamicAlloca(OpId op) {
  const Op &def = (*f)[op];
  const uint64_t size = m.types[TypeId(def.extra)].size, align = uint64_t(1) << (def.flags & AlignMask);
  if (size > 1u << 28 || align > 1u << 28)
    return fail("dynamic alloca");
  RegLock r;
  if (def.numOperands()) {
    const PartTy ty = scalarTy(f->operand(op, 0));
    r = useMut(f->operand(op, 0), 0, hint(op));
    zext(r, ty);
    if (size != 1) {
      e.moveImm(X17, size);
      e.inst(MADD, true, r, r, X17, XZR);
    }
  } else {
    r = allocGP(hint(op));
    e.moveImm(r, size);
  }
  e.instImm(ADD, true, r, r, 15);
  e.instImm(AND, true, r, r, -16);
  e.word(0xcb206000 | r << 16 | SP << 5 | r); // sub r, sp, r
  if (align > 16)
    e.instImm(AND, true, r, r, -int64_t(align));
  move(SP, r);
  stack_align = std::max(stack_align, uint32_t(align));
  alloca_sums.push(offset());
  e.word(0x91400000 | r << 5 | r);
  e.word(0x91000000 | r << 5 | r);
  define(op, std::move(r));
}

//===----------------------------------------------------------------------===//
// Intrinsics
//===----------------------------------------------------------------------===//

void AArch64DirectCodeGen::compileAbs(OpId op, OpId v) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const bool is64 = ty.is64();
  const RegLock a = use(v);
  widen(a, ty, /*is_signed=*/true);
  RegLock d = allocGP(hint(op));
  e.instImm(SUBS, is64, XZR, a, 0);
  e.word(0x5a800400 | uint32_t(is64) << 31 | a << 16 | uint32_t(CC::PL) << 12 | a << 5 | d); // csneg
  define(op, std::move(d), ty.bits == 32);
}

void AArch64DirectCodeGen::compileOverflow(OpId op, Intrinsic kind, std::span<const OpId> args) {
  const OpId l = args[0], r = args[1];
  const bool is_signed =
      kind == Intrinsic::SAddOverflow || kind == Intrinsic::SSubOverflow || kind == Intrinsic::SMulOverflow;
  const bool is_add = kind == Intrinsic::SAddOverflow || kind == Intrinsic::UAddOverflow;
  const bool is_mul = kind == Intrinsic::SMulOverflow || kind == Intrinsic::UMulOverflow;
  // Subtracting clears the carry if there is a borrow.
  const Cond overflow{Cond::One, is_signed ? CC::VS : is_add ? CC::HS : CC::LO};
  if (isWide(l)) {
    // The result {i128, i1} is in memory.
    if (is_mul || typeOf(l).in_memory || typeOf(l).parts[1].bits != 64)
      return fail("overflow intrinsic type");
    const RegLock l_lo = use(l, 0), l_hi = use(l, 1), r_lo = use(r, 0), r_hi = use(r, 1), t = allocGP(), o = allocGP();
    const Mem slot = frame(slotFor(op)).mem;
    auto at = [&](int64_t offset) {
      Mem a = slot;
      a.disp += offset;
      return a;
    };
    e.inst(is_add ? ADDS : SUBS, true, t, l_lo, r_lo);
    e.inst(is_add ? ADCS : SBCS, true, o, l_hi, r_hi);
    store(t, i64, at(0));
    store(o, i64, at(8));
    setCC(o, overflow);
    return store(o, {1, 8, false}, at(16));
  }
  const PartTy ty = scalarTy(l);
  if (failed())
    return;
  const RegLock a = use(l), b = use(r);
  RegLock d = allocGP(), o = allocGP();
  if (ty.isNarrow()) {
    // Compute in 64 bits; it overflows if extending the result changes it.
    if (is_mul && ty.bits > 32)
      return fail("overflow intrinsic type");
    is_signed ? sext(a, ty) : zext(a, ty);
    is_signed ? sext(b, ty) : zext(b, ty);
    e.inst(is_mul ? MADD : is_add ? ADD : SUB, true, d, a, b, is_mul ? XZR : Reg(0));
    extend(X17, d, ty, is_signed);
    e.inst(SUBS, true, XZR, d, X17);
    setCC(o, {Cond::One, CC::NE});
  } else if (is_mul) {
    if (ty.bits == 32) {
      e.inst(is_signed ? SMADDL : UMADDL, true, d, a, b, XZR);
      extend(X17, d, i32, is_signed);
      e.inst(SUBS, true, XZR, d, X17);
    } else {
      e.inst(is_signed ? SMULH : UMULH, true, X17, a, b, 31);
      e.inst(MADD, true, d, a, b, XZR);
      // The high half has only copies of the sign of the low one.
      if (is_signed)
        e.word(0xeb80fc00 | d << 16 | X17 << 5 | XZR); // cmp x17, d, asr #63
      else
        e.instImm(SUBS, true, XZR, X17, 0);
    }
    setCC(o, {Cond::One, CC::NE});
  } else {
    e.inst(is_add ? ADDS : SUBS, ty.is64(), d, a, b);
    setCC(o, overflow);
  }
  define(op, std::move(d), false, 0);
  define(op, std::move(o), true, 1);
}

void AArch64DirectCodeGen::compileBitCount(OpId op, Intrinsic kind, OpId v) {
  const PartTy ty = scalarTy(v);
  if (failed())
    return;
  const bool is64 = ty.is64();
  const RegLock x = use(v);
  if (kind != Intrinsic::Cttz)
    zext(x, ty);
  RegLock d = allocGP(hint(op));
  if (kind == Intrinsic::Ctlz) {
    e.inst(CLZ, is64, d, x);
    if (ty.isNarrow())
      e.instImm(SUB, false, d, d, (is64 ? 64 : 32) - ty.bits);
  } else if (kind == Intrinsic::Cttz) {
    Reg from = x;
    // The count ends at the first bit above a narrow number.
    if (ty.isNarrow())
      e.instImm(ORR, is64, d, x, int64_t(uint64_t(1) << ty.bits)), from = d;
    e.inst(RBIT, is64, d, from);
    e.inst(CLZ, is64, d, d);
  } else {
    const RegLock t = alloc(true);
    move(t, x);
    e.inst(CNT, false, t, t);
    e.inst(ADDV, false, t, t);
    e.convert(FMOVtoGP, false, false, d, t);
  }
  define(op, std::move(d), true);
}

void AArch64DirectCodeGen::compileFunnelShift(OpId op, bool is_left, std::span<const OpId> args) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const OpId amount = args[2];
  const bool is_const = (*f)[amount].opc == Opcode::ConstInt;
  if (ty.isNarrow() && (args[0] != args[1] || !ty.hasExactSize()))
    return fail("funnel shift");
  const bool is64 = ty.is64();
  const unsigned bits = ty.bits;
  if (args[0] == args[1] || is_const) {
    // The two numbers side by side, shifted right.
    const RegLock hi = args[0] == args[1] ? RegLock() : use(args[0]);
    const RegLock lo = use(args[1]);
    RegLock count;
    if (!is_const)
      count = use(amount);
    RegLock d = allocGP(hint(op));
    Reg from = lo;
    if (ty.isNarrow()) {
      // Copies of the number fill 32 bits.
      extend(d, lo, ty, /*is_signed=*/false);
      for (unsigned n = bits; n != 32; n *= 2)
        e.shifted(ORR, false, d, d, d, n);
      from = d;
    }
    if (is_const) {
      const unsigned n = f->constBits(amount) % bits, right = is_left ? (bits - n) % bits : n;
      // A left shift by 0 gives the first operand.
      if (!right && is_left && args[0] != args[1])
        move(d, hi);
      else
        e.rotateRight(is64, d, args[0] == args[1] ? from : Reg(hi), from, right);
    } else {
      if (is_left)
        e.inst(SUB, false, X17, XZR, count);
      e.inst(RORV, is64, d, from, is_left ? X17 : Reg(count));
    }
    return define(op, std::move(d));
  }
  // The number that is shifted by the amount, and the one that fills up.
  const RegLock main = use(args[!is_left]), fill = use(args[is_left]), count = use(amount);
  RegLock d = allocGP(hint(op)), t = allocGP();
  if (is_left)
    e.bitfield(/*is_signed=*/false, is64, t, fill, 1, bits - 1);
  else
    e.shiftLeft(is64, t, fill, 1);
  e.inst(ORN, false, X17, XZR, count);
  e.inst(is_left ? LSRV : LSLV, is64, t, t, X17);
  e.inst(is_left ? LSLV : LSRV, is64, d, main, count);
  e.inst(ORR, is64, d, d, t);
  define(op, std::move(d), !is64);
}

// The classes are ranges of the bits of a number. In LLVM's mask they are
// signaling and quiet NaN, negative infinity, normal, subnormal and zero, then
// positive zero, subnormal, normal and infinity.
void AArch64DirectCodeGen::compileFPClass(OpId op, OpId v, unsigned mask) {
  const PartTy ty = scalarTy(v);
  if (failed())
    return;
  static constexpr uint8_t classes[] = {6, 7, 8, 9, 0, 1, 5, 4, 3, 2, 0, 1};
  const bool is64 = ty.size == 8;
  const unsigned mantissa = is64 ? 52 : 23;
  const uint64_t sign = uint64_t(1) << (ty.bits - 1), infinity = sign - (uint64_t(1) << mantissa);
  // The first number of each class; for negative numbers, plus sign.
  const uint64_t begin[] = {
      0, 1, uint64_t(1) << mantissa, infinity, infinity + 1, infinity + (uint64_t(1) << (mantissa - 1))};
  auto begin_of = [&](unsigned i) { return begin[i % 6] + (i >= 6 ? sign : 0); };
  RegLock x = allocGP(), result = allocGP(hint(op)), t = allocGP();
  e.convert(FMOVtoGP, is64, is64, x, use(v));
  e.moveImm(result, 0);
  for (unsigned i = 0; i != 12;) {
    if (!(mask >> classes[i] & 1)) {
      ++i;
      continue;
    }
    const uint64_t first = begin_of(i);
    while (i != 12 && mask >> classes[i] & 1)
      ++i;
    const uint64_t last = (i == 12 ? 2 * sign : begin_of(i)) - 1;
    // first <= x <= last
    e.instImm(SUB, is64, t, x, first);
    e.instImm(SUBS, is64, XZR, t, last - first);
    e.select(CSINC, false, result, result, XZR, uint8_t(CC::HI));
  }
  define(op, std::move(result), true);
}

void AArch64DirectCodeGen::compileCopySign(OpId op, std::span<const OpId> args) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const RegLock magnitude = allocGP(), sign = allocGP();
  move(magnitude, use(args[0]));
  move(sign, use(args[1]));
  const bool is64 = ty.size == 8;
  e.bitfield(/*is_signed=*/false, is64, sign, sign, ty.bits - 1, 1);
  // bfi magnitude, sign, #bits - 1, #1
  e.word(0x33000000 | (is64 ? 0x80400000 : 0) | 1 << 16 | sign << 5 | magnitude);
  RegLock r = alloc(true, hint(op));
  move(r, magnitude);
  define(op, std::move(r));
}

void AArch64DirectCodeGen::compileThreadLocalAddress(OpId op, OpId v) {
  if ((*f)[v].opc != Opcode::ConstSymbol || f->symbolOffset(v))
    return fail("thread-local address");
  const uint32_t symbol = (*f)[v].extra;
  if (m.symbols[symbol].tls == TLSModel::None)
    return fail("thread-local address");
  // The descriptor begins with a function that keeps the other registers.
  RegLock address = claim(X0), function = claim(X8);
  e.symbolPage(address, symbol, 0, Reloc::TlvPage21);
  e.access(Access::Load, address, 8, Mem{.base = address, .reloc = Reloc::TlvPageOff12, .symbol = symbol});
  e.access(Access::Load, function, 8, Mem{.base = address});
  has_calls = true;
  call(function, 0, false);
  define(op, std::move(address));
}

void AArch64DirectCodeGen::compileAtomicRMW(OpId op, AtomicOp kind, OpId v, PartTy ty, Reg address) {
  Inst inst;
  RegLock x;
  switch (kind) {
  case AtomicOp::Xchg:
    inst = SWPAL;
    break;
  case AtomicOp::Add:
    inst = LDADDAL;
    break;
  case AtomicOp::Sub:
    inst = LDADDAL;
    x = useMut(v);
    e.inst(SUB, true, x, XZR, x);
    break;
  case AtomicOp::And:
    // Clears the bits that are not in the operand.
    inst = LDCLRAL;
    x = useMut(v);
    e.inst(ORN, true, x, XZR, x);
    break;
  case AtomicOp::Or:
    inst = LDSETAL;
    break;
  case AtomicOp::Xor:
    inst = LDEORAL;
    break;
  case AtomicOp::Max:
    inst = LDSMAXAL;
    break;
  case AtomicOp::Min:
    inst = LDSMINAL;
    break;
  case AtomicOp::UMax:
    inst = LDUMAXAL;
    break;
  case AtomicOp::UMin:
    inst = LDUMINAL;
    break;
  default: {
    // Nand: casal puts the current value into its first register.
    x = use(v);
    RegLock old = allocGP(hint(op)), expected = allocGP();
    e.atomic(LDAR, ty.size, XZR, expected, address);
    const uint32_t loop = offset();
    e.inst(ORR, true, old, XZR, expected);
    e.inst(AND, true, X17, old, x);
    e.inst(ORN, true, X17, XZR, X17);
    e.atomic(CASAL, ty.size, expected, X17, address);
    e.inst(SUBS, true, XZR, expected, old);
    branches[jumpOn(uint8_t(CC::NE), BlockId::None)].target = loop;
    return define(op, std::move(old), true);
  }
  }
  if (x == NoReg)
    x = use(v);
  RegLock old = allocGP(hint(op));
  e.atomic(inst, ty.size, x, old, address);
  define(op, std::move(old), true);
}

void AArch64DirectCodeGen::compileAtomic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  if (call.kind == Intrinsic::Fence)
    return e.word(DMB_ISH);
  if (call.atomic.is_unaligned)
    return fail("atomic alignment");
  const bool is_store = call.kind == Intrinsic::AtomicStore;
  const OpId v = is_store ? args[0] : call.kind == Intrinsic::AtomicLoad ? op : args[1];
  const PartTy ty = scalarTy(v);
  if (failed())
    return;
  if (!std::has_single_bit(ty.size) || (!ty.is_fp && ty.bits % 8 && ty.bits != 1))
    return fail("atomic type");
  // Allocating registers may use x16, so these come before the address.
  RegLock x, next, old;
  if (is_store && ty.is_fp)
    x = allocGP(), move(x, use(v));
  else if (is_store)
    x = use(v), ty.bits == 1 ? zext(x, ty) : void();
  else if (call.kind == Intrinsic::CmpXchg)
    old = useMut(v), next = use(args[2]);
  const RegLock pointer = allocGP();
  lea(pointer, address(args[is_store]).mem);
  switch (call.kind) {
  case Intrinsic::AtomicLoad: {
    RegLock r = allocGP(hint(op));
    e.atomic(LDAR, ty.size, 0, r, pointer);
    if (!ty.is_fp)
      return define(op, std::move(r), true);
    RegLock d = alloc(true, hint(op));
    move(d, r);
    return define(op, std::move(d));
  }
  case Intrinsic::AtomicStore:
    return e.atomic(STLR, ty.size, 0, x, pointer);
  case Intrinsic::AtomicRMW:
    if (ty.is_fp || ty.bits % 8 || call.atomic.op == AtomicOp::Other)
      return fail("atomicrmw");
    return compileAtomicRMW(op, call.atomic.op, v, ty, pointer);
  default: {
    if (ty.is_fp || ty.bits % 8)
      return fail("cmpxchg");
    extend(X17, old, ty, /*is_signed=*/false);
    e.atomic(CASAL, ty.size, old, next, pointer);
    // What it loads is extended.
    e.inst(SUBS, ty.is64(), XZR, old, X17);
    RegLock ok = allocGP();
    setCC(ok, {Cond::One, CC::EQ});
    define(op, std::move(old), true, 0);
    return define(op, std::move(ok), true, 1);
  }
  }
}

uint64_t AArch64DirectCodeGen::asmClobbers(const InlineAsm &a) const {
  // The epilogue restores x30.
  return assignAArch64AsmRegisters(a).clobbered & ~(3ull << X16 | 1ull << X30);
}

void AArch64DirectCodeGen::compileInlineAsm(const CallInfo &call, std::span<const OpId> args) {
  if (call.assembly == ~0u)
    return fail("inline asm of LLVM");
  const InlineAsm &a = m.assembly[call.assembly];
  // Without text, it only keeps the compiler from moving code.
  if (a.text.empty())
    return;
  const std::vector<RegLock> held = claimForAsm(a);
  // The block is a frame object.
  if (std::string error = encodeInlineAsm(m, e, a, address(args[0]).mem); !error.empty())
    fail(("inline asm: " + error).c_str());
}

// `v` has 64 or 128 bits.
void AArch64DirectCodeGen::readVector(Reg r, OpId v) {
  if (typeOf(v).in_memory)
    load(r, v128, valueAddress(v).mem);
  else
    e.fp(FMOV, true, r, use(v), 0, 0);
}

void AArch64DirectCodeGen::defineVector(OpId op, RegLock r) {
  if (typeOf(op).in_memory)
    store(r, v128, frame(slotFor(op)).mem);
  else
    define(op, std::move(r));
}

void AArch64DirectCodeGen::compileNeon(OpId op, std::span<const OpId> args) {
  const uint64_t bits = f->constBits(args[0]);
  if (bits >> 34)
    return compileNeonTable(op, bits, args.subspan(1));
  const bool is_tied = bits >> 32 & 1;
  uint32_t word = bits;
  RegLock regs[3];
  for (size_t i = 1; i != args.size(); ++i) {
    regs[i - 1] = alloc(true);
    readVector(regs[i - 1], args[i]);
    if (i > is_tied)
      word |= (regs[i - 1] & 31) << (i == 1u + is_tied ? 5 : 16);
  }
  // The result takes the register of the first source.
  e.word(word | (regs[0] & 31));
  defineVector(op, std::move(regs[0]));
}

// See AArch64InstructionSelector::selectNeonTable().
void AArch64DirectCodeGen::compileNeonTable(OpId op, uint64_t word, std::span<const OpId> vectors) {
  const bool is_tied = word >> 32 & 1;
  RegLock table[4];
  for (uint32_t i = 0; i <= word >> 34; ++i) {
    table[i] = claim(Reg(V16 + i));
    readVector(table[i], vectors[i + is_tied]);
  }
  RegLock r = alloc(true);
  const RegLock index = alloc(true);
  if (is_tied)
    readVector(r, vectors[0]);
  readVector(index, vectors.back());
  e.word(uint32_t(word) | (index & 31) << 16 | (V16 & 31) << 5 | (r & 31));
  defineVector(op, std::move(r));
}

void AArch64DirectCodeGen::compileNeonAccess(OpId op, std::span<const OpId> args) {
  const uint64_t word = f->constBits(args[0]);
  RegLock regs[4];
  for (uint32_t i = 0; i != numNeonVectors(word); ++i) {
    regs[i] = claim(Reg(V16 + i));
    if (args.size() != 2)
      readVector(regs[i], args[2 + i]);
  }
  const RegLock pointer = allocGP();
  lea(pointer, address(args[1]).mem);
  e.word(uint32_t(word) | pointer << 5 | (V16 & 31));
  if (args.size() == 2)
    defineVector(op, std::move(regs[word >> 32]));
}

void AArch64DirectCodeGen::compileIntrinsic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  switch (call.kind) {
  case Intrinsic::Sqrt:
    return compileFP(op, FSQRT, args);
  case Intrinsic::Floor:
    return compileFP(op, FRINTM, args);
  case Intrinsic::Ceil:
    return compileFP(op, FRINTP, args);
  case Intrinsic::FTrunc:
    return compileFP(op, FRINTZ, args);
  case Intrinsic::RoundEven:
    return compileFP(op, FRINTN, args);
  case Intrinsic::Round:
    return compileFP(op, FRINTA, args);
  case Intrinsic::Rint:
    return compileFP(op, FRINTX, args);
  case Intrinsic::NearbyInt:
    return compileFP(op, FRINTI, args);
  case Intrinsic::FAbs:
    return compileFP(op, FABS, args);
  case Intrinsic::MinNum:
    return compileFP(op, FMINNM, args);
  case Intrinsic::MaxNum:
    return compileFP(op, FMAXNM, args);
  case Intrinsic::Fma:
  case Intrinsic::FMulAdd:
    return compileFP(op, FMADD, args);
  case Intrinsic::CopySign:
    return compileCopySign(op, args);
  case Intrinsic::IsFPClass:
    return compileFPClass(op, args[0], f->constBits(args[1]));
  case Intrinsic::PtrMask: {
    const RegLock p = use(args[0]);
    const std::optional<int64_t> imm = constantInt(args[1], true);
    RegLock mask;
    if (!imm)
      mask = use(args[1]);
    RegLock r = allocGP(hint(op));
    imm ? e.instImm(AND, true, r, p, *imm) : e.inst(AND, true, r, p, mask);
    return define(op, std::move(r));
  }
  case Intrinsic::SAddOverflow:
  case Intrinsic::UAddOverflow:
  case Intrinsic::SSubOverflow:
  case Intrinsic::USubOverflow:
  case Intrinsic::SMulOverflow:
  case Intrinsic::UMulOverflow:
    return compileOverflow(op, call.kind, args);
  case Intrinsic::Abs:
    return compileAbs(op, args[0]);
  case Intrinsic::Ctlz:
  case Intrinsic::Cttz:
  case Intrinsic::Ctpop:
    return compileBitCount(op, call.kind, args[0]);
  case Intrinsic::Bswap: {
    const PartTy ty = scalarTy(op);
    if (failed())
      return;
    const RegLock x = use(args[0]);
    RegLock r = allocGP(hint(op));
    e.inst(ty.bits == 32 ? REV32 : REV64, ty.bits != 32, r, x);
    if (ty.isNarrow())
      e.bitfield(/*is_signed=*/false, true, r, r, 64 - ty.bits, ty.bits);
    return define(op, std::move(r), true);
  }
  case Intrinsic::Fshl:
  case Intrinsic::Fshr:
    return compileFunnelShift(op, call.kind == Intrinsic::Fshl, args);
  case Intrinsic::Trap:
    return e.word(BRK | 1 << 5);
  case Intrinsic::DebugTrap:
    return e.word(BRK | 0xf000 << 5);
  case Intrinsic::Pause:
    return e.word(YIELD);
  case Intrinsic::ThreadLocalAddress:
    return compileThreadLocalAddress(op, args[0]);
  case Intrinsic::Prefetch: {
    if (!f->constBits(args[3]))
      return fail("instruction prefetch");
    const uint32_t locality = f->constBits(args[2]) & 3;
    const RegLock p = use(args[0]);
    // The nearest cache has number 0; without locality it is streamed.
    return e.word(0xf9800000 | p << 5 | uint32_t(f->constBits(args[1]) & 1) << 4 |
                  (locality ? (3 - locality) << 1 : 1));
  }
  case Intrinsic::VaStart: {
    // The variable arguments follow those with names.
    const RegLock t = allocGP();
    lea(t, frame(alignTo(sig.stack_size, 8) + 16).mem);
    return store(t, i64, address(args[0]).mem);
  }
  case Intrinsic::VaCopy:
    return copyMemory(address(args[0]), address(args[1]), 8);
  case Intrinsic::AtomicLoad:
  case Intrinsic::AtomicStore:
  case Intrinsic::AtomicRMW:
  case Intrinsic::CmpXchg:
  case Intrinsic::Fence:
    return compileAtomic(op, call, args);
  case Intrinsic::NeonInstruction:
    return compileNeon(op, args);
  case Intrinsic::NeonLoad:
  case Intrinsic::NeonStore:
    return compileNeonAccess(op, args);
  case Intrinsic::InlineAsm:
    return compileInlineAsm(call, args);
  default:
    return DirectCodeGen::compileIntrinsic(op, call, args);
  }
}
} // namespace lamvil
