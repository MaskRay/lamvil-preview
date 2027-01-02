//===- SelectOps.cpp - Instructions of the operations for -O2 -------------===//
#include "Target/AArch64/Select.h"

namespace lamvil {
using namespace a64;

static CC toCC(Pred p) {
  constexpr CC table[] = {CC::EQ, CC::NE, CC::HI, CC::HS, CC::LO, CC::LS, CC::GT, CC::GE, CC::LT, CC::LE};
  return table[unsigned(p)];
}

// Whether add, sub and cmp have the immediate `v` or its negation.
static bool isArithmeticImm(int64_t v) {
  const uint64_t n = v < 0 ? 0 - uint64_t(v) : v;
  return n < 4096 || (!(n & 0xfff) && n < 1 << 24);
}

// Whether ccmp or ccmn has it.
static bool isCompareImm(int64_t v) { return v >= -31 && v <= 31; }

static bool isLogicalImm(uint64_t v, bool is64) { return encodeLogicalImm(v, is64).has_value(); }

//===----------------------------------------------------------------------===//
// Conditions
//===----------------------------------------------------------------------===//

InstructionSelector::Cond AArch64InstructionSelector::compareInt(MReg r, int64_t v, bool is64, Pred p) {
  if (!is64)
    v = int32_t(v);
  // Negating the lowest number does not change it.
  if (isArithmeticImm(v))
    emit(wide(MOpcode::CMPWri, is64), {use(r), imm(v)});
  else
    emit(wide(MOpcode::CMPWrs, is64), {use(r), use(intConstant(v, is64)), imm(0)});
  return {Cond::One, toCC(p)};
}

InstructionSelector::Cond AArch64InstructionSelector::compareWide(OpId op) {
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
  const MReg l_lo = reg(l, 0), l_hi = reg(l, 1), r_lo = reg(r, 0), r_hi = reg(r, 1);
  if (p == Pred::EQ || p == Pred::NE) {
    emit(MOpcode::CMPXrs, {use(l_lo), use(r_lo), imm(0)});
    emit(MOpcode::CCMPXrr, {use(l_hi), use(r_hi), imm(int(CC::EQ)), imm(0)});
  } else {
    make(RegClass::GR64, MOpcode::SUBSXrr, {use(l_lo), use(r_lo)});
    make(RegClass::GR64, MOpcode::SBCSXrr, {use(l_hi), use(r_hi)});
  }
  return {Cond::One, toCC(p)};
}

// `pred` is neither always false nor always true.
InstructionSelector::Cond AArch64InstructionSelector::floatCondition(unsigned pred) {
  // By number of the predicate. An unordered result has C and V set.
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
  return {conditions[pred].combine, conditions[pred].cc, conditions[pred].cc2};
}

InstructionSelector::Cond AArch64InstructionSelector::compareFloat(OpId op) {
  const unsigned pred = (*f)[op].flags >> PredShift;
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  const PartTy ty = scalarTy(l);
  if (pred == FFalse || pred == FTrue || ty.size < 4 || ty.size > 8) {
    fail("fcmp");
    return {};
  }
  const bool is_double = ty.size == 8;
  if ((*f)[r].opc == Opcode::ConstFP && !(f->constBits(r) << (65 - ty.bits)))
    emit(at(MOpcode::FCMPSzero, is_double), {use(reg(l))});
  else
    emit(at(MOpcode::FCMPSrr, is_double), {use(reg(l)), use(reg(r))});
  return floatCondition(pred);
}

InstructionSelector::Cond AArch64InstructionSelector::compare(OpId op) {
  const Op &def = (*f)[op];
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (def.opc == Opcode::ICmp && isWide(l))
    return compareWide(op);
  const PartTy ty = scalarTy(l);
  if (failed())
    return {};
  if (def.opc == Opcode::FCmp)
    return compareFloat(op);
  Pred p = getPred(def);
  if (isConstant((*f)[l].opc) && !isConstant((*f)[r].opc))
    std::swap(l, r), p = swapPred(p);
  const bool is64 = ty.is64(), is_equality = p == Pred::EQ || p == Pred::NE;
  const unsigned bits = is64 ? 64 : 32;
  // Extending either way keeps equality.
  const bool is_signed = p >= Pred::SGT;
  if (std::optional<uint64_t> c = constInt(r)) {
    const bool is_less = p == Pred::SLT || p == Pred::SLE || p == Pred::ULT || p == Pred::ULE;
    const bool has_equal = p == Pred::SLE || p == Pred::SGT || p == Pred::ULE || p == Pred::UGT;
    // Below 0, or at least the lowest number without a sign: one bit says it.
    if (!is_equality && signExtend(*c + has_equal, ty.bits) == (is_signed ? 0 : INT64_MIN >> (64 - ty.bits))) {
      const bool is_set = is_less == is_signed;
      if (ty.bits == bits)
        return compareInt(reg(l), 0, is64, is_set ? Pred::SLT : Pred::SGE);
      emit(wide(MOpcode::TSTWri, is64), {use(reg(l)), imm(int64_t(1) << (ty.bits - 1))});
      return {Cond::One, is_set ? CC::NE : CC::EQ};
    }
    if (ty.bits == bits)
      l = incrementOf(l, p, *c);
    if (!*c && is_equality && !isRequested(l) && folds(l, Opcode::And, true)) {
      const OpId x = f->operand(l, 0), mask = f->operand(l, 1);
      if (std::optional<uint64_t> k = constInt(mask); k && isLogicalImm(*k, is64))
        emit(wide(MOpcode::TSTWri, is64), {use(reg(x)), imm(int64_t(*k))});
      else if (ty.bits == bits)
        emit(wide(MOpcode::TSTWrs, is64), {use(reg(x)), use(reg(mask)), imm(0)});
      else
        return compareInt(extend(l, false, bits), 0, is64, p);
      return {Cond::One, toCC(p)};
    }
    return compareInt(extend(l, is_signed, bits), is_signed ? signExtend(*c, ty.bits) : *c, is64, p);
  }
  // The compare can extend one of the two.
  for (const bool is_first : {false, true}) {
    const OpId v = is_first ? l : r;
    OpId from = v;
    unsigned kind = (4 * is_signed + (ty.bits == 16)) << 3;
    const bool matches = ty.bits == bits
                             ? (from = matchExtension(v, is64, kind)) != v
                             : (ty.bits == 8 || ty.bits == 16) && !foldsLoad(v) && (is_signed || !isZeroExtended(v));
    if (!matches)
      continue;
    const MReg a = extend(is_first ? r : l, is_signed, bits);
    emit(wide(MOpcode::CMPWrx, is64), {use(a), as(reg(from), false), imm(kind)});
    return {Cond::One, toCC(is_first ? swapPred(p) : p)};
  }
  const MReg a = extend(l, is_signed, bits);
  unsigned shift = 0;
  const OpId x = matchShift(r, ty, shift);
  const MReg b = x == r ? extend(r, is_signed, bits) : reg(x);
  emit(wide(MOpcode::CMPWrs, is64), {use(a), use(b), imm(shift)});
  return {Cond::One, toCC(p)};
}

std::optional<InstructionSelector::Cond> AArch64InstructionSelector::joinedCondition(OpId op) {
  // Flags for which each condition holds.
  static constexpr uint8_t satisfying[] = {4, 0, 2, 0, 8, 0, 1, 0, 2, 0, 0, 8, 0, 4};
  const Op &def = (*f)[op];
  if (def.opc != Opcode::Select && def.opc != Opcode::And && def.opc != Opcode::Or)
    return std::nullopt;
  OpId x = f->operand(op, 0), y = f->operand(op, 1);
  bool is_or = def.opc == Opcode::Or;
  if (def.opc == Opcode::Select) {
    const std::optional<uint64_t> t = constInt(y), e = constInt(f->operand(op, 2));
    is_or = t && *t;
    if (is_or)
      y = f->operand(op, 2);
    else if (!e || *e)
      return std::nullopt;
  }
  // 0 if `v` cannot be the conditional compare, 1 if it is worse as that: cmp and tst have more immediates.
  auto rank = [&](OpId v) {
    if (folds(v, Opcode::FCmp)) {
      const unsigned pred = (*f)[v].flags >> PredShift, size = scalarTy(f->operand(v, 0)).size;
      return pred != FFalse && pred != FTrue && pred != ONE && pred != UEQ && (size == 4 || size == 8) ? 2 : 0;
    }
    if (!folds(v, Opcode::ICmp) || isWide(f->operand(v, 0)))
      return 0;
    const std::optional<int64_t> c = constant(f->operand(v, 1), true);
    return c && (!isCompareImm(*c) || (!*c && folds(f->operand(v, 0), Opcode::And))) ? 1 : 2;
  };
  if (rank(x) > rank(y))
    std::swap(x, y);
  if (!rank(y))
    return std::nullopt;

  OpId l = f->operand(y, 0), r = f->operand(y, 1);
  const PartTy ty = scalarTy(l);
  const bool is_float = (*f)[y].opc == Opcode::FCmp, is64 = ty.is64();
  MReg a, b;
  std::optional<int64_t> c;
  CC cc;
  if (is_float) {
    a = reg(l), b = reg(r);
    cc = CC(floatCondition((*f)[y].flags >> PredShift).cc);
  } else {
    Pred p = getPred((*f)[y]);
    if (isConstant((*f)[l].opc) && !isConstant((*f)[r].opc))
      std::swap(l, r), p = swapPred(p);
    const bool is_signed = p >= Pred::SGT;
    a = extend(l, is_signed, is64 ? 64 : 32);
    c = constant(r, is_signed);
    if (c && !is64)
      c = int32_t(*c);
    if (!c || !isCompareImm(*c))
      c.reset(), b = extend(r, is_signed, is64 ? 64 : 32);
    cc = toCC(p);
  }
  Cond first = condition(x);
  if (first.combine != Cond::One) {
    const MReg bit = newReg(RegClass::GR32);
    setCC(bit, first);
    first = compareInt(bit, 0, false, Pred::NE);
  }
  // `y` counts if `x` does not decide.
  const int decides = satisfying[int(cc) ^ !is_or], undecided = first.cc ^ is_or;
  if (c)
    emit(wide(*c < 0 ? MOpcode::CCMNWri : MOpcode::CCMPWri, is64),
         {use(a), imm(undecided), imm(std::abs(*c) << 4 | decides)});
  else
    emit(is_float ? at(MOpcode::FCCMPSrr, is64) : wide(MOpcode::CCMPWrr, is64),
         {use(a), use(b), imm(undecided), imm(decides)});
  return Cond{Cond::One, cc};
}

InstructionSelector::Cond AArch64InstructionSelector::condition(OpId v) {
  bool is_only_use = true;
  const Part source = resolve(v, 0, &is_only_use);
  const bool is_shared = !is_only_use;
  auto test = [&] { return compareInt(reg(v), 0, false, Pred::NE); };
  if (is_shared && regOf(source.v, source.part))
    return test();
  // Others compute it, too, so it must not take over loads.
  num_shared += is_shared;
  Cond c;
  const OpId x = opOf(v);
  const Op &def = (*f)[x];
  const bool is_int = typeOf(x).isScalar();
  if ((def.opc == Opcode::ICmp || def.opc == Opcode::FCmp) && is_int) {
    c = compareForUser(x);
  } else if (def.opc == Opcode::Xor && is_int && constInt(f->operand(x, 1)) == 1) {
    c = invert(condition(f->operand(x, 0)));
  } else if (std::optional<Cond> joined = is_int ? joinedCondition(x) : std::nullopt) {
    c = *joined;
  } else if (def.opc == Opcode::Trunc && is_int) {
    emit(MOpcode::TSTWri, {as(lowBytes(f->operand(x, 0), 1), false), imm(1)});
    c = {Cond::One, CC::NE};
  } else if (std::optional<Cond> overflow = is_shared ? std::nullopt : overflowCondition(v)) {
    c = *overflow;
  } else {
    c = test();
  }
  num_shared -= is_shared;
  return c;
}

void AArch64InstructionSelector::setCC(MReg r, Cond c) {
  if (c.combine == Cond::One)
    return emit(MOpcode::CSETWr, {definition(r), imm(c.cc)});
  const MReg a = make(RegClass::GR32, MOpcode::CSETWr, {imm(c.cc)});
  const MReg b = make(RegClass::GR32, MOpcode::CSETWr, {imm(c.cc2)});
  emit(c.combine == Cond::And ? MOpcode::ANDWrs : MOpcode::ORRWrs, {definition(r), use(a), use(b), imm(0)});
}

void AArch64InstructionSelector::defineMask(OpId op, Cond c, bool is64) {
  if (c.combine == Cond::One)
    return emit(wide(MOpcode::CSETMWr, is64), {definition(result(op)), imm(c.cc)});
  const MReg bit = newReg(RegClass::GR32);
  setCC(bit, c);
  define(op, extend(bit, PartTy{1, 1, false}, /*is_signed=*/true, is64 ? 64 : 32));
}

InstructionSelector::Cond AArch64InstructionSelector::selectOverflow(OpId op) {
  const Intrinsic kind = m.calls[(*f)[op].extra].kind;
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  const bool is_signed =
      kind == Intrinsic::SAddOverflow || kind == Intrinsic::SSubOverflow || kind == Intrinsic::SMulOverflow;
  const bool is_add = kind == Intrinsic::SAddOverflow || kind == Intrinsic::UAddOverflow;
  const bool is_mul = kind == Intrinsic::SMulOverflow || kind == Intrinsic::UMulOverflow;
  const PartTy ty = scalarTy(l);
  if (failed())
    return {};
  const bool is64 = ty.is64();
  constexpr RegClass c = RegClass::GR64;
  auto define_low = [&](MReg x) {
    if (regOf(op))
      copy(result(op, 0), use(x, SubReg::Low32));
  };
  if (ty.isNarrow() || (is_mul && !is64)) {
    // Compute in 64 bits; it overflows if extending the result changes it.
    if (ty.bits > 32 || ty.bits == 1) {
      fail("overflow intrinsic type");
      return {};
    }
    const MReg a = extend(l, is_signed, 64), b = extend(r, is_signed, 64);
    const MReg x = is_mul ? make(c, MOpcode::MULXrr, {use(a), use(b)})
                          : arithmetic(is_add ? Opcode::Add : Opcode::Sub, a, b, true);
    define_low(x);
    if (is_signed)
      emit(MOpcode::CMPXrs, {use(x), use(extractBits(x, 0, ty.bits, true, true)), imm(0)});
    else
      emit(MOpcode::TSTXri, {use(x), imm(int64_t(~uint64_t(0) << ty.bits))});
    return {Cond::One, CC::NE};
  }
  if (is_mul) {
    const MReg a = reg(l), b = reg(r);
    const MReg high = make(c, is_signed ? MOpcode::SMULHrr : MOpcode::UMULHrr, {use(a), use(b)});
    const MReg x = result(op, 0);
    emit(MOpcode::MULXrr, {definition(x), use(a), use(b)});
    // The high half has only copies of the sign of the low one.
    if (is_signed)
      emit(MOpcode::CMPXrs, {use(high), use(x), imm(2 << 6 | 63)});
    else
      emit(MOpcode::CMPXri, {use(high), imm(0)});
    return {Cond::One, CC::NE};
  }
  const MReg x = result(op, 0);
  // Subtracting clears the carry if there is a borrow, also if it adds the
  // negation.
  std::optional<int64_t> k = constant(r, true);
  if (k && isArithmeticImm(*k) && *k)
    emit(wide(is_add ? MOpcode::ADDSWri : MOpcode::SUBSWri, is64), {definition(x), use(reg(l)), imm(*k)});
  else
    emit(wide(is_add ? MOpcode::ADDSWrr : MOpcode::SUBSWrr, is64), {definition(x), use(reg(l)), use(reg(r))});
  return {Cond::One, is_signed ? CC::VS : is_add ? CC::HS : CC::LO};
}

InstructionSelector::Cond AArch64InstructionSelector::testBit(uint64_t mask, MReg bit, bool is64) {
  const MReg bits = make(gpr(is64), wide(MOpcode::LSRVWrr, is64), {use(intConstant(mask, is64)), use(bit)});
  emit(MOpcode::TSTWri, {as(bits, false), imm(1)});
  return {Cond::One, CC::NE};
}

//===----------------------------------------------------------------------===//
// Integers
//===----------------------------------------------------------------------===//

MReg AArch64InstructionSelector::arithmetic(Opcode opc, MReg l, MReg r, bool is64) {
  return make(gpr(is64), wide(opc == Opcode::Add ? MOpcode::ADDWrs : MOpcode::SUBWrs, is64), {use(l), use(r), imm(0)});
}

MReg AArch64InstructionSelector::addConstant(MReg x, int64_t c, bool is64) {
  if (!is64)
    c = int32_t(c);
  if (!c)
    return x;
  const RegClass cls = gpr(is64);
  const MOpcode opc = wide(MOpcode::ADDWri, is64);
  if (isArithmeticImm(c))
    return make(cls, opc, {use(x), imm(c)});
  if (c > -(1 << 24) && c < 1 << 24) {
    const int64_t low = c % 4096;
    return make(cls, opc, {use(make(cls, opc, {use(x), imm(c - low)})), imm(low)});
  }
  return arithmetic(Opcode::Add, x, intConstant(c, is64), is64);
}

MReg AArch64InstructionSelector::extractBits(MReg x, unsigned lsb, unsigned width, bool is_signed, bool is64) {
  return make(gpr(is64), wide(is_signed ? MOpcode::SBFMWri : MOpcode::UBFMWri, is64),
              {as(x, is64), imm(lsb << 6 | (lsb + width - 1))});
}

MReg AArch64InstructionSelector::shift(Opcode opc, MReg x, unsigned n, bool is64) {
  return n ? extractBits(x, n, (is64 ? 64 : 32) - n, opc == Opcode::AShr, is64) : x;
}

MReg AArch64InstructionSelector::shiftLeft(MReg x, unsigned n, bool is64) {
  const unsigned bits = is64 ? 64 : 32;
  return n ? make(gpr(is64), wide(MOpcode::UBFMWri, is64), {use(x), imm((bits - n) << 6 | (bits - 1 - n))}) : x;
}

MReg AArch64InstructionSelector::maskBits(MReg x, uint64_t mask, bool is64) {
  if (!mask)
    return intConstant(0, is64);
  return make(gpr(is64), wide(MOpcode::ANDWri, is64), {use(x), imm(int64_t(mask))});
}

MReg AArch64InstructionSelector::signedRemainder(MReg x, unsigned n, bool is64) {
  const uint64_t mask = (uint64_t(1) << n) - 1;
  const MOpcode csneg = wide(MOpcode::CSNEGWr, is64);
  if (n == 1) {
    const MReg bit = maskBits(x, mask, is64);
    const Cond c = compareInt(x, 0, is64, Pred::SGE);
    return make(gpr(is64), csneg, {use(bit), use(bit), imm(c.cc)});
  }
  // Mask the absolute value and give it the sign of `x`.
  const MReg negated = make(gpr(is64), wide(MOpcode::NEGSWs, is64), {use(x), imm(0)});
  const MReg a = maskBits(x, mask, is64), b = maskBits(negated, mask, is64);
  return make(gpr(is64), csneg, {use(a), use(b), imm(int(CC::MI))});
}

MReg AArch64InstructionSelector::addProduct(MReg base, MReg x, int64_t by, bool is64) {
  if (!is64)
    by = int32_t(by);
  if (!by)
    return base == no_mreg ? intConstant(0, is64) : base;
  const RegClass c = gpr(is64);
  // Adds or subtracts y << n.
  auto add = [&](MReg to, MReg y, unsigned n, bool is_sub) {
    if (to == no_mreg)
      return is_sub ? make(c, wide(MOpcode::NEGWs, is64), {use(y), imm(n)}) : shiftLeft(y, n, is64);
    return make(c, wide(is_sub ? MOpcode::SUBWrs : MOpcode::ADDWrs, is64), {use(to), use(y), imm(n)});
  };
  const bool is_negative = by < 0;
  const unsigned n = std::countr_zero(uint64_t(by));
  const uint64_t magnitude = is_negative ? 0 - uint64_t(by) : by, odd = magnitude >> n;
  if (odd == 1)
    return add(base, x, n, is_negative);
  if (std::has_single_bit(odd - 1))
    return add(base, add(x, x, std::countr_zero(odd - 1), false), n, is_negative);
  if (std::has_single_bit(odd + 1)) {
    const unsigned high = n + std::countr_zero(odd + 1);
    return add(add(base, x, is_negative ? n : high, false), x, is_negative ? high : n, true);
  }
  if (base == no_mreg)
    return make(c, wide(MOpcode::MULWrr, is64), {use(x), use(intConstant(by, is64))});
  return make(c, wide(is_negative ? MOpcode::MSUBWrrr : MOpcode::MADDWrrr, is64),
              {use(x), use(intConstant(magnitude, is64)), use(base)});
}

MReg AArch64InstructionSelector::mulWide(MReg x, uint32_t by, bool is_signed) {
  if (is_signed && by >> 31)
    return make(RegClass::GR64, MOpcode::MULXrr, {use(extractBits(x, 0, 32, true, true)), use(intConstant(by, true))});
  return make(RegClass::GR64, is_signed ? MOpcode::SMULLrr : MOpcode::UMULLrr, {use(x), use(intConstant(by, false))});
}

MReg AArch64InstructionSelector::mulHigh(MReg x, uint64_t by, bool is_signed) {
  return make(RegClass::GR64, is_signed ? MOpcode::SMULHrr : MOpcode::UMULHrr, {use(x), use(intConstant(by, true))});
}

void AArch64InstructionSelector::selectDivisionBy(OpId op, OpId divisor, PartTy ty, bool is_signed, bool is_rem) {
  const bool is64 = ty.is64();
  const unsigned bits = is64 ? 64 : 32;
  const MReg x = extend(f->operand(op, 0), is_signed, bits), d = extend(divisor, is_signed, bits);
  const MReg quotient = is_rem ? newReg(gpr(is64)) : result(op);
  emit(wide(is_signed ? MOpcode::SDIVWrr : MOpcode::UDIVWrr, is64), {definition(quotient), use(x), use(d)});
  if (is_rem && regOf(op, 1))
    copy(result(op, 1), use(quotient));
  if (is_rem || regOf(op, 1))
    emit(wide(MOpcode::MSUBWrrr, is64), {definition(result(op, !is_rem)), use(quotient), use(d), use(x)});
}

bool AArch64InstructionSelector::folds(OpId v, Opcode opc, bool repeats) const {
  const Op &def = (*f)[v];
  return def.opc == opc && f->hasOneUse(v) && def.block == (*f)[root].block && (repeats || !num_shared);
}

OpId AArch64InstructionSelector::matchShift(OpId v, PartTy ty, unsigned &kind_and_count) {
  static constexpr Opcode kinds[] = {Opcode::Shl, Opcode::LShr, Opcode::AShr};
  for (unsigned i = 0; i != 3; ++i) {
    // The bits above a narrow number are not known.
    if (!folds(v, kinds[i]) || (i && ty.isNarrow()))
      continue;
    std::optional<uint64_t> n = constInt(f->operand(v, 1));
    if (!n || *n >= ty.bits)
      break;
    kind_and_count = i << 6 | unsigned(*n);
    return f->operand(v, 0);
  }
  return v;
}

OpId AArch64InstructionSelector::matchShiftOrRotation(OpId v, PartTy ty, unsigned &kind_and_count) {
  if (folds(v, Opcode::Or) && !ty.isNarrow())
    if (const Rotation r = matchRotation(v, ty.bits); r.value != OpId::None)
      if (const std::optional<uint64_t> n = constInt(r.count)) {
        kind_and_count = 3 << 6 | unsigned((r.is_left ? ty.bits - *n : *n) % ty.bits);
        return r.value;
      }
  return matchShift(v, ty, kind_and_count);
}

OpId AArch64InstructionSelector::matchExtension(OpId v, bool is64, unsigned &kind_and_count) {
  unsigned n = 0;
  OpId x = v;
  if (folds(x, Opcode::Shl))
    if (std::optional<uint64_t> c = constInt(f->operand(x, 1)); c && *c <= 4)
      n = *c, x = f->operand(x, 0);
  const bool is_signed = folds(x, Opcode::SExt), is_mask = folds(x, Opcode::And);
  if (!is_signed && !is_mask && !folds(x, Opcode::ZExt))
    return v;
  const OpId from = f->operand(x, 0);
  unsigned bits;
  if (is_mask) {
    const std::optional<uint64_t> mask = constInt(f->operand(x, 1));
    if (!mask || *mask & (*mask + 1))
      return v;
    bits = std::popcount(*mask);
  } else {
    const PartTy ty = typeOf(from).parts[0];
    if (!typeOf(from).isScalar() || ty.is_fp || foldsLoad(from) || (!is_signed && ty.bits < 32 && isZeroExtended(from)))
      return v;
    bits = ty.bits;
  }
  if (bits != 8 && bits != 16 && (bits != 32 || !is64))
    return v;
  kind_and_count = (4 * is_signed + log2Of(bits / 8)) << 3 | n;
  return from;
}

bool AArch64InstructionSelector::matchWideningMul(OpId mul, bool &is_signed, OpId &a, OpId &b) {
  if (typeOf(mul).parts[0].bits != 64)
    return false;
  const OpId l = f->operand(mul, 0), r = f->operand(mul, 1);
  const Opcode opc = (*f)[l].opc;
  if ((opc != Opcode::SExt && opc != Opcode::ZExt) || (*f)[r].opc != opc)
    return false;
  a = f->operand(l, 0), b = f->operand(r, 0), is_signed = opc == Opcode::SExt;
  for (OpId x : {a, b})
    if (!typeOf(x).isScalar() || typeOf(x).parts[0].bits > 32 || typeOf(x).parts[0].is_fp)
      return false;
  return true;
}

void AArch64InstructionSelector::increment(OpId op, MReg x, OpId cond, bool value, bool is64) {
  const Cond c = condition(cond);
  if (c.combine == Cond::One)
    return emit(wide(MOpcode::CSINCWr, is64), {definition(result(op)), use(x), use(x), imm(c.cc ^ value)});
  const MReg bit = newReg(RegClass::GR32);
  setCC(bit, value ? c : invert(c));
  define(op, arithmetic(Opcode::Add, x, is64 ? zeroExtend32(bit) : bit, is64));
}

void AArch64InstructionSelector::selectSum(OpId op, PartTy ty) {
  const bool is64 = ty.is64(), is_sub = (*f)[op].opc == Opcode::Sub;
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (std::optional<int64_t> c = constant(r, true))
    return define(op, addConstant(reg(l), is_sub ? int64_t(0 - uint64_t(*c)) : *c, is64));
  unsigned count = 0;
  if (is_sub && constInt(l) == 0) {
    const OpId x = matchShift(r, ty, count);
    return emit(wide(MOpcode::NEGWs, is64), {definition(result(op)), use(reg(x)), imm(count)});
  }
  if (!is_sub && folds(l, Opcode::Mul))
    std::swap(l, r);
  if (folds(r, Opcode::Mul)) {
    if (std::optional<int64_t> c = constant(f->operand(r, 1), true))
      return define(op, addProduct(reg(l), reg(f->operand(r, 0)), is_sub ? int64_t(0 - uint64_t(*c)) : *c, is64));
    bool is_signed;
    OpId a, b;
    if (!is_sub && matchWideningMul(r, is_signed, a, b))
      return emit(is_signed ? MOpcode::SMADDLrrr : MOpcode::UMADDLrrr,
                  {definition(result(op)), use(extend(a, is_signed, 32)), use(extend(b, is_signed, 32)), use(reg(l))});
    return emit(wide(is_sub ? MOpcode::MSUBWrrr : MOpcode::MADDWrrr, is64),
                {definition(result(op)), use(reg(f->operand(r, 0))), use(reg(f->operand(r, 1))), use(reg(l))});
  }
  // The second operand is the one that can be shifted or extended.
  for (bool swaps : {false, true}) {
    if (swaps && is_sub)
      break;
    const OpId a = swaps ? r : l, b = swaps ? l : r;
    if (!is_sub && folds(b, Opcode::ZExt))
      if (const OpId c = f->operand(b, 0); (folds(c, Opcode::ICmp) || folds(c, Opcode::FCmp)) && !isRequested(c))
        return increment(op, reg(a), c, true, is64);
    if (const OpId x = matchExtension(b, is64, count); x != b)
      return emit(wide(is_sub ? MOpcode::SUBWrx : MOpcode::ADDWrx, is64),
                  {definition(result(op)), use(reg(a)), as(reg(x), false), imm(count)});
    if (const OpId x = matchShift(b, ty, count); x != b)
      return emit(wide(is_sub ? MOpcode::SUBWrs : MOpcode::ADDWrs, is64),
                  {definition(result(op)), use(reg(a)), use(reg(x)), imm(count)});
  }
  emit(wide(is_sub ? MOpcode::SUBWrs : MOpcode::ADDWrs, is64),
       {definition(result(op)), use(reg(l)), use(reg(r)), imm(0)});
}

void AArch64InstructionSelector::selectLogic(OpId op, PartTy ty) {
  const bool is64 = ty.is64();
  // A sum of two i1 is a difference of bits, and their product has both.
  const Opcode opc = (*f)[op].opc == Opcode::Mul                                  ? Opcode::And
                     : (*f)[op].opc == Opcode::Add || (*f)[op].opc == Opcode::Sub ? Opcode::Xor
                                                                                  : (*f)[op].opc;
  if (ty.bits == 1)
    if (std::optional<Cond> c = joinedCondition(op))
      return setCC(result(op), *c);
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  const MOpcode with_imm = opc == Opcode::And ? MOpcode::ANDWri : opc == Opcode::Or ? MOpcode::ORRWri : MOpcode::EORWri;
  const MOpcode shifted = opc == Opcode::And ? MOpcode::ANDWrs : opc == Opcode::Or ? MOpcode::ORRWrs : MOpcode::EORWrs;
  // With the second operand inverted.
  const MOpcode inverted = opc == Opcode::And ? MOpcode::BICWrs : opc == Opcode::Or ? MOpcode::ORNWrs : MOpcode::EONWrs;
  const bool is_whole = ty.bits == 32 || ty.bits == 64;
  unsigned count = 0;
  if (std::optional<uint64_t> c = constInt(r)) {
    // A narrow result stays zero-extended if the operand is.
    if (opc == Opcode::And && !(*c & (*c + 1)) && folds(l, Opcode::LShr))
      if (std::optional<uint64_t> n = constInt(f->operand(l, 1)); n && *n < ty.bits) {
        const unsigned width = std::min<unsigned>(std::popcount(*c), ty.bits - *n);
        return width ? define(op, extractBits(reg(f->operand(l, 0)), *n, width, false, is64))
                     : define(op, intConstant(0, is64));
      }
    if (is_whole && opc == Opcode::Xor && *c == ~uint64_t(0) >> (64 - ty.bits)) {
      const OpId x = matchShiftOrRotation(l, ty, count);
      return emit(wide(MOpcode::MVNWs, is64), {definition(result(op)), use(reg(x)), imm(count)});
    }
    if (isLogicalImm(*c, is64))
      return emit(wide(with_imm, is64), {definition(result(op)), use(reg(l)), imm(int64_t(*c))});
  }
  if (is_whole) {
    if (opc == Opcode::Or)
      if (const Rotation x = matchRotation(op, ty.bits); x.value != OpId::None) {
        const OpId args[] = {x.value, x.value, x.count};
        return selectFunnelShift(op, x.is_left, args);
      }
    auto is_not = [&](OpId v) {
      return folds(v, Opcode::Xor) && constant(f->operand(v, 1), true) == -1 && !isConstant((*f)[f->operand(v, 0)].opc);
    };
    if (is_not(l))
      std::swap(l, r);
    if (is_not(r)) {
      const OpId x = matchShiftOrRotation(f->operand(r, 0), ty, count);
      return emit(wide(inverted, is64), {definition(result(op)), use(reg(l)), use(reg(x)), imm(count)});
    }
    if (matchShiftOrRotation(l, ty, count) != l)
      std::swap(l, r);
  }
  const OpId x = is_whole ? matchShiftOrRotation(r, ty, count) : r;
  emit(wide(shifted, is64), {definition(result(op)), use(reg(l)), use(reg(x)), imm(x == r ? 0 : count)});
}

void AArch64InstructionSelector::selectShift(OpId op, PartTy ty) {
  const Opcode opc = (*f)[op].opc;
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  const bool is64 = ty.is64(), is_signed = opc == Opcode::AShr;
  const unsigned bits = is64 ? 64 : 32;
  // An i1 can only be shifted by 0.
  if (ty.bits == 1)
    return copy(result(op), use(reg(l)));
  if (std::optional<uint64_t> c = constInt(r)) {
    // Shifting by more is poison.
    const unsigned n = *c < ty.bits ? *c : 0;
    // The bits that a mask leaves.
    unsigned width = 0;
    OpId from = OpId::None;
    if (!is_signed && folds(l, Opcode::And))
      if (std::optional<uint64_t> k = constInt(f->operand(l, 1)); k && *k && !(*k & (*k + 1)))
        width = std::popcount(*k), from = f->operand(l, 0);
    if (opc != Opcode::Shl)
      return define(op, width > n ? extractBits(reg(from), n, width - n, false, is64)
                                  : extractBits(reg(l), n, ty.bits - n, is_signed, is64));
    if (!n)
      return copy(result(op), use(reg(l)));
    // Bits that move to the left with zeros on both sides.
    const bool extends = folds(l, Opcode::SExt) || folds(l, Opcode::ZExt);
    if (extends && typeOf(f->operand(l, 0)).isScalar() && !foldsLoad(f->operand(l, 0)))
      width = typeOf(f->operand(l, 0)).parts[0].bits, from = f->operand(l, 0);
    if (width > 1 && width + n <= bits)
      return emit(wide((*f)[l].opc == Opcode::SExt ? MOpcode::SBFMWri : MOpcode::UBFMWri, is64),
                  {definition(result(op)), as(reg(from), is64), imm((bits - n) << 6 | (width - 1))});
    return define(op, shiftLeft(reg(l), n, is64));
  }
  const MReg x = opc == Opcode::Shl ? reg(l) : extend(l, is_signed, bits);
  const OpId n = skipCountMask(r, ty.bits);
  // The instruction ignores the bits above the lowest five or six.
  const MReg count = scalarTy(n).bits < 6 ? extend(n, false, 32) : reg(n);
  emit(wide(opc == Opcode::Shl ? MOpcode::LSLVWrr
            : is_signed        ? MOpcode::ASRVWrr
                               : MOpcode::LSRVWrr,
            is64),
       {definition(result(op)), use(x), as(count, is64)});
}

void AArch64InstructionSelector::selectMul(OpId op, PartTy ty) {
  const bool is64 = ty.is64();
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (std::optional<int64_t> c = constant(r, true))
    return define(op, multiply(reg(l), *c, is64));
  bool is_signed;
  OpId a, b;
  if (matchWideningMul(op, is_signed, a, b))
    return emit(is_signed ? MOpcode::SMULLrr : MOpcode::UMULLrr,
                {definition(result(op)), use(extend(a, is_signed, 32)), use(extend(b, is_signed, 32))});
  emit(wide(MOpcode::MULWrr, is64), {definition(result(op)), use(reg(l)), use(reg(r))});
}

void AArch64InstructionSelector::selectBinary(OpId op) {
  if (isWide(op))
    return selectWide(op);
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  if (ty.is_fp)
    return selectFloat(op, ty);
  switch ((*f)[op].opc) {
  case Opcode::Add:
  case Opcode::Sub:
    return ty.bits == 1 ? selectLogic(op, ty) : selectSum(op, ty);
  case Opcode::Mul:
    return ty.bits == 1 ? selectLogic(op, ty) : selectMul(op, ty);
  case Opcode::And:
  case Opcode::Or:
  case Opcode::Xor:
    return selectLogic(op, ty);
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr:
    return selectShift(op, ty);
  default:
    return ty.bits == 1 ? fail("division of i1") : selectDivision(op, ty);
  }
}

// Integers of 128 bits.
void AArch64InstructionSelector::selectWide(OpId op) {
  const Op &def = (*f)[op];
  const OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(op).in_memory || typeOf(op).parts[1].bits != 64)
    return failType("arithmetic on a", def.type);
  auto pair = [&](MOpcode lo, MOpcode hi, bool has_shift) {
    for (unsigned p = 0; p != 2; ++p) {
      const MReg a = reg(l, p), b = reg(r, p), to = result(op, p);
      has_shift ? emit(p ? hi : lo, {definition(to), use(a), use(b), imm(0)})
                : emit(p ? hi : lo, {definition(to), use(a), use(b)});
    }
  };
  switch (def.opc) {
  case Opcode::Add:
    return pair(MOpcode::ADDSXrr, MOpcode::ADCSXrr, false);
  case Opcode::Sub:
    return pair(MOpcode::SUBSXrr, MOpcode::SBCSXrr, false);
  case Opcode::And:
    return pair(MOpcode::ANDXrs, MOpcode::ANDXrs, true);
  case Opcode::Or:
    return pair(MOpcode::ORRXrs, MOpcode::ORRXrs, true);
  case Opcode::Xor:
    return pair(MOpcode::EORXrs, MOpcode::EORXrs, true);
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
    return selectWideShift(op);
  case Opcode::Mul: {
    // The low halves give a 128-bit product; the cross products add to its high
    // half.
    constexpr RegClass c = RegClass::GR64;
    const MReg l_lo = reg(l, 0), r_lo = reg(r, 0);
    MReg hi = make(c, MOpcode::UMULHrr, {use(l_lo), use(r_lo)});
    hi = make(c, MOpcode::MADDXrrr, {use(l_lo), use(reg(r, 1)), use(hi)});
    hi = make(c, MOpcode::MADDXrrr, {use(reg(l, 1)), use(r_lo), use(hi)});
    define(op, hi, 1);
    return emit(MOpcode::MULXrr, {definition(result(op, 0)), use(l_lo), use(r_lo)});
  }
  default:
    return fail("i128 operator");
  }
}

void AArch64InstructionSelector::selectWideShift(OpId op) {
  constexpr RegClass c = RegClass::GR64;
  const Opcode opc = (*f)[op].opc;
  // Bits move from the half `from` to the half `to`.
  const bool is_left = opc == Opcode::Shl;
  const unsigned from_part = !is_left;
  const OpId l = f->operand(op, 0);
  const MReg from = reg(l, from_part), to = reg(l, !from_part);
  auto fill = [&] { return opc == Opcode::AShr ? shift(opc, from, 63, true) : intConstant(0, true); };
  auto shift_by = [&](unsigned n) { return is_left ? shiftLeft(from, n, true) : shift(opc, from, n, true); };
  if (std::optional<uint64_t> k = lowConstInt(f->operand(op, 1))) {
    const unsigned n = *k & 127;
    if (n >= 64) {
      define(op, shift_by(n - 64), !from_part);
      return define(op, fill(), from_part);
    }
    if (!n)
      return copy(result(op, from_part), use(from)), copy(result(op, !from_part), use(to));
    const MReg near = is_left ? make(c, MOpcode::EXTRXrri, {use(to), use(from), imm(64 - n)})
                              : make(c, MOpcode::EXTRXrri, {use(from), use(to), imm(n)});
    define(op, near, !from_part);
    return define(op, shift_by(n), from_part);
  }
  const MReg count = as(reg(f->operand(op, 1)), true).index;
  // The bits that cross, shifted by 1 and then by 63 - count.
  const MReg one = is_left ? shift(Opcode::LShr, from, 1, true) : shiftLeft(from, 1, true);
  const MReg rest = make(c, MOpcode::MVNXs, {use(count), imm(0)});
  const MReg crossing = make(c, is_left ? MOpcode::LSRVXrr : MOpcode::LSLVXrr, {use(one), use(rest)});
  const MReg kept = make(c, is_left ? MOpcode::LSLVXrr : MOpcode::LSRVXrr, {use(to), use(count)});
  const MReg near = make(c, MOpcode::ORRXrs, {use(crossing), use(kept), imm(0)});
  const MReg far = make(c,
                        is_left               ? MOpcode::LSLVXrr
                        : opc == Opcode::LShr ? MOpcode::LSRVXrr
                                              : MOpcode::ASRVXrr,
                        {use(from), use(count)});
  const MReg filled = fill();
  // From 64 on, all bits come from the other half.
  emit(MOpcode::TSTXri, {use(count), imm(64)});
  emit(MOpcode::CSELXr, {definition(result(op, !from_part)), use(far), use(near), imm(int(CC::NE))});
  emit(MOpcode::CSELXr, {definition(result(op, from_part)), use(filled), use(far), imm(int(CC::NE))});
}

//===----------------------------------------------------------------------===//
// Floating-point numbers
//===----------------------------------------------------------------------===//

void AArch64InstructionSelector::selectFloat(OpId op, PartTy ty) {
  MOpcode opc;
  switch ((*f)[op].opc) {
  case Opcode::FAdd:
    opc = MOpcode::FADDSrr;
    break;
  case Opcode::FSub:
    opc = MOpcode::FSUBSrr;
    break;
  case Opcode::FMul:
    opc = MOpcode::FMULSrr;
    break;
  case Opcode::FDiv:
    opc = MOpcode::FDIVSrr;
    break;
  case Opcode::FRem:
    return callMath("fmod", f->operands(op), op);
  default:
    return fail("binary operator");
  }
  if (ty.size < 4 || ty.size > 8)
    return fail("_Float16");
  emit(at(opc, ty.size == 8), {definition(result(op)), use(reg(f->operand(op, 0))), use(reg(f->operand(op, 1)))});
}

// a * b + c, where negations are parts of the instruction.
void AArch64InstructionSelector::selectFMA(OpId op, OpId a, OpId b, OpId c) {
  const bool is_vector = isVector128(op);
  const PartTy ty = is_vector ? PartTy{} : scalarTy(op);
  if (failed())
    return;
  bool negates_product = false;
  for (OpId *x : {&a, &b})
    if (folds(*x, Opcode::FNeg))
      *x = f->operand(*x, 0), negates_product = !negates_product;
  if (is_vector) {
    if (selectByLane(op, negates_product ? 0x4f805000 : 0x4f801000, c, a, b))
      return;
    const uint32_t word = (negates_product ? 0x4ea0cc00 : 0x4e20cc00) | uint32_t(elementSize(op) == 8) << 22;
    return emit(MOpcode::NEONtvv, {definition(result(op)), use(reg(c)), use(reg(a)), use(reg(b)), imm(word)});
  }
  const bool negates_sum = !negates_product && folds(c, Opcode::FNeg);
  if (negates_sum)
    c = f->operand(c, 0);
  emit(at(negates_product ? MOpcode::FMSUBSrrr
          : negates_sum   ? MOpcode::FNMSUBSrrr
                          : MOpcode::FMADDSrrr,
          ty.size == 8),
       {definition(result(op)), use(reg(a)), use(reg(b)), use(reg(c))});
}

void AArch64InstructionSelector::selectCopySign(OpId op, std::span<const OpId> args) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const bool is64 = ty.size == 8;
  const uint64_t sign = uint64_t(1) << (ty.bits - 1);
  auto bits_of = [&](OpId v, uint64_t mask) {
    return maskBits(make(gpr(is64), is64 ? MOpcode::FMOVDXr : MOpcode::FMOVSWr, {use(reg(v))}), mask, is64);
  };
  const MReg magnitude = bits_of(args[0], sign - 1), sign_bit = bits_of(args[1], sign);
  const MReg sum = make(gpr(is64), wide(MOpcode::ORRWrs, is64), {use(magnitude), use(sign_bit), imm(0)});
  emit(is64 ? MOpcode::FMOVXDr : MOpcode::FMOVWSr, {definition(result(op)), use(sum)});
}

// The classes are ranges of the bits of a number. In LLVM's mask they are
// signaling and quiet NaN, negative infinity, normal, subnormal and zero, then
// positive zero, subnormal, normal and infinity.
void AArch64InstructionSelector::selectFPClass(OpId op, OpId v, unsigned mask) {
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
  const MReg x = make(gpr(is64), is64 ? MOpcode::FMOVDXr : MOpcode::FMOVSWr, {use(reg(v))});
  MReg any = no_mreg;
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
    const Cond c = compareInt(subtractInt(x, first, is64), last - first, is64, Pred::ULE);
    const MReg in_range = newReg(RegClass::GR32);
    setCC(in_range, c);
    any = any == no_mreg ? in_range : make(RegClass::GR32, MOpcode::ORRWrs, {use(any), use(in_range), imm(0)});
  }
  define(op, any == no_mreg ? intConstant(0, false) : any);
}

void AArch64InstructionSelector::selectCast(OpId op) {
  const Op &def = (*f)[op];
  const OpId src = f->operand(op, 0);
  const ValueTy from_ty = typeOf(src), to_ty = typeOf(op);
  const bool is_fp_cast = def.opc >= Opcode::FPToUI && def.opc <= Opcode::FPExt;
  if (isWide(src) || isWide(op)) {
    if (from_ty.in_memory || to_ty.in_memory)
      return failType("cast of a", isWide(src) ? (*f)[src].type : def.type);
    if (is_fp_cast) {
      const bool is_double = (isWide(src) ? to_ty : from_ty).parts[0].size == 8;
      return callLibrary(def.opc == Opcode::SIToFP   ? is_double ? "__floattidf" : "__floattisf"
                         : def.opc == Opcode::UIToFP ? is_double ? "__floatuntidf" : "__floatuntisf"
                         : def.opc == Opcode::FPToSI ? is_double ? "__fixdfti" : "__fixsfti"
                         : is_double                 ? "__fixunsdfti"
                                                     : "__fixunssfti",
                         f->operands(op), op, def.type);
    }
    if (isWide(src)) {
      if (def.opc != Opcode::Trunc || isWide(op))
        return failType("cast of a", (*f)[src].type);
      const PartTy to = scalarTy(op);
      if (failed())
        return;
      if (to.bits == 1)
        return emit(MOpcode::ANDWri, {definition(result(op)), as(reg(src), false), imm(1)});
      return copy(result(op), as(reg(src), to.is64()));
    }
    const bool is_signed = def.opc == Opcode::SExt;
    const MReg lo = extend(src, is_signed, 64);
    copy(result(op, 0), use(lo));
    return define(op, is_signed ? shift(Opcode::AShr, lo, 63, true) : intConstant(0, true), 1);
  }
  // A vector of 64 bits is in a register like a double.
  const bool is_bit_cast = def.opc == Opcode::BitCast && from_ty.isScalar() && to_ty.isScalar();
  const PartTy from = is_bit_cast ? from_ty.parts[0] : scalarTy(src), to = is_bit_cast ? to_ty.parts[0] : scalarTy(op);
  if (failed())
    return;
  if ((from.is_fp && from.size != 4 && from.size != 8) || (to.is_fp && to.size != 4 && to.size != 8))
    return fail("_Float16");
  const bool from_double = from.size == 8, to_double = to.size == 8;
  switch (def.opc) {
  case Opcode::SIToFP:
  case Opcode::UIToFP: {
    const bool is_signed = def.opc == Opcode::SIToFP;
    const MReg x = extend(src, is_signed, from.is64() ? 64 : 32);
    return emit(at(is_signed ? MOpcode::SCVTFWS : MOpcode::UCVTFWS, from.is64() + 2 * to_double),
                {definition(result(op)), use(x)});
  }
  case Opcode::FPToSI:
  case Opcode::FPToUI:
    return emit(at(def.opc == Opcode::FPToSI ? MOpcode::FCVTZSSW : MOpcode::FCVTZUSW, to.is64() + 2 * from_double),
                {definition(result(op)), use(reg(src))});
  case Opcode::FPExt:
    return emit(MOpcode::FCVTDSr, {definition(result(op)), use(reg(src))});
  case Opcode::FPTrunc:
    return emit(MOpcode::FCVTSDr, {definition(result(op)), use(reg(src))});
  case Opcode::BitCast: {
    if (from.bits != to.bits)
      return fail("bitcast");
    if (foldsLoad(src))
      return load(result(op), to, loadMem(src));
    if (from.is_fp == to.is_fp)
      return copy(result(op), use(reg(src)));
    const MOpcode opc = to.is_fp    ? to_double ? MOpcode::FMOVXDr : MOpcode::FMOVWSr
                        : to_double ? MOpcode::FMOVDXr
                                    : MOpcode::FMOVSWr;
    return emit(opc, {definition(result(op)), use(reg(src))});
  }
  case Opcode::Trunc:
  case Opcode::PtrToInt:
  case Opcode::PtrToAddr:
  case Opcode::IntToPtr:
    if (to.bits <= from.bits) {
      // An i1 has the upper bits of its register clear, an i8 need not, not even in a trunc nuw.
      if (to.bits == 1 && from.bits != 1 && !(def.flags & NUW && (foldsLoad(src) || isZeroExtended(src))))
        return emit(MOpcode::ANDWri, {definition(result(op)), as(lowBytes(src, 1), false), imm(1)});
      if (foldsLoad(src) && (to.hasExactSize() || to.bits == 1))
        return load(result(op), to, offsetMem(loadMem(src), 0, to.size));
      return copy(result(op), as(reg(src), to.is64()));
    }
    [[fallthrough]];
  case Opcode::ZExt:
    return define(op, extend(src, /*is_signed=*/false, to.is64() ? 64 : 32));
  case Opcode::SExt:
    if (from.bits == 1 && !isRequested(src) && f->hasOneUse(src))
      return defineMask(op, condition(src), to.is64());
    return define(op, extend(src, /*is_signed=*/true, to.is64() ? 64 : 32));
  default:
    return fail("cast");
  }
}

//===----------------------------------------------------------------------===//
// Selects
//===----------------------------------------------------------------------===//

MOpcode AArch64InstructionSelector::matchSelected(OpId v, PartTy ty, OpId &from) {
  if (ty.bits == 1 || ty.is_fp)
    return MOpcode::NONE;
  if (folds(v, Opcode::Sub) && constInt(f->operand(v, 0)) == 0) {
    from = f->operand(v, 1);
    return MOpcode::CSNEGWr;
  }
  if ((*f)[v].numOperands() == 2)
    from = f->operand(v, 0);
  if (folds(v, Opcode::Add) && constInt(f->operand(v, 1)) == 1)
    return MOpcode::CSINCWr;
  // In a narrow type, the upper bits have to stay 0 for isZeroExtended(). The same holds for masks.
  if (ty.bits >= 32 && folds(v, Opcode::Xor) && constant(f->operand(v, 1), true) == -1)
    return MOpcode::CSINVWr;
  return MOpcode::NONE;
}

void AArch64InstructionSelector::selectSelect(OpId op) {
  const OpId cond = f->operand(op, 0);
  OpId t = f->operand(op, 1), e = f->operand(op, 2);
  const ValueTy ty = typeOf(op);
  if (m.types[(*f)[cond].type].kind != TypeKind::Int || m.types[(*f)[op].type].kind == TypeKind::Vector)
    return fail("select of vectors");
  if (ty.in_memory)
    return failType("select of a", (*f)[op].type);
  const PartTy part = ty.parts[0];
  if (ty.isScalar() && !part.is_fp) {
    std::optional<int64_t> ct = constant(t, true), ce = constant(e, true);
    if (part.bits == 1) {
      if (std::optional<Cond> c = joinedCondition(op))
        return setCC(result(op), *c);
      if (ce && !*ce && !ct)
        return emit(MOpcode::ANDWrs, {definition(result(op)), use(reg(cond)), use(reg(t)), imm(0)});
      if (ct && *ct && !ce) {
        // If `e` is not chosen, it may be poison.
        MReg other = reg(e);
        if (!isZeroOrOne(e))
          other = make(RegClass::GR32, MOpcode::ANDWri, {use(other), imm(1)});
        return emit(MOpcode::ORRWrs, {definition(result(op)), use(reg(cond)), use(other), imm(0)});
      }
    }
    if (ct && ce && ((*ct == 1 && !*ce) || (!*ct && *ce == 1))) {
      const Cond c = condition(cond);
      const MReg bit = newReg(RegClass::GR32);
      setCC(bit, *ct ? c : invert(c));
      return define(op, part.is64() ? zeroExtend32(bit) : bit);
    }
    if (ct && ce && part.bits >= 32 && ((*ct == -1 && !*ce) || (!*ct && *ce == -1))) {
      const Cond c = condition(cond);
      return defineMask(op, *ct ? c : invert(c), part.is64());
    }
    // c ? t : t + 1, or the other way round.
    const bool keeps_extension = part.bits >= 32 || (ct != -1 && ce != -1);
    const bool increments = ct && ce && *ce == *ct + 1 && keeps_extension;
    const bool decrements = ct && ce && *ct == *ce + 1 && keeps_extension;
    if (increments || decrements)
      return increment(op, reg(increments ? t : e), cond, decrements, part.is64());
  }
  MOpcode opc = MOpcode::CSELWr;
  bool inverts = false;
  if (ty.isScalar()) {
    OpId from = OpId::None;
    if (const MOpcode x = matchSelected(e, part, from); x != MOpcode::NONE)
      opc = x, e = from;
    else if (const MOpcode x = matchSelected(t, part, from); x != MOpcode::NONE)
      opc = x, t = e, e = from, inverts = true;
  }
  MReg a[4], b[4];
  for (unsigned p = 0; p != ty.num_parts; ++p)
    a[p] = reg(t, p), b[p] = reg(e, p);
  // Comes last, as the operands may need the flags.
  Cond c = condition(cond);
  if (failed())
    return;
  if (inverts)
    c = invert(c);
  for (unsigned p = 0; p != ty.num_parts; ++p) {
    const PartTy pt = ty.parts[p];
    if (pt.size == 16)
      return failType("select of a", (*f)[op].type);
    const MOpcode select = pt.is_fp ? at(MOpcode::FCSELSr, pt.size == 8) : wide(opc, pt.is64());
    // Where the last step belongs to one operand, it comes last.
    const MOpcode plain = pt.is_fp ? select : wide(MOpcode::CSELWr, pt.is64());
    const bool is_zero = constInt(e) == 0;
    if (c.combine == Cond::One && select == wide(MOpcode::CSELWr, pt.is64()) && (is_zero || constInt(t) == 0)) {
      emit(wide(MOpcode::CSELWz, pt.is64()),
           {definition(result(op, p)), use(is_zero ? a[p] : b[p]), imm(c.cc ^ !is_zero)});
    } else if (c.combine == Cond::One) {
      emit(select, {definition(result(op, p)), use(a[p]), use(b[p]), imm(c.cc)});
    } else if (c.combine == Cond::Or) {
      const MReg x = make(classOf(pt), select, {use(a[p]), use(b[p]), imm(c.cc2)});
      emit(plain, {definition(result(op, p)), use(a[p]), use(x), imm(c.cc)});
    } else if (opc == MOpcode::CSELWr) {
      const MReg x = make(classOf(pt), select, {use(a[p]), use(b[p]), imm(c.cc2)});
      emit(select, {definition(result(op, p)), use(x), use(b[p]), imm(c.cc)});
    } else {
      // Not both conditions: `b` with its last step.
      const MReg x = make(classOf(pt), select, {use(a[p]), use(b[p]), imm(c.cc)});
      const MReg y = make(classOf(pt), select, {use(a[p]), use(b[p]), imm(c.cc2)});
      emit(plain, {definition(result(op, p)), use(y), use(x), imm(c.cc)});
    }
  }
}

//===----------------------------------------------------------------------===//
// Intrinsics
//===----------------------------------------------------------------------===//

void AArch64InstructionSelector::selectAbs(OpId op, OpId v) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const bool is64 = ty.is64();
  const MReg a = extend(v, /*is_signed=*/true, is64 ? 64 : 32);
  compareInt(a, 0, is64, Pred::SGE);
  emit(wide(MOpcode::CSNEGWr, is64), {definition(result(op)), use(a), use(a), imm(int(CC::PL))});
}

void AArch64InstructionSelector::selectBitCount(OpId op, Intrinsic kind, OpId v) {
  const PartTy ty = scalarTy(v);
  if (failed())
    return;
  const bool is64 = ty.is64();
  const RegClass c = gpr(is64);
  const unsigned bits = is64 ? 64 : 32;
  if (kind == Intrinsic::Ctpop) {
    const MReg x = make(RegClass::FR64, MOpcode::FMOVXDr, {use(extend(v, false, 64))});
    const MReg counts = make(RegClass::FR64, MOpcode::CNTv8i8, {use(x)});
    const MReg sum = make(RegClass::FR32, MOpcode::ADDVv8i8, {use(counts)});
    const MReg n = make(RegClass::GR32, MOpcode::FMOVSWr, {use(sum)});
    return define(op, is64 ? zeroExtend32(n) : n);
  }
  if (kind == Intrinsic::Ctlz) {
    const MReg n = make(c, wide(MOpcode::CLZWr, is64), {use(extend(v, false, bits))});
    return define(op, addConstant(n, -int64_t(bits - ty.bits), is64));
  }
  MReg x = reg(v);
  // The count ends at the first bit above a narrow number.
  if (ty.isNarrow())
    x = make(c, wide(MOpcode::ORRWri, is64), {use(x), imm(int64_t(uint64_t(1) << ty.bits))});
  x = make(c, wide(MOpcode::RBITWr, is64), {use(x)});
  emit(wide(MOpcode::CLZWr, is64), {definition(result(op)), use(x)});
}

void AArch64InstructionSelector::selectFunnelShift(OpId op, bool is_left, std::span<const OpId> args) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  const OpId amount = args[2];
  const std::optional<uint64_t> k = constInt(amount);
  const bool is_rotate = args[0] == args[1], is64 = ty.is64();
  if (ty.isNarrow() && (!is_rotate || (ty.bits != 8 && ty.bits != 16)))
    return fail("funnel shift");
  const unsigned bits = ty.bits;
  const RegClass c = gpr(is64);
  if (is_rotate || k) {
    // The two numbers side by side, shifted right.
    MReg hi = reg(args[0]), lo = reg(args[1]);
    if (ty.isNarrow()) {
      // Copies of the number fill 32 bits.
      lo = extend(args[1], /*is_signed=*/false, 32);
      for (unsigned n = bits; n != 32; n *= 2)
        lo = make(c, MOpcode::ORRWrs, {use(lo), use(lo), imm(n)});
      hi = lo;
    }
    if (k) {
      const unsigned n = *k % bits;
      // A shift by 0 gives one of the operands.
      if (!n)
        return copy(result(op), use(is_left ? hi : lo));
      return emit(wide(MOpcode::EXTRWrri, is64),
                  {definition(result(op)), use(hi), use(lo), imm(is_left ? bits - n : n)});
    }
    MOperand count = as(reg(amount), is64);
    if (is_left)
      count = use(make(c, wide(MOpcode::NEGWs, is64), {count, imm(0)}));
    return emit(wide(MOpcode::RORVWrr, is64), {definition(result(op)), use(lo), count});
  }
  // The number that is shifted by the amount, and the one that fills up.
  const MReg main = reg(args[!is_left]), fill = reg(args[is_left]), count = reg(amount);
  const MReg one = is_left ? shift(Opcode::LShr, fill, 1, is64) : shiftLeft(fill, 1, is64);
  const MReg rest = make(c, wide(MOpcode::MVNWs, is64), {use(count), imm(0)});
  const MReg low = make(c, wide(is_left ? MOpcode::LSRVWrr : MOpcode::LSLVWrr, is64), {use(one), use(rest)});
  const MReg high = make(c, wide(is_left ? MOpcode::LSLVWrr : MOpcode::LSRVWrr, is64), {use(main), use(count)});
  emit(wide(MOpcode::ORRWrs, is64), {definition(result(op)), use(high), use(low), imm(0)});
}

void AArch64InstructionSelector::selectAtomic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  if (call.kind == Intrinsic::Fence)
    return emit(MOpcode::DMB, {});
  if (call.atomic.is_unaligned)
    return fail("atomic alignment");
  const bool is_store = call.kind == Intrinsic::AtomicStore;
  const OpId v = is_store ? args[0] : call.kind == Intrinsic::AtomicLoad ? op : args[1];
  const PartTy ty = scalarTy(v);
  if (failed())
    return;
  if (!std::has_single_bit(ty.size) || ty.size > 8 || (!ty.is_fp && ty.bits % 8 && ty.bits != 1))
    return fail("atomic type");
  const bool is64 = ty.size == 8;
  const RegClass c = gpr(is64);
  const MOperand size = imm(log2Of(ty.size));
  const MOpcode to_fp = is64 ? MOpcode::FMOVXDr : MOpcode::FMOVWSr;
  const MOpcode from_fp = is64 ? MOpcode::FMOVDXr : MOpcode::FMOVSWr;
  switch (call.kind) {
  case Intrinsic::AtomicLoad: {
    const MReg r = make(c, is64 ? MOpcode::LDARX : MOpcode::LDARW, {use(reg(args[0])), size});
    return ty.is_fp ? emit(to_fp, {definition(result(op)), use(r)}) : define(op, r);
  }
  case Intrinsic::AtomicStore: {
    const MReg r = ty.is_fp ? make(c, from_fp, {use(reg(v))}) : reg(v);
    return emit(is64 ? MOpcode::STLRX : MOpcode::STLRW, {use(r), use(reg(args[1])), size});
  }
  case Intrinsic::AtomicRMW: {
    if (ty.is_fp || ty.bits % 8)
      return fail("atomicrmw");
    MReg x = reg(v);
    MOpcode opc;
    switch (call.atomic.op) {
    case AtomicOp::Xchg:
      opc = MOpcode::SWPALW;
      break;
    case AtomicOp::Sub:
      x = make(c, wide(MOpcode::NEGWs, is64), {use(x), imm(0)});
      [[fallthrough]];
    case AtomicOp::Add:
      opc = MOpcode::LDADDALW;
      break;
    case AtomicOp::And:
      // Clears the bits that are not in the operand.
      x = make(c, wide(MOpcode::MVNWs, is64), {use(x), imm(0)});
      opc = MOpcode::LDCLRALW;
      break;
    case AtomicOp::Or:
      opc = MOpcode::LDSETALW;
      break;
    case AtomicOp::Xor:
      opc = MOpcode::LDEORALW;
      break;
    case AtomicOp::Max:
      opc = MOpcode::LDSMAXALW;
      break;
    case AtomicOp::Min:
      opc = MOpcode::LDSMINALW;
      break;
    case AtomicOp::UMax:
      opc = MOpcode::LDUMAXALW;
      break;
    case AtomicOp::UMin:
      opc = MOpcode::LDUMINALW;
      break;
    default:
      return fail("atomicrmw");
    }
    return emit(wide(opc, is64), {definition(result(op)), use(x), use(reg(args[0])), size});
  }
  default: {
    if (ty.is_fp || ty.bits % 8)
      return fail("cmpxchg");
    const MReg expected = extend(v, false, is64 ? 64 : 32);
    const MReg old = make(c, wide(MOpcode::CASALW, is64), {use(expected), use(reg(args[2])), use(reg(args[0])), size});
    if (regOf(op))
      copy(result(op, 0), use(old));
    if (!regOf(op, 1))
      return;
    // What it loads is extended.
    emit(wide(MOpcode::CMPWrs, is64), {use(old), use(expected), imm(0)});
    return setCC(result(op, 1), {Cond::One, CC::EQ});
  }
  }
}

void AArch64InstructionSelector::selectDynamicAlloca(OpId op) {
  const Op &def = (*f)[op];
  const uint64_t size = m.types[TypeId(def.extra)].size;
  const uint64_t align = std::max(uint64_t(1) << (def.flags & AlignMask), uint64_t(16));
  if (size > 1u << 28 || align > 1u << 28)
    return fail("dynamic alloca");
  const MReg bytes =
      def.numOperands() ? multiply(extend(f->operand(op, 0), false, 64), size, true) : intConstant(size, true);
  constexpr RegClass c = RegClass::GR64;
  const MReg old = make(c, MOpcode::COPY, {use(SP)});
  const MReg sp = maskBits(arithmetic(Opcode::Sub, old, bytes, true), 0 - align, true);
  copy(SP, use(sp));
  copy(result(op), use(sp));
}

void AArch64InstructionSelector::selectIntrinsic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  // Of one operand, or two.
  auto select_float = [&](MOpcode opc) {
    const PartTy ty = scalarTy(op);
    if (failed())
      return;
    if (args.size() == 1)
      return emit(at(opc, ty.size == 8), {definition(result(op)), use(reg(args[0]))});
    emit(at(opc, ty.size == 8), {definition(result(op)), use(reg(args[0])), use(reg(args[1]))});
  };
  switch (call.kind) {
  case Intrinsic::Sqrt:
    return select_float(MOpcode::FSQRTSr);
  case Intrinsic::Floor:
    return select_float(MOpcode::FRINTMSr);
  case Intrinsic::Ceil:
    return select_float(MOpcode::FRINTPSr);
  case Intrinsic::FTrunc:
    return select_float(MOpcode::FRINTZSr);
  case Intrinsic::RoundEven:
    return select_float(MOpcode::FRINTNSr);
  case Intrinsic::Round:
    return select_float(MOpcode::FRINTASr);
  case Intrinsic::Rint:
    return select_float(MOpcode::FRINTXSr);
  case Intrinsic::NearbyInt:
    return select_float(MOpcode::FRINTISr);
  case Intrinsic::FAbs:
    return select_float(MOpcode::FABSSr);
  case Intrinsic::MinNum:
    return select_float(MOpcode::FMINNMSrr);
  case Intrinsic::MaxNum:
    return select_float(MOpcode::FMAXNMSrr);
  case Intrinsic::Fma:
  case Intrinsic::FMulAdd:
    return selectFMA(op, args[0], args[1], args[2]);
  case Intrinsic::CopySign:
    return selectCopySign(op, args);
  case Intrinsic::IsFPClass:
    return selectFPClass(op, args[0], f->constBits(args[1]));
  case Intrinsic::LifetimeStart:
  case Intrinsic::LifetimeEnd:
    if (OpId p = opOf(args.back()); isFrameObject(p))
      emit(call.kind == Intrinsic::LifetimeStart ? MOpcode::LIFETIME_START : MOpcode::LIFETIME_END,
           {{.kind = MOperand::FrameObject, .index = frameIndex(p)}});
    return;
  case Intrinsic::DoNothing:
  case Intrinsic::Assume:
  case Intrinsic::NoAliasScopeDecl:
  case Intrinsic::InvariantEnd:
  case Intrinsic::VaEnd:
  case Intrinsic::Expect:
  case Intrinsic::ExpectWithProbability:
  case Intrinsic::LaunderInvariantGroup:
    return;
  case Intrinsic::InvariantStart:
    return emit(MOpcode::IMPLICIT_DEF, {definition(result(op))});
  case Intrinsic::Memcpy:
  case Intrinsic::Memmove:
  case Intrinsic::Memset:
    if (selectSmallMemory(call, args))
      return;
    if (typeOf(args[2]).parts[0].bits != 64)
      return fail("memory intrinsic length type");
    return callLibrary(call.kind == Intrinsic::Memset    ? "memset"
                       : call.kind == Intrinsic::Memmove ? "memmove"
                                                         : "memcpy",
                       args.first(3), op, (*f)[op].type);
  case Intrinsic::IsConstant: {
    const Opcode opc = (*f)[args[0]].opc;
    return defineInt(result(op), opc == Opcode::ConstInt || opc == Opcode::ConstFP || opc == Opcode::ConstNull);
  }
  case Intrinsic::PtrMask: {
    if (scalarTy(args[1]).bits != 64)
      return fail("intrinsic");
    if (std::optional<uint64_t> c = constInt(args[1]); c && isLogicalImm(*c, true))
      return define(op, maskBits(reg(args[0]), *c, true));
    return emit(MOpcode::ANDXrs, {definition(result(op)), use(reg(args[0])), use(reg(args[1])), imm(0)});
  }
  case Intrinsic::SAddOverflow:
  case Intrinsic::UAddOverflow:
  case Intrinsic::SSubOverflow:
  case Intrinsic::USubOverflow:
  case Intrinsic::SMulOverflow:
  case Intrinsic::UMulOverflow: {
    if (!isOverflow(op))
      return fail("overflow intrinsic type");
    const Cond c = selectOverflow(op);
    if (regOf(op, 1))
      setCC(result(op, 1), c);
    return;
  }
  case Intrinsic::Abs:
    return selectAbs(op, args[0]);
  case Intrinsic::Ctlz:
  case Intrinsic::Cttz:
  case Intrinsic::Ctpop:
    return selectBitCount(op, call.kind, args[0]);
  case Intrinsic::Bswap: {
    const PartTy ty = scalarTy(op);
    if (failed())
      return;
    const bool is64 = ty.is64();
    const MReg r = make(gpr(is64), is64 ? MOpcode::REVXr : MOpcode::REVWr, {use(reg(args[0]))});
    return define(op, shift(Opcode::LShr, r, (is64 ? 64 : 32) - ty.bits, is64));
  }
  case Intrinsic::Fshl:
  case Intrinsic::Fshr:
    return selectFunnelShift(op, call.kind == Intrinsic::Fshl, args);
  case Intrinsic::TypeIdFor: {
    const char *error = nullptr;
    const int32_t number = out->catchType(*f, args[0], error);
    return error ? fail(error) : defineInt(result(op), number);
  }
  case Intrinsic::Trap:
    return emit(MOpcode::BRKtrap, {});
  case Intrinsic::DebugTrap:
    return emit(MOpcode::BRKdebug, {});
  case Intrinsic::Pause:
    return emit(MOpcode::YIELD, {});
  case Intrinsic::ThreadLocalAddress:
    return selectThreadLocalAddress(op, args[0]);
  case Intrinsic::Prefetch: {
    if (!f->constBits(args[3]))
      return fail("instruction prefetch");
    // The nearest cache has number 0; without locality it is streamed.
    const uint32_t locality = f->constBits(args[2]) & 3;
    return emit(MOpcode::PRFM, {use(reg(args[0])),
                                imm(int64_t(f->constBits(args[1]) & 1) << 4 | (locality ? (3 - locality) << 1 : 1))});
  }
  case Intrinsic::StackSave:
    return f->hasUses(op) ? copy(result(op), use(SP)) : void();
  case Intrinsic::StackRestore:
    return copy(SP, use(reg(args[0])));
  case Intrinsic::ReturnAddress:
    if (std::optional<MMem> record = frameRecord(args[0], MOpcode::LDRXui))
      loadChunk(result(op), offsetMem(*record, 8, 8));
    return;
  case Intrinsic::FrameAddress:
    if (std::optional<MMem> record = frameRecord(args[0], MOpcode::LDRXui))
      copy(result(op), use(lea(*record)));
    return;
  case Intrinsic::VaStart: {
    // The variable arguments follow those with names.
    const uint32_t rest =
        out->frame.push({.size = 8, .align = 3, .is_fixed = true, .offset = int64_t(alignTo(sig.stack_size, 8))});
    return storeChunk(lea(frameMem(rest, 0, 0)), address(args[0], 8, 3));
  }
  case Intrinsic::VaCopy:
    return copyMemory(address(args[0], 0, 3), address(args[1], 0, 3), 8);
  case Intrinsic::AtomicLoad:
  case Intrinsic::AtomicStore:
  case Intrinsic::AtomicRMW:
  case Intrinsic::CmpXchg:
  case Intrinsic::Fence:
    return selectAtomic(op, call, args);
  case Intrinsic::NeonInstruction:
    return selectNeon(op, args);
  case Intrinsic::NeonLoad:
    return selectNeonLoad(op, args);
  case Intrinsic::NeonStore:
    return selectNeonStore(args);
  case Intrinsic::InlineAsm: {
    if (call.assembly == ~0u)
      return fail("inline asm of LLVM");
    // Without text, it only keeps the compiler from moving code.
    const InlineAsm &a = m.assembly[call.assembly];
    if (a.text.empty())
      return;
    out->has_calls = true;
    const MMem block = address(args[0], a.blockSize(), 4, /*is_volatile=*/true);
    return emit(MOpcode::INLINE_ASM64, {mem(block), imm(call.assembly)});
  }
  default:
    break;
  }
  static constexpr struct {
    Intrinsic kind;
    const char *function;
  } functions[] = {
#define INTRINSIC(Name, LLVMName)
#define MATH(Name, LLVMName, Function) {Intrinsic::Name, Function},
#include "IR/Intrinsics.def"
  };
  for (auto [kind, function] : functions)
    if (kind == call.kind)
      return callMath(function, args, op);
  failIntrinsic(call.kind);
}

//===----------------------------------------------------------------------===//
// All ops
//===----------------------------------------------------------------------===//

void AArch64InstructionSelector::selectOp(OpId op) {
  if (selectVector(op))
    return;
  const Op &def = (*f)[op];
  if (isBinary(def.opc))
    return selectBinary(op);
  if (isCast(def.opc))
    return selectCast(op);
  switch (def.opc) {
  case Opcode::FNeg: {
    const PartTy ty = scalarTy(op);
    if (failed())
      return;
    const OpId x = f->operand(op, 0);
    if (folds(x, Opcode::FMul))
      return emit(at(MOpcode::FNMULSrr, ty.size == 8),
                  {definition(result(op)), use(reg(f->operand(x, 0))), use(reg(f->operand(x, 1)))});
    return emit(at(MOpcode::FNEGSr, ty.size == 8), {definition(result(op)), use(reg(x))});
  }
  case Opcode::ICmp:
  case Opcode::FCmp:
    if (m.types[def.type].kind != TypeKind::Int)
      return failType("compare giving a", def.type);
    return setCC(result(op), compare(op));
  case Opcode::Select:
    return selectSelect(op);
  case Opcode::Freeze: {
    // Of poison: all users must see the same value.
    const OpId v = f->operand(op, 0);
    const bool is_poison = (*f)[v].opc == Opcode::ConstPoison;
    const ValueTy ty = typeOf(op);
    if (ty.in_memory)
      return failType("freeze of a", def.type);
    for (unsigned p = 0; p != ty.num_parts; ++p) {
      const MReg r = result(op, p);
      if (!is_poison && ty.parts[p].bits == 1 && !isZeroOrOne(v))
        emit(MOpcode::ANDWri, {definition(r), use(reg(v)), imm(1)});
      else if (!is_poison)
        copy(r, use(reg(v, p)));
      else if (ty.parts[p].is_fp)
        ty.parts[p].size == 16 ? defineConstant(r, {0, 0}) : defineFloat(r, 0);
      else
        defineInt(r, 0);
    }
    return;
  }
  case Opcode::GEP: {
    MMem a;
    const OpId index = f->operand(op, 1);
    const uint32_t scale = def.extra;
    if (std::optional<uint64_t> c = constInt(index); !c)
      matchIndex(index, scale, a);
    else if (!addDisp(a, int64_t(*c) * scale))
      return define(op, addConstant(reg(f->operand(op, 0)), int64_t(*c) * scale, true));
    matchAddress(f->operand(op, 0), a);
    return define(op, lea(a));
  }
  case Opcode::Alloca:
    return selectDynamicAlloca(op);
  case Opcode::Load: {
    const ValueTy ty = typeOf(op);
    if (ty.in_memory)
      return failType("load of a", def.type);
    const MMem a = address(f->operand(op, 0), ty.size, def.flags & AlignMask, def.flags & Volatile);
    for (unsigned p = 0; p != ty.num_parts; ++p)
      if (regOf(op, p) || def.flags & Volatile)
        load(result(op, p), ty.parts[p], offsetMem(a, ty.offsets[p], ty.parts[p].size));
    return;
  }
  case Opcode::Store: {
    const OpId v = f->operand(op, 0);
    const Opcode opc = (*f)[v].opc;
    const bool is_volatile = def.flags & Volatile;
    if (!is_volatile && opc == Opcode::ConstPoison)
      return;
    const ValueTy ty = typeOf(v);
    if (ty.in_memory && (opc != Opcode::ConstNull || ty.size > 128))
      return failType("store of a", (*f)[v].type);
    const MMem a = address(f->operand(op, 1), ty.size, def.flags & AlignMask, is_volatile);
    if (ty.in_memory)
      return forEachChunk(ty.size, [&](uint64_t offset, uint64_t n) {
        for (uint64_t done = 0, bytes = std::min<uint64_t>(n, 8); done != n; done += bytes)
          emit(at(MOpcode::STRBBzero, log2Of(bytes)), {mem(legalize(offsetMem(a, offset + done, bytes), bytes))});
      });
    for (unsigned p = 0; p != ty.num_parts; ++p)
      if (is_volatile || (*f)[resolve(v, p).v].opc != Opcode::ConstPoison)
        store(v, p, ty.parts[p], offsetMem(a, ty.offsets[p], ty.parts[p].size));
    return;
  }
  case Opcode::Call:
    return selectCall(op);
  case Opcode::LandingPad:
    return selectLandingPad(op);
  default:
    return fail(getName(def.opc));
  }
}
} // namespace lamvil
