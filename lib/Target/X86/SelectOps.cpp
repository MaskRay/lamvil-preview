//===- SelectOps.cpp - Instructions of the operations for -O2 -------------===//
#include "Target/X86/Select.h"
#include "Target/X86/X86Assembler.h"
#include "Target/X86/X86InlineAsm.h"
#include <cmath>

using namespace lamvil;

//===----------------------------------------------------------------------===//
// Conditions
//===----------------------------------------------------------------------===//

// Sets the flags to those of comparing `v`, of type `ty`, with 0.
InstructionSelector::Cond X86InstructionSelector::testBits(OpId v, PartTy ty, CC cc) {
  bool is_equality = cc == CC::E || cc == CC::NE, is64 = ty.is64();
  unsigned size = is64 ? 8 : 4;
  auto bit_test = [&](OpId x, MOperand n, bool is_imm) {
    emit(at(is_imm ? MOpcode::BT32ri8 : MOpcode::BT32rr, is64), {use(reg(x)), n});
    return Cond{Cond::One, cc == CC::E ? CC::AE : CC::B};
  };
  bool is_only_use = true;
  OpId x = opOf(v, &is_only_use);
  const Op &def = (*f)[x];
  if (def.opc == Opcode::And && is_only_use && typeOf(x).parts[0].bits == ty.bits) {
    OpId l = f->operand(x, 0), r = f->operand(x, 1);
    if (std::optional<uint64_t> c = constInt(r)) {
      if (is_equality && ty.bits >= 32) {
        // A bit whose number is variable.
        OpId shift = opOf(l);
        if (*c == 1 && (*f)[shift].opc == Opcode::LShr && f->hasOneUse(shift) && f->hasOneUse(l) &&
            !constInt(f->operand(shift, 1)) && scalarTy(shift).bits == ty.bits)
          return bit_test(f->operand(shift, 0), use(reg(f->operand(shift, 1))), false);
        if (std::has_single_bit(*c) && *c >> 31)
          return bit_test(l, imm(std::countr_zero(*c)), true);
      }
      if (is_equality) {
        // The lowest bytes that have all bits of the mask, but not 2.
        unsigned bytes = *c <= 0xff ? 1 : uint32_t(*c) == *c ? 4 : 8;
        if (bytes == 8 && !isInt32(*c)) {
          // The highest bits.
          if (unsigned n = std::countr_zero(*c); *c == ~uint64_t(0) << n) {
            make(RegClass::GR64, MOpcode::SHR64ri, {use(reg(l)), imm(n)});
            return {Cond::One, cc};
          }
          emit(MOpcode::TEST64rr, {use(reg(l)), use(reg(r))});
          return {Cond::One, cc};
        }
        int64_t mask = bytes == 1 ? int8_t(*c) : bytes == 4 ? int32_t(*c) : int64_t(*c);
        if (foldsLoad(l) && typeOf(l).size >= bytes)
          emit(at(MOpcode::TEST8mi, log2Of(bytes)), {mem(offsetMem(loadMem(l), 0, bytes)), imm(mask)});
        else
          emit(at(MOpcode::TEST8ri, log2Of(bytes)), {low(l, bytes), imm(mask)});
        return {Cond::One, cc};
      }
      if (ty.bits >= 32 && immOperand(r, is64)) {
        emit(at(MOpcode::TEST8ri, log2Of(size)), {use(reg(l)), imm(*immOperand(r, is64))});
        return {Cond::One, cc};
      }
    } else if (ty.bits >= 32) {
      for (OpId other : {r, l}) {
        OpId shift = opOf(other);
        if (is_equality && (*f)[shift].opc == Opcode::Shl && f->hasOneUse(shift) && f->hasOneUse(other) &&
            constInt(f->operand(shift, 0)) == 1)
          return bit_test(other == r ? l : r, use(reg(f->operand(shift, 1))), false);
      }
      if (foldsLoad(l))
        std::swap(l, r);
      if (foldsLoad(r)) {
        MOperand a = mem(loadMem(r));
        emit(at(MOpcode::TEST8mr, log2Of(size)), {a, use(reg(l))});
      } else {
        emit(at(MOpcode::TEST8rr, log2Of(size)), {use(reg(l)), use(reg(r))});
      }
      return {Cond::One, cc};
    }
  }
  if (foldsLoad(v)) {
    emit(alu(AluOp::CMP, MI, ty.size), {mem(loadMem(v)), imm(0)});
    return {Cond::One, cc};
  }
  // The sign of a narrow integer is that of its low bytes.
  if (ty.bits == 8 || (ty.bits == 16 && !is_equality) || (ty.bits == 1 && is_equality)) {
    MOperand r = low(v, ty.size);
    emit(at(MOpcode::TEST8rr, log2Of(ty.size)), {r, r});
  } else {
    MReg r = extend(v, !is_equality, 8 * size);
    emit(at(MOpcode::TEST8rr, log2Of(size)), {use(r), use(r)});
  }
  return {Cond::One, cc};
}

InstructionSelector::Cond X86InstructionSelector::compareWide(OpId op) {
  Pred p = getPred((*f)[op]);
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(l).in_memory || typeOf(l).parts[1].bits != 64) {
    failType("icmp of a", (*f)[l].type);
    return {};
  }
  if (p == Pred::EQ || p == Pred::NE) {
    MReg lo = reg(l, 0), hi = reg(l, 1);
    if ((*f)[r].opc != Opcode::ConstInt || f->constBits(r)) {
      lo = make(RegClass::GR64, alu(AluOp::XOR, RR, 8), {use(lo), use(reg(r, 0))});
      hi = make(RegClass::GR64, alu(AluOp::XOR, RR, 8), {use(hi), use(reg(r, 1))});
    }
    make(RegClass::GR64, alu(AluOp::OR, RR, 8), {use(lo), use(hi)});
    return {Cond::One, toCC(p)};
  }
  // The borrow of l - r gives l < r; l > r is r < l.
  if (p == Pred::UGT || p == Pred::ULE || p == Pred::SGT || p == Pred::SLE) {
    std::swap(l, r);
    p = swapPred(p);
  }
  emit(alu(AluOp::CMP, RR, 8), {use(reg(l, 0)), use(reg(r, 0))});
  make(RegClass::GR64, alu(AluOp::SBB, RR, 8), {use(reg(l, 1)), use(reg(r, 1))});
  return {Cond::One, toCC(p)};
}

InstructionSelector::Cond X86InstructionSelector::compareFloat(OpId op) {
  unsigned pred = (*f)[op].flags >> PredShift;
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  bool is64 = scalarTy(l).size == 8;
  if (pred == OLT || pred == OLE || pred == UGT || pred == UGE)
    std::swap(l, r);
  if (failed() || pred == FFalse || pred == FTrue) {
    fail("fcmp predicate");
    return {};
  }
  bool is_mem;
  MOperand b = floatOperand(r, is_mem);
  emit(at(MOpcode::UCOMISSrr, 2 * is_mem + is64), {use(reg(l)), b});
  switch (pred) {
  case OEQ:
    return {Cond::And, CC::E, CC::NP};
  case UNE:
    return {Cond::Or, CC::NE, CC::P};
  case OGT:
  case OLT:
    return {Cond::One, CC::A};
  case OGE:
  case OLE:
    return {Cond::One, CC::AE};
  case UGT:
  case ULT:
    return {Cond::One, CC::B};
  case UGE:
  case ULE:
    return {Cond::One, CC::BE};
  case ONE:
    return {Cond::One, CC::NE};
  case UEQ:
    return {Cond::One, CC::E};
  case ORD:
    return {Cond::One, CC::NP};
  default:
    return {Cond::One, CC::P};
  }
}

InstructionSelector::Cond X86InstructionSelector::compare(OpId op) {
  const Op &def = (*f)[op];
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (def.opc == Opcode::ICmp && isWide(l))
    return compareWide(op);
  PartTy ty = scalarTy(l);
  if (failed())
    return {};
  if (def.opc == Opcode::FCmp)
    return compareFloat(op);
  Pred p = getPred(def);
  if (isConstant((*f)[l].opc) && !isConstant((*f)[r].opc))
    std::swap(l, r), p = swapPred(p);
  bool is64 = ty.is64(), is_signed = p >= Pred::SGT;
  if (std::optional<uint64_t> c = constInt(r)) {
    if (OpId next = incrementOf(l, p, *c); next != l && ty.bits >= 32)
      if (int64_t x = signExtend(*c, ty.bits); isInt32(x)) {
        if (!x)
          return testBits(next, ty, toCC(p));
        emit(alu(AluOp::CMP, RI, ty.size), {use(reg(next)), imm(x)});
        return {Cond::One, toCC(p)};
      }
    int64_t value = signExtend(*constInt(r), ty.bits);
    if (!value)
      return testBits(l, ty, toCC(p));
    if (value == -1 && p == Pred::SGT)
      return testBits(l, ty, CC::GE);
    if (value == 1 && p == Pred::SLT)
      return testBits(l, ty, CC::LE);
  }
  CC cc = toCC(p);
  // Immediates of 16 bits are slow to decode.
  auto is_operand_size = [&](std::optional<int64_t> c) {
    return ty.hasExactSize() && (ty.size != 2 || (c && *c == int8_t(*c)));
  };
  if (std::optional<int64_t> c = immOperand(r, is64)) {
    if (is_operand_size(c)) {
      if (foldsLoad(l))
        emit(alu(AluOp::CMP, MI, ty.size), {mem(loadMem(l)), imm(*c)});
      else
        emit(alu(AluOp::CMP, RI, ty.size), {low(l, ty.size), imm(*c)});
      return {Cond::One, cc};
    }
    if (int64_t x = is_signed ? *c : int64_t(*constInt(r)); isInt32(x)) {
      emit(alu(AluOp::CMP, RI, is64 ? 8 : 4), {use(extend(l, is_signed, is64 ? 64 : 32)), imm(x)});
      return {Cond::One, cc};
    }
  }
  if (const std::optional<MOperand> symbol = addressOperand(r); symbol && !isRequested(r)) {
    if (foldsLoad(l))
      emit(alu(AluOp::CMP, MI, 8), {mem(loadMem(l)), *symbol});
    else
      emit(alu(AluOp::CMP, RI, 8), {use(reg(l)), *symbol});
    return {Cond::One, cc};
  }
  if (ty.hasExactSize()) {
    unsigned size = ty.size;
    if (foldsLoad(r)) {
      MOperand b = mem(loadMem(r));
      emit(alu(AluOp::CMP, RM, size), {low(l, size), b});
    } else if (foldsLoad(l)) {
      MOperand a = mem(loadMem(l));
      emit(alu(AluOp::CMP, MR, size), {a, low(r, size)});
    } else {
      emit(alu(AluOp::CMP, RR, size), {low(l, size), low(r, size)});
    }
    return {Cond::One, cc};
  }
  unsigned bits = is64 ? 64 : 32;
  MReg a = extend(l, is_signed, bits), b = extend(r, is_signed, bits);
  emit(alu(AluOp::CMP, RR, bits / 8), {use(a), use(b)});
  return {Cond::One, cc};
}

InstructionSelector::Cond X86InstructionSelector::condition(OpId v) {
  bool is_only_use = true;
  Part source = resolve(v, 0, &is_only_use);
  bool is_shared = !is_only_use;
  if (is_shared && regOf(source.v, source.part)) {
    MOperand r = use(reg(v));
    emit(MOpcode::TEST8rr, {r, r});
    return {Cond::One, CC::NE};
  }
  // Others compute it, too, so it must not take over loads.
  num_shared += is_shared;
  Cond c{Cond::One, CC::NE};
  OpId x = opOf(v);
  const Op &def = (*f)[x];
  bool is_int = typeOf(x).isScalar();
  if ((def.opc == Opcode::ICmp || def.opc == Opcode::FCmp) && is_int) {
    c = compareForUser(x);
  } else if (def.opc == Opcode::Xor && is_int && constInt(f->operand(x, 1)) == 1) {
    c = invert(condition(f->operand(x, 0)));
  } else if (def.opc == Opcode::Trunc && is_int && scalarTy(f->operand(x, 0)).bits >= 8) {
    const OpId from = f->operand(x, 0);
    if (foldsLoad(from))
      emit(MOpcode::TEST8mi, {mem(offsetMem(loadMem(from), 0, 1)), imm(1)});
    else
      emit(MOpcode::TEST8ri, {low(from, 1), imm(1)});
  } else if (std::optional<Cond> overflow = is_shared ? std::nullopt : overflowCondition(v)) {
    c = *overflow;
  } else {
    MOperand r = use(reg(v));
    emit(MOpcode::TEST8rr, {r, r});
  }
  num_shared -= is_shared;
  return c;
}

void X86InstructionSelector::setCC(MReg r, Cond c) {
  if (c.combine == Cond::One)
    return emit(MOpcode::SETCCr, {definition(r), imm(uint8_t(c.cc))});
  MReg a = make(RegClass::GR8, MOpcode::SETCCr, {imm(uint8_t(c.cc))});
  MReg b = make(RegClass::GR8, MOpcode::SETCCr, {imm(uint8_t(c.cc2))});
  emit(alu(c.combine == Cond::And ? AluOp::AND : AluOp::OR, RR, 1), {definition(r), use(a), use(b)});
}

//===----------------------------------------------------------------------===//
// Integers
//===----------------------------------------------------------------------===//

MReg X86InstructionSelector::leaOf(MReg base, MReg index, unsigned scale, int32_t disp, bool is64) {
  bool has_base = base != no_mreg;
  MMem a{.base_kind = has_base ? MMem::Reg : MMem::None, .scale = uint8_t(scale), .disp = disp};
  if (has_base)
    a.base = is64 ? base : anyExtend32(base);
  if (index != no_mreg)
    a.index = is64 ? index : index == base ? a.base : anyExtend32(index);
  return make(is64 ? RegClass::GR64 : RegClass::GR32, is64 ? MOpcode::LEA64r : MOpcode::LEA64_32r, {mem(a)});
}

// An operation whose second operand can be an immediate or a load.
void X86InstructionSelector::selectALU(OpId op, PartTy ty, AluOp alu_op) {
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  bool is64 = ty.is64(), is_sum = alu_op == AluOp::ADD || alu_op == AluOp::SUB;
  unsigned size = ty.bits == 1 ? 1 : is64 ? 8 : 4;
  bool commutes = alu_op != AluOp::SUB;
  if (commutes && isConstant((*f)[l].opc))
    std::swap(l, r);
  MReg res = result(op);
  if (alu_op == AluOp::SUB && constInt(l) == 0)
    return emit(at(MOpcode::NEG8r, log2Of(size)), {definition(res), use(reg(r))});
  // isZeroExtended() relies on the immediates of narrow logic operations.
  std::optional<int64_t> c = immOperand(r, is64);
  if (c && ty.bits < 32 && !is_sum)
    c = *constInt(r);
  if (c) {
    int64_t v = *c;
    if (is_sum) {
      if (alu_op == AluOp::SUB && isInt32(-v))
        alu_op = AluOp::ADD, v = -v;
      if (alu_op == AluOp::ADD && (v == 1 || v == -1))
        return emit(at(v == 1 ? MOpcode::INC8r : MOpcode::DEC8r, log2Of(size)), {definition(res), use(reg(l))});
      if (alu_op == AluOp::ADD && v == 128)
        alu_op = AluOp::SUB, v = -128;
    }
    if (alu_op == AluOp::XOR && v == -1)
      return emit(at(MOpcode::NOT8r, log2Of(size)), {definition(res), use(reg(l))});
    return emit(alu(alu_op, RI, size), {definition(res), use(reg(l)), imm(v)});
  }
  bool can_fold = ty.bits >= 32;
  if (can_fold && commutes && foldsLoad(l) && !foldsLoad(r))
    std::swap(l, r);
  if (can_fold && foldsLoad(r)) {
    MOperand a = mem(loadMem(r));
    return emit(alu(alu_op, RM, size), {definition(res), use(reg(l)), a});
  }
  emit(alu(alu_op, RR, size), {definition(res), use(reg(l)), use(reg(r))});
}

// Sums of up to two registers, one of them scaled, and a constant.
bool X86InstructionSelector::selectSum(OpId op, PartTy ty) {
  bool is64 = ty.is64();
  if (foldsLoad(f->operand(op, 0)) || foldsLoad(f->operand(op, 1)))
    return false;
  struct Sum {
    OpId base = OpId::None, index = OpId::None;
    unsigned scale = 1;
    int64_t disp = 0;
  } sum;
  auto add = [&](auto &self, OpId v, unsigned depth) -> bool {
    if (std::optional<int64_t> c = immOperand(v, is64)) {
      sum.disp = is64 ? sum.disp + *c : int32_t(sum.disp + *c);
      return isInt32(sum.disp);
    }
    const Op &def = (*f)[v];
    if (v == op || (depth && f->hasOneUse(v))) {
      if (def.opc == Opcode::Add) {
        Sum saved = sum;
        if (self(self, f->operand(v, 0), depth - 1) && self(self, f->operand(v, 1), depth - 1))
          return true;
        sum = saved;
        if (v == op)
          return false;
      } else if (def.opc == Opcode::Shl && sum.index == OpId::None) {
        if (std::optional<uint64_t> c = constInt(f->operand(v, 1)); c && *c >= 1 && *c <= 3) {
          sum.index = f->operand(v, 0), sum.scale = 1 << *c;
          return true;
        }
      }
    }
    if (sum.base == OpId::None)
      sum.base = v;
    else if (sum.index == OpId::None)
      sum.index = v;
    else
      return false;
    return true;
  };
  if (!add(add, op, 3) || sum.index == OpId::None || (sum.scale == 1 && !sum.disp))
    return false;
  MReg base = sum.base == OpId::None ? no_mreg : reg(sum.base), index = reg(sum.index);
  define(op, leaOf(base, index, sum.scale, sum.disp, is64));
  return true;
}

void X86InstructionSelector::selectAnd(OpId op, PartTy ty) {
  OpId l = f->operand(op, 0);
  std::optional<uint64_t> c = constInt(f->operand(op, 1));
  bool is64 = ty.is64();
  if (!c && ty.bits >= 32 && has(x86_bmi))
    for (uint32_t i : {0, 1}) {
      const OpId v = f->operand(op, i), other = f->operand(op, !i);
      const Op &def = (*f)[v];
      if ((def.opc != Opcode::Xor && def.opc != Opcode::Add) || !f->hasOneUse(v) ||
          constInt(f->operand(v, 1)) != ~uint64_t(0) >> (64 - ty.bits))
        continue;
      const OpId x = f->operand(v, 0);
      // ~x & y
      if (def.opc == Opcode::Xor) {
        const MOperand inverted = use(reg(x));
        const bool is_mem = ty.hasExactSize() && foldsLoad(other);
        return emit(at(MOpcode::ANDN32rr, 2 * is_mem + is64),
                    {definition(result(op)), inverted, is_mem ? mem(loadMem(other)) : use(reg(other))});
      }
      // x & (x - 1)
      if (x == other)
        return emit(at(MOpcode::BLSR32rr, is64), {definition(result(op)), use(reg(x))});
    }
  if (!c || ty.bits < 32)
    return selectALU(op, ty, AluOp::AND);
  auto widen = [&](MReg r) { define(op, is64 ? zeroExtend32(r) : r); };
  if (const unsigned bits = std::countr_one(*c); bits && bits < 32 && !(*c >> bits) && masksForFree(l, bits, 3))
    return widen(lowBits(l, bits));
  if (*c == 0xff || *c == 0xffff) {
    unsigned bytes = *c == 0xff ? 1 : 2;
    if (foldsLoad(l))
      return widen(make(RegClass::GR32, bytes == 1 ? MOpcode::MOVZX32rm8 : MOpcode::MOVZX32rm16,
                        {mem(offsetMem(loadMem(l), 0, bytes))}));
    return widen(make(RegClass::GR32, bytes == 1 ? MOpcode::MOVZX32rr8 : MOpcode::MOVZX32rr16, {low(l, bytes)}));
  }
  if (!is64 || *c >> 32)
    return selectALU(op, ty, AluOp::AND);
  if (*c == ~0u)
    return widen(make(RegClass::GR32, MOpcode::MOV32rr, {low(l, 4)}));
  widen(make(RegClass::GR32, alu(AluOp::AND, RI, 4), {low(l, 4), imm(int32_t(*c))}));
}

bool X86InstructionSelector::selectRotate(OpId op, PartTy ty) {
  const Rotation r = ty.hasExactSize() ? matchRotation(op, ty.bits) : Rotation();
  return r.value != OpId::None && (rotate(op, r.value, r.count, r.is_left), true);
}

void X86InstructionSelector::rotate(OpId op, OpId v, OpId count, bool is_left) {
  const PartTy ty = scalarTy(op);
  std::optional<uint64_t> c = constInt(count);
  const MOpcode opc = is_left ? c ? MOpcode::ROL8ri : MOpcode::ROL8rCL : c ? MOpcode::ROR8ri : MOpcode::ROR8rCL;
  const MOperand x = low(v, ty.size);
  // Rotations reduce the count modulo the size.
  if (!c)
    shiftCount(count, ty.bits);
  const RegClass rc = ty.size == 1 ? RegClass::GR8 : ty.size == 2 ? RegClass::GR16 : classOf(ty);
  const MReg r =
      c ? make(rc, at(opc, log2Of(ty.size)), {x, imm(*c % ty.bits)}) : make(rc, at(opc, log2Of(ty.size)), {x});
  define(op, ty.size < 4 ? make(RegClass::GR32, MOpcode::ANYEXT, {use(r)}) : r);
}

// A register whose low bits are the count `n` of a shift of `bits` bits.
MReg X86InstructionSelector::countRegister(OpId n, unsigned bits) {
  n = skipCountMask(n, bits);
  if (bits >= 32 && (*f)[n].opc == Opcode::Sub && f->hasOneUse(n)) {
    std::optional<uint64_t> c = constInt(f->operand(n, 0));
    if (c && *c && *c % bits == 0) {
      bool is64 = scalarTy(n).is64();
      return make(is64 ? RegClass::GR64 : RegClass::GR32, at(MOpcode::NEG32r, is64), {use(reg(f->operand(n, 1)))});
    }
  }
  return reg(n);
}

// Puts the count `n` of a shift of `bits` bits into cl.
void X86InstructionSelector::shiftCount(OpId n, unsigned bits) {
  const MOperand r = low(countRegister(n, bits), 1);
  emit(MOpcode::COPY, {definition(RCX), r});
}

void X86InstructionSelector::selectShift(OpId op, PartTy ty) {
  Opcode opc = (*f)[op].opc;
  bool is64 = ty.is64();
  unsigned width = is64 ? 64 : 32;
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  MReg res = result(op);
  std::optional<uint64_t> c = constInt(r);
  if (c && opc == Opcode::AShr && ty.bits == width && (*f)[l].opc == Opcode::Shl && f->hasOneUse(l) &&
      constInt(f->operand(l, 1)) == c && (width - *c == 8 || width - *c == 16 || width - *c == 32)) {
    unsigned bytes = (width - *c) / 8;
    return emit(bytes == 1   ? is64 ? MOpcode::MOVSX64rr8 : MOpcode::MOVSX32rr8
                : bytes == 2 ? is64 ? MOpcode::MOVSX64rr16 : MOpcode::MOVSX32rr16
                             : MOpcode::MOVSX64rr32,
                {definition(res), low(f->operand(l, 0), bytes)});
  }
  if (!c && has(x86_bmi2)) {
    const MOpcode by_reg = opc == Opcode::Shl    ? MOpcode::SHLX32rr
                           : opc == Opcode::LShr ? MOpcode::SHRX32rr
                                                 : MOpcode::SARX32rr;
    const bool is_mem = ty.hasExactSize() && ty.bits == width && foldsLoad(l);
    const MOperand x =
        is_mem ? mem(loadMem(l)) : use(opc == Opcode::Shl ? reg(l) : extend(l, opc == Opcode::AShr, width));
    const MReg n = countRegister(r, width);
    return emit(at(by_reg, 2 * is_mem + is64), {definition(res), x, is64 ? use(anyExtend32(n)) : low(n, 4)});
  }
  MReg x = opc == Opcode::Shl ? reg(l) : extend(l, opc == Opcode::AShr, width);
  MOpcode by_cl = opc == Opcode::Shl ? MOpcode::SHL32rCL : opc == Opcode::LShr ? MOpcode::SHR32rCL : MOpcode::SAR32rCL;
  if (c) {
    unsigned n = *c & (width - 1);
    if (!n)
      return copy(res, use(x));
    if (opc == Opcode::Shl && n == 1)
      return emit(at(MOpcode::ADD32rr, is64), {definition(res), use(x), use(x)});
    MOpcode by_imm = opc == Opcode::Shl ? MOpcode::SHL32ri : opc == Opcode::LShr ? MOpcode::SHR32ri : MOpcode::SAR32ri;
    return emit(at(by_imm, is64), {definition(res), use(x), imm(n)});
  }
  shiftCount(r, width);
  emit(at(by_cl, is64), {definition(res), use(x)});
}

MReg X86InstructionSelector::multiply(MReg x, int64_t by, bool is64) {
  RegClass c = classOf(x);
  if (!is64)
    by = int32_t(by);
  auto shl = [&](MReg r, unsigned n) {
    return !n       ? r
           : n == 1 ? make(c, at(MOpcode::ADD32rr, is64), {use(r), use(r)})
                    : make(c, at(MOpcode::SHL32ri, is64), {use(r), imm(n)});
  };
  auto lea_by = [&](MReg r, int64_t n) { return leaOf(r, r, n - 1, 0, is64); };
  auto is_lea = [](int64_t n) { return n == 3 || n == 5 || n == 9; };
  if (!by)
    return intConstant(0, is64);
  unsigned shift = std::countr_zero(uint64_t(by));
  int64_t odd = by >> shift;
  if (odd == 1)
    return shl(x, shift);
  if (odd == -1)
    return make(c, at(MOpcode::NEG32r, is64), {use(shl(x, shift))});
  if (is_lea(odd))
    return shl(lea_by(x, odd), shift);
  if (!shift && odd > 0) {
    for (int64_t n : {3, 5, 9})
      if (odd % n == 0 && is_lea(odd / n))
        return lea_by(lea_by(x, n), odd / n);
    if (std::has_single_bit(uint64_t(odd - 1)))
      return make(c, at(MOpcode::ADD32rr, is64), {use(shl(x, std::countr_zero(uint64_t(odd - 1)))), use(x)});
    if (std::has_single_bit(uint64_t(odd) + 1))
      return make(c, at(MOpcode::SUB32rr, is64), {use(shl(x, std::countr_zero(uint64_t(odd) + 1))), use(x)});
  }
  if (is64 && !isInt32(by))
    return make(c, MOpcode::IMUL64rr, {use(x), use(intConstant(by, true))});
  return make(c, at(MOpcode::IMUL32rri, is64), {use(x), imm(by)});
}

void X86InstructionSelector::selectMul(OpId op, PartTy ty) {
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (isConstant((*f)[l].opc))
    std::swap(l, r);
  bool is64 = ty.is64();
  if (std::optional<uint64_t> c = constInt(r))
    return define(op, multiply(reg(l), signExtend(*c, ty.bits), is64));
  if (ty.bits >= 32 && foldsLoad(l))
    std::swap(l, r);
  if (ty.bits >= 32 && foldsLoad(r)) {
    MOperand a = mem(loadMem(r));
    return emit(at(MOpcode::IMUL32rm, is64), {definition(result(op)), use(reg(l)), a});
  }
  emit(at(MOpcode::IMUL32rr, is64), {definition(result(op)), use(reg(l)), use(reg(r))});
}

// Integers of 128 bits.
MReg X86InstructionSelector::arithmetic(Opcode opc, MReg l, MReg r, bool is64) {
  return make(classOf(l), alu(opc == Opcode::Add ? AluOp::ADD : AluOp::SUB, RR, is64 ? 8 : 4), {use(l), use(r)});
}

MReg X86InstructionSelector::shift(Opcode opc, MReg x, unsigned n, bool is64) {
  return n ? make(classOf(x), at(opc == Opcode::AShr ? MOpcode::SAR32ri : MOpcode::SHR32ri, is64), {use(x), imm(n)})
           : x;
}

MReg X86InstructionSelector::maskBits(MReg x, uint64_t mask, bool is64) {
  if (is64 && !isInt32(mask))
    return make(RegClass::GR64, MOpcode::AND64rr, {use(x), use(intConstant(mask, true))});
  return make(classOf(x), alu(AluOp::AND, RI, is64 ? 8 : 4), {use(x), imm(int32_t(mask))});
}

MReg X86InstructionSelector::addToNegative(MReg x, unsigned n, bool is64) {
  if (n == 1 || n > 31)
    return InstructionSelector::addToNegative(x, n, is64);
  const MReg sum = leaOf(x, no_mreg, 1, (int64_t(1) << n) - 1, is64);
  emit(at(MOpcode::TEST32rr, is64), {use(x), use(x)});
  return make(classOf(x), at(MOpcode::CMOV32rr, is64), {use(x), use(sum), imm(uint8_t(CC::S))});
}

MReg X86InstructionSelector::mulWide(MReg x, uint32_t by, bool is_signed) {
  x = is_signed ? make(RegClass::GR64, MOpcode::MOVSX64rr32, {use(x)}) : zeroExtend32(x);
  return is_signed && isInt32(int64_t(by))
             ? make(RegClass::GR64, MOpcode::IMUL64rri32, {use(x), imm(by)})
             : make(RegClass::GR64, MOpcode::IMUL64rr, {use(x), use(intConstant(by, true))});
}

MReg X86InstructionSelector::mulHigh(MReg x, uint64_t by, bool is_signed) {
  MReg c = intConstant(by, true);
  copy(RAX, use(x));
  emit(is_signed ? MOpcode::IMUL64r : MOpcode::MUL64r, {use(c)});
  MReg r = newReg(RegClass::GR64);
  copy(r, use(RDX));
  return r;
}

void X86InstructionSelector::selectDivisionBy(OpId op, OpId r, PartTy ty, bool is_signed, bool is_rem) {
  bool is64 = ty.is64();
  unsigned bits = is64 ? 64 : 32;
  bool folds = ty.bits >= 32 && foldsLoad(r);
  MOperand divisor = folds ? mem(loadMem(r)) : use(extend(r, is_signed, bits));
  MReg x = extend(f->operand(op, 0), is_signed, bits);
  copy(RAX, use(x));
  if (is_signed)
    emit(at(MOpcode::CDQ, is64), {});
  else
    emit(MOpcode::COPY, {definition(RDX), use(intConstant(0, is64))});
  emit(at(folds       ? is_signed ? MOpcode::IDIV8m : MOpcode::DIV8m
          : is_signed ? MOpcode::IDIV8r
                      : MOpcode::DIV8r,
          log2Of(bits / 8)),
       {divisor});
  // Part 1 is the other result, for a second op.
  for (unsigned part = 0; part != 2; ++part)
    if (regOf(op, part))
      copy(result(op, part), use(is_rem == !part ? RDX : RAX));
}

void X86InstructionSelector::selectWide(OpId op) {
  const Op &op_i = (*f)[op];
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(op).in_memory || typeOf(op).parts[1].bits != 64)
    return failType("arithmetic on a", op_i.type);
  constexpr RegClass c = RegClass::GR64;
  AluOp op_lo, op_hi;
  switch (op_i.opc) {
  case Opcode::Add:
    op_lo = AluOp::ADD, op_hi = AluOp::ADC;
    break;
  case Opcode::Sub:
    op_lo = AluOp::SUB, op_hi = AluOp::SBB;
    break;
  case Opcode::And:
    op_lo = op_hi = AluOp::AND;
    break;
  case Opcode::Or:
    op_lo = op_hi = AluOp::OR;
    break;
  case Opcode::Xor:
    op_lo = op_hi = AluOp::XOR;
    break;
  case Opcode::UDiv:
  case Opcode::SDiv:
  case Opcode::URem:
  case Opcode::SRem: {
    const OpId args[] = {l, r};
    return callLibrary(op_i.opc == Opcode::UDiv   ? "__udivti3"
                       : op_i.opc == Opcode::SDiv ? "__divti3"
                       : op_i.opc == Opcode::URem ? "__umodti3"
                                                  : "__modti3",
                       args, op, op_i.type);
  }
  case Opcode::Mul: {
    // The low halves give a 128-bit product; the cross products add to its high
    // half, unless the high half is that of an extended number.
    copy(RAX, use(reg(l, 0)));
    emit(MOpcode::MUL64r, {use(reg(r, 0))});
    copy(result(op, 0), use(RAX));
    MReg hi = newReg(c);
    copy(hi, use(RDX));
    auto is_zero = [&](OpId v) {
      OpId x = opOf(v);
      return (*f)[x].opc == Opcode::ZExt || (*f)[x].opc == Opcode::ConstInt;
    };
    for (auto [a, b] : {std::pair(l, r), std::pair(r, l)})
      if (!is_zero(a))
        hi = make(c, MOpcode::ADD64rr, {use(hi), use(make(c, MOpcode::IMUL64rr, {use(reg(a, 1)), use(reg(b, 0))}))});
    return copy(result(op, 1), use(hi));
  }
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr: {
    // Bits move from the half from to the half to.
    bool is_left = op_i.opc == Opcode::Shl, is_arith = op_i.opc == Opcode::AShr;
    unsigned from_part = !is_left;
    MReg from = reg(l, from_part), to = reg(l, !from_part);
    auto fill = [&] { return is_arith ? make(c, MOpcode::SAR64ri, {use(from), imm(63)}) : intConstant(0, true); };
    MOpcode by_imm = is_left ? MOpcode::SHL64ri : is_arith ? MOpcode::SAR64ri : MOpcode::SHR64ri;
    if (std::optional<uint64_t> k = lowConstInt(r)) {
      const unsigned n = *k & 127;
      if (n >= 64) {
        copy(result(op, !from_part), use(n == 64 ? from : make(c, by_imm, {use(from), imm(n - 64)})));
        return copy(result(op, from_part), use(fill()));
      }
      if (!n) {
        copy(result(op, 0), use(reg(l, 0)));
        return copy(result(op, 1), use(reg(l, 1)));
      }
      emit(is_left ? MOpcode::SHLD64rri8 : MOpcode::SHRD64rri8,
           {definition(result(op, !from_part)), use(to), use(from), imm(n)});
      return emit(by_imm, {definition(result(op, from_part)), use(from), imm(n)});
    }
    MReg rest = fill();
    MOperand count = low(reg(r, 0), 1);
    emit(MOpcode::COPY, {definition(RCX), count});
    MReg a = make(c, is_left ? MOpcode::SHLD64rrCL : MOpcode::SHRD64rrCL, {use(to), use(from)});
    emit(MOpcode::COPY, {definition(RCX), count});
    MReg b = make(c, is_left ? MOpcode::SHL64rCL : is_arith ? MOpcode::SAR64rCL : MOpcode::SHR64rCL, {use(from)});
    emit(MOpcode::TEST8ri, {count, imm(64)});
    emit(MOpcode::CMOV64rr, {definition(result(op, !from_part)), use(a), use(b), imm(uint8_t(CC::NE))});
    return emit(MOpcode::CMOV64rr, {definition(result(op, from_part)), use(b), use(rest), imm(uint8_t(CC::NE))});
  }
  default:
    return fail("i128 operator");
  }
  // Registers first, as nothing may come between the two operations.
  MReg operands[4] = {reg(l, 0), reg(r, 0), reg(l, 1), reg(r, 1)};
  emit(alu(op_lo, RR, 8), {definition(result(op, 0)), use(operands[0]), use(operands[1])});
  emit(alu(op_hi, RR, 8), {definition(result(op, 1)), use(operands[2]), use(operands[3])});
}

void X86InstructionSelector::selectBinary(OpId op) {
  if (isWide(op))
    return selectWide(op);
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  if (ty.is_fp)
    return selectFloat(op, ty);
  Opcode opc = (*f)[op].opc;
  if (ty.bits == 1)
    switch (opc) {
    case Opcode::Add:
    case Opcode::Sub:
    case Opcode::Xor:
      return selectALU(op, ty, AluOp::XOR);
    case Opcode::Mul:
    case Opcode::And:
      return selectALU(op, ty, AluOp::AND);
    case Opcode::Or:
      return selectALU(op, ty, AluOp::OR);
    default:
      // Counts and divisors other than 0 and 1 are not defined.
      return opc == Opcode::URem || opc == Opcode::SRem ? emit(MOpcode::MOV8ri, {definition(result(op)), imm(0)})
                                                        : copy(result(op), use(reg(f->operand(op, 0))));
    }
  if ((opc == Opcode::Sub || opc == Opcode::Xor) && selectHighestBit(op, ty))
    return;
  switch (opc) {
  case Opcode::Add:
    return selectSum(op, ty) ? void() : selectALU(op, ty, AluOp::ADD);
  case Opcode::Sub:
    return selectALU(op, ty, AluOp::SUB);
  case Opcode::And:
    return selectAnd(op, ty);
  case Opcode::Or:
    if (selectRotate(op, ty))
      return;
    return selectALU(op, ty, AluOp::OR);
  case Opcode::Xor:
    return selectALU(op, ty, AluOp::XOR);
  case Opcode::Mul:
    return selectMul(op, ty);
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr:
    return selectShift(op, ty);
  default:
    return selectDivision(op, ty);
  }
}

//===----------------------------------------------------------------------===//
// Floating point
//===----------------------------------------------------------------------===//

MOperand X86InstructionSelector::floatOperand(OpId v, bool &is_mem) {
  is_mem = true;
  if (foldsLoad(v))
    return mem(loadMem(v));
  if ((*f)[v].opc == Opcode::ConstFP && f->constBits(v) && !isRequested(v))
    return mem(constantMem(f->constBits(v), 0, typeOf(v).size));
  is_mem = false;
  return use(reg(v));
}

MReg X86InstructionSelector::toVector(MReg r) { return make(RegClass::VR128, MOpcode::COPY, {use(r)}); }

MReg X86InstructionSelector::fromVector(MReg r, RegClass c) { return make(c, MOpcode::COPY, {use(r)}); }

MMem X86InstructionSelector::splat(uint64_t bits, bool is64) {
  if (!is64)
    bits |= bits << 32;
  return constantMem(bits, bits, 16);
}

void X86InstructionSelector::changeSign(OpId op, MOpcode opc, OpId v) {
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  uint64_t sign = uint64_t(1) << (ty.bits - 1);
  MOperand a = mem(splat(opc == MOpcode::ANDPSrm ? sign - 1 : sign, ty.size == 8));
  define(op, fromVector(make(RegClass::VR128, opc, {use(toVector(reg(v))), a}), classOf(ty)));
}

void X86InstructionSelector::selectFloat(OpId op, PartTy ty) {
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  MOpcode opc;
  switch ((*f)[op].opc) {
  case Opcode::FAdd:
    opc = MOpcode::ADDSSrr;
    break;
  case Opcode::FSub:
    opc = MOpcode::SUBSSrr;
    break;
  case Opcode::FMul:
    opc = MOpcode::MULSSrr;
    break;
  case Opcode::FDiv:
    opc = MOpcode::DIVSSrr;
    break;
  default: {
    const OpId args[] = {l, r};
    return callMath("fmod", args, op);
  }
  }
  bool commutes = opc == MOpcode::ADDSSrr || opc == MOpcode::MULSSrr;
  if (commutes && !foldsLoad(r) && (foldsLoad(l) || isConstant((*f)[l].opc)))
    std::swap(l, r);
  bool is_mem;
  MOperand b = floatOperand(r, is_mem);
  emit(at(opc, 2 * is_mem + (ty.size == 8)), {definition(result(op)), use(reg(l)), b});
}

void X86InstructionSelector::selectFPCast(OpId op, PartTy from, PartTy to) {
  OpId src = f->operand(op, 0);
  Opcode opc = (*f)[op].opc;
  bool is_double = (to.is_fp ? to : from).size == 8;
  RegClass c = classOf(to);
  bool is_unsigned = opc == Opcode::UIToFP || opc == Opcode::FPToUI;
  switch (opc) {
  case Opcode::SIToFP:
  case Opcode::UIToFP: {
    // An unsigned i32 is converted as an i64.
    bool by64 = from.bits > 32 || (is_unsigned && from.bits == 32);
    MOpcode convert = by64 ? MOpcode::CVTSI642SSrr : MOpcode::CVTSI2SSrr;
    if (!is_unsigned && from.hasExactSize() && from.size >= 4 && foldsLoad(src))
      return define(op, make(c, at(convert, 2 + is_double), {mem(loadMem(src))}));
    MReg x = extend(src, !is_unsigned, by64 ? 64 : 32);
    if (!is_unsigned || from.bits != 64 || (*f)[op].flags & NNeg)
      return define(op, make(c, at(convert, is_double), {use(x)}));
    if (is_double) {
      // The halves become the mantissas of numbers with fixed exponents.
      MReg v = make(RegClass::VR128, MOpcode::MOV64toPQIrr, {use(x)});
      v = make(RegClass::VR128, MOpcode::PUNPCKLDQrm, {use(v), mem(constantMem(0x4530000043300000, 0, 16))});
      v = make(RegClass::VR128, MOpcode::SUBPDrm,
               {use(v), mem(constantMem(0x4330000000000000, 0x4530000000000000, 16))});
      MReg high = fromVector(make(RegClass::VR128, MOpcode::UNPCKHPDrr, {use(v), use(v)}), c);
      return define(op, make(c, MOpcode::ADDSDrr, {use(high), use(fromVector(v, c))}));
    }
    // Halve a value with the top bit set, keeping the lost bit for rounding.
    MReg half = make(RegClass::GR64, MOpcode::SHR64ri, {use(x), imm(1)});
    MReg bit = make(RegClass::GR32, alu(AluOp::AND, RI, 4), {use(x, SubReg::Low32), imm(1)});
    half = make(RegClass::GR64, MOpcode::OR64rr, {use(half), use(zeroExtend32(bit))});
    emit(MOpcode::TEST64rr, {use(x), use(x)});
    MReg y = make(RegClass::GR64, MOpcode::CMOV64rr, {use(x), use(half), imm(uint8_t(CC::S))});
    MReg once = make(c, convert, {use(y)});
    MReg twice = make(c, MOpcode::ADDSSrr, {use(once), use(once)});
    emit(MOpcode::TEST64rr, {use(x), use(x)});
    return define(op, make(c, MOpcode::CMOV_FR32, {use(once), use(twice), imm(uint8_t(CC::S))}));
  }
  case Opcode::FPToSI:
  case Opcode::FPToUI: {
    bool by64 = to.bits > 32 || (is_unsigned && to.bits == 32);
    MOpcode convert = by64 ? MOpcode::CVTTSS2SI64rr : MOpcode::CVTTSS2SIrr;
    if (is_unsigned && to.bits == 64) {
      // Add the conversion of src - 2^63 if that of src is out of range.
      MReg x = reg(src);
      MReg y = make(classOf(from), at(MOpcode::SUBSSrm, is_double),
                    {use(x), mem(constantMem(is_double ? 0x43e0000000000000 : 0x5f000000, 0, from.size))});
      MReg r = make(c, at(convert, is_double), {use(x)}), high = make(c, at(convert, is_double), {use(y)});
      MReg mask = make(c, MOpcode::SAR64ri, {use(r), imm(63)});
      high = make(c, MOpcode::AND64rr, {use(high), use(mask)});
      return define(op, make(c, MOpcode::OR64rr, {use(high), use(r)}));
    }
    bool folds = foldsLoad(src);
    MOperand x = folds ? mem(loadMem(src)) : use(reg(src));
    MReg r = make(by64 ? RegClass::GR64 : RegClass::GR32, at(convert, 2 * folds + is_double), {x});
    if (to.bits == 1)
      r = make(c, alu(AluOp::AND, RI, 1), {low(r, 1), imm(1)});
    else if (classOf(r) != c)
      r = make(c, MOpcode::COPY, {use(r, SubReg::Low32)});
    return define(op, r);
  }
  // With an operand in memory, these would wait for the old value of the register.
  case Opcode::FPExt:
    return emit(MOpcode::CVTSS2SDrr, {definition(result(op)), use(reg(src))});
  case Opcode::FPTrunc:
    return emit(MOpcode::CVTSD2SSrr, {definition(result(op)), use(reg(src))});
  default:
    return fail("cast");
  }
}

//===----------------------------------------------------------------------===//
// Casts and selects
//===----------------------------------------------------------------------===//

void X86InstructionSelector::selectCast(OpId op) {
  const Op &op_i = (*f)[op];
  OpId src = f->operand(op, 0);
  const ValueTy from_ty = typeOf(src), to_ty = typeOf(op);
  bool is_fp_cast = op_i.opc >= Opcode::FPToUI && op_i.opc <= Opcode::FPExt;
  if (isWide(src) || isWide(op)) {
    if (from_ty.in_memory || to_ty.in_memory)
      return failType("cast of a", isWide(src) ? (*f)[src].type : op_i.type);
    if (is_fp_cast) {
      const OpId args[] = {src};
      bool is_double = (isWide(src) ? to_ty : from_ty).parts[0].size == 8;
      return callLibrary(op_i.opc == Opcode::SIToFP   ? is_double ? "__floattidf" : "__floattisf"
                         : op_i.opc == Opcode::UIToFP ? is_double ? "__floatuntidf" : "__floatuntisf"
                         : op_i.opc == Opcode::FPToSI ? is_double ? "__fixdfti" : "__fixsfti"
                         : is_double                  ? "__fixunsdfti"
                                                      : "__fixunssfti",
                         args, op, op_i.type);
    }
    if (isWide(src)) {
      if (op_i.opc != Opcode::Trunc || isWide(op))
        return failType("cast of a", (*f)[src].type);
      PartTy to = scalarTy(op);
      if (failed())
        return;
      if (to.bits == 1)
        return emit(alu(AluOp::AND, RI, 1), {definition(result(op)), low(reg(src), 1), imm(1)});
      return copy(result(op), to.is64() ? use(reg(src)) : use(reg(src), SubReg::Low32));
    }
    bool is_signed = op_i.opc == Opcode::SExt;
    MReg lo = extend(src, is_signed, 64);
    copy(result(op, 0), use(lo));
    return define(op, is_signed ? make(RegClass::GR64, MOpcode::SAR64ri, {use(lo), imm(63)}) : intConstant(0, true), 1);
  }
  // A vector of 64 bits is in a register like a double.
  const bool is_bit_cast = op_i.opc == Opcode::BitCast && from_ty.isScalar() && to_ty.isScalar();
  PartTy from = is_bit_cast ? from_ty.parts[0] : scalarTy(src), to = is_bit_cast ? to_ty.parts[0] : scalarTy(op);
  if (failed())
    return;
  if (is_fp_cast)
    return selectFPCast(op, from, to);
  switch (op_i.opc) {
  case Opcode::BitCast: {
    if (from.bits != to.bits)
      return fail("bitcast");
    if (foldsLoad(src))
      return load(result(op), to, loadMem(src));
    if (from.is_fp == to.is_fp)
      return copy(result(op), use(reg(src)));
    MOpcode opc = to.is_fp       ? to.size == 4 ? MOpcode::MOVDI2SSrr : MOpcode::MOV64toSDrr
                  : to.size == 4 ? MOpcode::MOVSS2DIrr
                                 : MOpcode::MOVSDto64rr;
    return emit(opc, {definition(result(op)), use(reg(src))});
  }
  case Opcode::Trunc:
  case Opcode::PtrToInt:
  case Opcode::PtrToAddr:
  case Opcode::IntToPtr:
    if (to.bits <= from.bits) {
      if (to.bits == 1 && !(op_i.flags & NUW))
        return emit(alu(AluOp::AND, RI, 1), {definition(result(op)), low(src, 1), imm(1)});
      // trunc nuw i8 %x to i1: %x is 0 or 1 already.
      if (to.bits == 1)
        to.bits = 8;
      if (foldsLoad(src) && to.hasExactSize())
        return load(result(op), to, offsetMem(loadMem(src), 0, to.size));
      if (to.is64())
        return copy(result(op), use(reg(src)));
      return copy(result(op), from.is64() ? low(src, 4) : use(reg(src)));
    }
    [[fallthrough]];
  case Opcode::ZExt:
    return define(op, extend(src, /*is_signed=*/false, to.is64() ? 64 : 32));
  case Opcode::SExt:
    return define(op, extend(src, /*is_signed=*/true, to.is64() ? 64 : 32));
  default:
    return fail("cast");
  }
}

// A select of a compare that is an instruction, or masks from a compare.
bool X86InstructionSelector::selectFloatSelect(OpId op, PartTy ty) {
  OpId cond = opOf(f->operand(op, 0)), t = f->operand(op, 1), e = f->operand(op, 2);
  if ((*f)[cond].opc != Opcode::FCmp || !typeOf(cond).isScalar() || isRequested(cond))
    return false;
  OpId l = f->operand(cond, 0), r = f->operand(cond, 1);
  if (scalarTy(l).size != ty.size || failed())
    return false;
  bool is64 = ty.size == 8;
  unsigned pred = (*f)[cond].flags >> PredShift;
  // min(a, b) is a < b ? a : b, and max(a, b) is a > b ? a : b.
  if ((t == l && e == r) || (t == r && e == l)) {
    if (t == r) {
      std::swap(l, r);
      static constexpr unsigned swapped[] = {FFalse, OEQ, OLT, OLE, OGT, OGE, ONE, ORD,
                                             UNO,    UEQ, ULT, ULE, UGT, UGE, UNE, FTrue};
      pred = swapped[pred];
    }
    // Now this is pred(t, e) ? t : e. Of the unordered ones, take the opposite.
    bool is_min = pred == OLT, is_max = pred == OGT, swaps = false;
    if (pred == ULE || pred == UGE)
      is_min = pred == ULE, is_max = !is_min, swaps = true;
    if (is_min || is_max) {
      MReg a = reg(swaps ? e : t), b = reg(swaps ? t : e);
      emit(at(is_min ? MOpcode::MINSSrr : MOpcode::MAXSSrr, is64), {definition(result(op)), use(a), use(b)});
      return true;
    }
  }
  static constexpr int8_t sse[] = {-1, 0, 1, 2, 1, 2, -1, 7, 3, -1, 6, 5, 6, 5, 4, -1};
  if (sse[pred] < 0)
    return false;
  if (pred == OGT || pred == OGE || pred == ULT || pred == ULE)
    std::swap(l, r);
  RegClass c = classOf(ty);
  MReg mask = toVector(make(c, at(MOpcode::CMPSSrri, is64), {use(reg(l)), use(reg(r)), imm(sse[pred])}));
  auto is_zero = [&](OpId v) { return (*f)[v].opc == Opcode::ConstFP && !f->constBits(v); };
  MReg v = no_mreg;
  if (!is_zero(t))
    v = make(RegClass::VR128, MOpcode::ANDPSrr, {use(toVector(reg(t))), use(mask)});
  if (!is_zero(e) || is_zero(t)) {
    MReg b = make(RegClass::VR128, MOpcode::ANDNPSrr, {use(mask), use(toVector(reg(e)))});
    v = v != no_mreg ? make(RegClass::VR128, MOpcode::ORPSrr, {use(b), use(v)}) : b;
  }
  define(op, fromVector(v, c));
  return true;
}

// Elements of vectors of 64 bits.
void X86InstructionSelector::selectVectorElement(OpId op) {
  bool is_insert = (*f)[op].opc == Opcode::InsertElement;
  OpId vector = f->operand(op, 0), element = is_insert ? f->operand(op, 1) : op;
  std::optional<uint64_t> index = constInt(f->operand(op, is_insert ? 2 : 1));
  const ValueTy element_ty = typeOf(element);
  if (typeOf(vector).in_memory || !element_ty.isScalar() || !index)
    return failType(is_insert ? "insertelement into a" : "extractelement of a", (*f)[vector].type);
  constexpr RegClass c = RegClass::VR128;
  PartTy part = element_ty.parts[0];
  unsigned offset = *index * part.bits;
  if (offset >= 64 || !part.hasExactSize())
    return fail("vector element");
  if (!is_insert) {
    MReg v = toVector(reg(vector));
    if (part.is_fp) {
      if (offset)
        v = make(c, MOpcode::SHUFPSrri, {use(v), use(v), imm(0x55)});
      return define(op, fromVector(v, classOf(part)));
    }
    MReg bits = make(RegClass::GR64, MOpcode::MOVPQIto64rr, {use(v)});
    if (offset)
      bits = make(RegClass::GR64, MOpcode::SHR64ri, {use(bits), imm(offset)});
    return emit(MOpcode::COPY, {definition(result(op)), low(bits, part.is64() ? 8 : 4)});
  }
  if (!part.is_fp && part.bits < 32)
    return fail("small vector element");
  MReg x = part.is_fp ? toVector(reg(element))
                      : make(c, part.is64() ? MOpcode::MOV64toPQIrr : MOpcode::MOVDI2PDIrr, {use(reg(element))});
  Opcode opc = (*f)[vector].opc;
  bool is_poison = opc == Opcode::ConstPoison;
  if (offset)
    x = make(c, MOpcode::UNPCKLPSrr, {use(is_poison ? x : toVector(reg(vector))), use(x)});
  else if (!is_poison && !part.is64())
    x = make(c, MOpcode::MOVSSrr, {use(toVector(reg(vector))), use(fromVector(x, RegClass::FR32))});
  define(op, fromVector(x, RegClass::FR64));
}

void X86InstructionSelector::selectSelect(OpId op) {
  OpId cond = f->operand(op, 0), t = f->operand(op, 1), e = f->operand(op, 2);
  const ValueTy ty = typeOf(op);
  if (m.types[(*f)[cond].type].kind != TypeKind::Int)
    return fail("select of vectors");
  if (ty.in_memory)
    return failType("select of a", (*f)[op].type);
  PartTy part = ty.parts[0];
  bool is_scalar = ty.isScalar(), is64 = part.is64();
  if (is_scalar && part.is_fp && selectFloatSelect(op, part))
    return;
  if (is_scalar && !part.is_fp && part.bits >= 32)
    if (OpId x = matchAbs(op); x != OpId::None)
      return selectAbs(op, reg(x));
  std::optional<uint64_t> ct = is_scalar ? constInt(t) : std::nullopt, ce = is_scalar ? constInt(e) : std::nullopt;
  if (is_scalar && part.bits == 1) {
    if (ct && ce && *ct != *ce) {
      Cond c = condition(cond);
      return setCC(result(op), *ct ? c : invert(c));
    }
    MReg c = reg(cond), r = result(op);
    if (ce && !*ce)
      return emit(alu(AluOp::AND, RR, 1), {definition(r), use(c), use(reg(t))});
    if (ct && *ct) {
      // If `e` is not chosen, it may be poison.
      MReg other = reg(e);
      if (!isZeroOrOne(e))
        other = make(RegClass::GR8, alu(AluOp::AND, RI, 1), {use(other), imm(1)});
      return emit(alu(AluOp::OR, RR, 1), {definition(r), use(c), use(other)});
    }
    MReg a = extend(t, false), b = extend(e, false);
    emit(MOpcode::TEST8rr, {use(c), use(c)});
    MReg x = make(RegClass::GR32, MOpcode::CMOV32rr, {use(b), use(a), imm(uint8_t(CC::NE))});
    return emit(MOpcode::COPY, {definition(r), low(x, 1)});
  }
  if (ct && ce && *ct != *ce) {
    // e + (t - e) * cond, if the product is a shift or part of an address.
    int64_t diff = is64 ? *ct - *ce : int32_t(*ct - *ce);
    bool negates = diff < 0 && diff != INT64_MIN;
    uint64_t magnitude = negates ? -diff : diff, base = negates ? *ct : *ce;
    bool is_lea = magnitude == 3 || magnitude == 5 || magnitude == 9;
    if ((std::has_single_bit(magnitude) || is_lea) && isInt32(base) && isInt32(magnitude)) {
      Cond c = condition(cond);
      MReg b = newReg(RegClass::GR8);
      setCC(b, negates ? invert(c) : c);
      MReg x = make(RegClass::GR32, MOpcode::MOVZX32rr8, {use(b)});
      if (is64)
        x = zeroExtend32(x);
      if (!base)
        return define(op, multiply(x, magnitude, is64));
      if (magnitude <= 9)
        return define(op, leaOf(is_lea ? x : no_mreg, x, is_lea ? magnitude - 1 : magnitude, base, is64));
      x = multiply(x, magnitude, is64);
      return define(op, make(classOf(x), alu(AluOp::ADD, RI, is64 ? 8 : 4), {use(x), imm(int64_t(base))}));
    }
  }
  MReg a[2], b[2];
  MOperand loaded{};
  bool folds_t = false, folds_e = false;
  if (is_scalar && !part.is_fp && part.bits >= 32) {
    folds_e = foldsLoad(e), folds_t = !folds_e && foldsLoad(t);
    if (folds_t || folds_e)
      loaded = mem(loadMem(folds_t ? t : e));
  }
  for (unsigned p = 0; p != ty.num_parts; ++p) {
    a[p] = folds_t ? no_mreg : reg(t, p);
    b[p] = folds_e ? no_mreg : reg(e, p);
  }
  // Comes last, as the operands may need the flags.
  Cond c = condition(cond);
  if (failed())
    return;
  bool swaps = c.combine == Cond::And;
  if (swaps)
    c = invert(c);
  if ((folds_t || folds_e) && c.combine != Cond::One) {
    // Two moves need a register.
    MReg r = make(classOf(part), at(MOpcode::MOV32rm, is64), {loaded});
    (folds_t ? a : b)[0] = r;
    folds_t = folds_e = false;
  }
  if (folds_t || folds_e) {
    CC cc = folds_t ? CC(c.cc) : lamvil::invert(CC(c.cc));
    return emit(at(MOpcode::CMOV32rm, is64),
                {definition(result(op)), use(folds_t ? b[0] : a[0]), loaded, imm(uint8_t(cc))});
  }
  for (unsigned p = 0; p != ty.num_parts; ++p) {
    PartTy pt = ty.parts[p];
    MReg x = b[p], y = a[p], r = result(op, p);
    if (swaps)
      std::swap(x, y);
    if (pt.bits == 1 || pt.size == 16)
      return failType("select of a", (*f)[op].type);
    MOpcode opc = pt.is_fp ? at(MOpcode::CMOV_FR32, pt.size == 8) : at(MOpcode::CMOV32rr, pt.is64());
    if (c.combine != Cond::One)
      x = make(classOf(pt), opc, {use(x), use(y), imm(uint8_t(c.cc2))});
    emit(opc, {definition(r), use(x), use(y), imm(uint8_t(c.cc))});
  }
}

//===----------------------------------------------------------------------===//
// Memory
//===----------------------------------------------------------------------===//

void X86InstructionSelector::load(MReg r, PartTy ty, const MMem &a) {
  if (ty.is_fp) {
    if (ty.size == 16)
      return emit(a.align >= 4 ? MOpcode::MOVAPSrm : MOpcode::MOVUPSrm, {definition(r), mem(a)});
    return emit(ty.size == 4 ? MOpcode::MOVSSrm_alt : MOpcode::MOVSDrm_alt, {definition(r), mem(a)});
  }
  if (ty.bits == 1)
    return emit(MOpcode::MOV8rm, {definition(r), mem(a)});
  auto load_chunk = [&](MReg to, unsigned offset, unsigned size) {
    emit(size == 1   ? MOpcode::MOVZX32rm8
         : size == 2 ? MOpcode::MOVZX32rm16
         : size == 4 ? MOpcode::MOV32rm
                     : MOpcode::MOV64rm,
         {definition(to), mem(offsetMem(a, offset, size))});
  };
  bool is64 = ty.is64();
  if (std::has_single_bit(ty.size) && is64 == (ty.size == 8))
    return load_chunk(r, 0, ty.size);
  // Sizes such as 3 and 6 in pieces.
  MReg value = no_mreg;
  for (unsigned done = 0; done != ty.size;) {
    unsigned n = std::bit_floor(uint8_t(ty.size - done));
    MReg piece = newReg(n == 8 ? RegClass::GR64 : RegClass::GR32);
    load_chunk(piece, done, n);
    if (is64 && n != 8)
      piece = zeroExtend32(piece);
    if (done)
      piece = make(classOf(piece), at(MOpcode::SHL32ri, is64), {use(piece), imm(8 * done)});
    value = value != no_mreg ? make(classOf(piece), at(MOpcode::OR32rr, is64), {use(value), use(piece)}) : piece;
    done += n;
  }
  copy(r, use(value));
}

void X86InstructionSelector::store(OpId v, unsigned part, PartTy ty, const MMem &a) {
  if (std::optional<uint64_t> c = part ? std::nullopt : constInt(v); c && std::has_single_bit(ty.size)) {
    int64_t x = ty.size == 8 ? int64_t(*c) : signExtend(*c, 8 * ty.size);
    if (isInt32(x))
      return emit(at(MOpcode::MOV8mi, log2Of(ty.size)), {mem(a), imm(x)});
  }
  if (const std::optional<MOperand> symbol = addressOperand(v); symbol && !isRequested(v))
    return emit(MOpcode::MOV64mi32, {mem(a), *symbol});
  if ((*f)[v].opc == Opcode::ConstFP && !isRequested(v)) {
    int64_t x = ty.size == 8 ? int64_t(f->constBits(v)) : int32_t(f->constBits(v));
    if (isInt32(x))
      return emit(at(MOpcode::MOV8mi, log2Of(ty.size)), {mem(a), imm(x)});
  }
  if (ty.is_fp)
    return emit(ty.size == 4   ? MOpcode::MOVSSmr
                : ty.size == 8 ? MOpcode::MOVSDmr
                : a.align >= 4 ? MOpcode::MOVAPSmr
                               : MOpcode::MOVUPSmr,
                {mem(a), use(reg(v, part))});
  if (std::has_single_bit(ty.size))
    return emit(at(MOpcode::MOV8mr, log2Of(ty.size)), {mem(a), part ? low(reg(v, part), ty.size) : low(v, ty.size)});
  MReg r = reg(v, part);
  bool is64 = classOf(r) == RegClass::GR64;
  for (unsigned done = 0; done != ty.size;) {
    unsigned n = std::bit_floor(uint8_t(ty.size - done));
    MReg piece = done ? make(classOf(r), at(MOpcode::SHR32ri, is64), {use(r), imm(8 * done)}) : r;
    emit(at(MOpcode::MOV8mr, log2Of(n)), {mem(offsetMem(a, done, n)), low(piece, n)});
    done += n;
  }
}

MReg X86InstructionSelector::loadChunk(const MMem &a) {
  MOperand m = mem(a);
  switch (a.size) {
  case 16:
    return make(RegClass::VR128, a.align >= 4 ? MOpcode::MOVAPSrm : MOpcode::MOVUPSrm, {m});
  case 8:
    return make(RegClass::GR64, MOpcode::MOV64rm, {m});
  case 4:
    return make(RegClass::GR32, MOpcode::MOV32rm, {m});
  default:
    return make(RegClass::GR32, a.size == 2 ? MOpcode::MOVZX32rm16 : MOpcode::MOVZX32rm8, {m});
  }
}

void X86InstructionSelector::storeChunk(MReg r, const MMem &a) {
  if (a.size == 16)
    return emit(a.align >= 4 ? MOpcode::MOVAPSmr : MOpcode::MOVUPSmr, {mem(a), use(r)});
  emit(at(MOpcode::MOV8mr, log2Of(a.size)), {mem(a), low(r, a.size)});
}

void X86InstructionSelector::copyMemory(const MMem &to, const MMem &from, uint64_t size) {
  // All loads come first, so the two may overlap.
  assert(size <= max_copy);
  MReg regs[16];
  unsigned n = 0;
  forEachChunk(size, [&](uint64_t offset, uint64_t bytes) { regs[n++] = loadChunk(offsetMem(from, offset, bytes)); });
  n = 0;
  forEachChunk(size, [&](uint64_t offset, uint64_t bytes) { storeChunk(regs[n++], offsetMem(to, offset, bytes)); });
}

// memcpy, memmove and memset of a constant, small size.
bool X86InstructionSelector::selectSmallMemory(const CallInfo &call, std::span<const OpId> args) {
  std::optional<uint64_t> size = constInt(args[2]);
  bool is_set = call.kind == Intrinsic::Memset;
  // The limits are those of clang.
  const unsigned max_chunks = (is_set ? 16 : 8) / (m.functions[f->index].optimizes_size ? 2 : 1);
  const unsigned chunk_size = m.no_sse ? 8 : 16;
  if (!size || *size > max_chunks * chunk_size)
    return false;
  if (!*size)
    return true;
  bool is_volatile = args.size() > 3 && constInt(args[3]) == 1;
  MMem to = address(args[0], 0, call.dst_align, is_volatile);
  if (!is_set) {
    copyMemory(to, address(args[1], 0, call.src_align, is_volatile), *size);
    return true;
  }
  std::optional<uint64_t> c = constInt(args[1]);
  if (!c && (*f)[args[1]].opc == Opcode::ConstPoison)
    return true;
  uint64_t bytes = c ? *c * 0x0101010101010101 : 0;
  MReg wide = no_mreg, vector = no_mreg;
  // Stores of a register are 4 bytes shorter than those of a zero.
  if (!c || (*c && *size >= 8) || (m.no_sse && *size >= 24)) {
    wide = c ? intConstant(bytes, true)
             : make(RegClass::GR64, MOpcode::IMUL64rr,
                    {use(extend(args[1], false, 64)), use(intConstant(0x0101010101010101, true))});
  }
  if (*size >= 16 && !m.no_sse) {
    if (c && !*c) {
      vector = make(RegClass::VR128, MOpcode::V_SET0, {});
    } else {
      vector = make(RegClass::VR128, MOpcode::MOV64toPQIrr, {use(wide)});
      vector = make(RegClass::VR128, MOpcode::PUNPCKLQDQrr, {use(vector), use(vector)});
    }
  }
  forEachChunk(*size, [&](uint64_t offset, uint64_t n) {
    MMem a = offsetMem(to, offset, n);
    if (n == 16)
      return storeChunk(vector, a);
    if (wide != no_mreg)
      return storeChunk(wide, a);
    int64_t x = signExtend(bytes, 8 * n);
    if (!isInt32(x))
      return fail("memset");
    emit(at(MOpcode::MOV8mi, log2Of(n)), {mem(a), imm(x)});
  });
  return true;
}

void X86InstructionSelector::selectLoad(OpId op) {
  const Op &def = (*f)[op];
  const ValueTy ty = typeOf(op);
  if (ty.in_memory)
    return failType("load of a", def.type);
  MMem a = address(f->operand(op, 0), ty.size, def.flags & AlignMask, def.flags & Volatile);
  for (unsigned p = 0; p != ty.num_parts; ++p)
    if (regOf(op, p) || def.flags & Volatile)
      load(result(op, p), ty.parts[p], offsetMem(a, ty.offsets[p], ty.parts[p].size));
}

// An operation on memory in place: store (op (load p), x), p.
bool X86InstructionSelector::selectUpdate(OpId op) {
  OpId v = f->operand(op, 0), p = f->operand(op, 1);
  const Op &op_v = (*f)[v];
  if ((*f)[op].flags & Volatile || !f->hasOneUse(v) || op_v.block != (*f)[op].block || op_v.numOperands() != 2 ||
      !typeOf(v).isScalar())
    return false;
  PartTy ty = typeOf(v).parts[0];
  if (ty.is_fp || !ty.hasExactSize())
    return false;
  AluOp alu_op = AluOp::ADD;
  MOpcode shift = MOpcode::ADD8rr;
  switch (op_v.opc) {
  case Opcode::Add:
    break;
  case Opcode::Sub:
    alu_op = AluOp::SUB;
    break;
  case Opcode::And:
    alu_op = AluOp::AND;
    break;
  case Opcode::Or:
    alu_op = AluOp::OR;
    break;
  case Opcode::Xor:
    alu_op = AluOp::XOR;
    break;
  case Opcode::Shl:
    shift = MOpcode::SHL8mi;
    break;
  case Opcode::LShr:
    shift = MOpcode::SHR8mi;
    break;
  case Opcode::AShr:
    shift = MOpcode::SAR8mi;
    break;
  default:
    return false;
  }
  OpId l = f->operand(v, 0), r = f->operand(v, 1);
  auto is_target = [&](OpId x) { return (*f)[x].opc == Opcode::Load && f->operand(x, 0) == p && foldsLoad(x); };
  bool is_shift = shift != MOpcode::ADD8rr;
  if (!is_target(l)) {
    if (is_shift || !is_target(r))
      return false;
    // 0 - x is the only other way round.
    if (alu_op == AluOp::SUB) {
      if (constInt(l) != 0)
        return false;
      emit(at(MOpcode::NEG8m, log2Of(ty.size)), {mem(address(p, ty.size, (*f)[op].flags & AlignMask))});
      return true;
    }
    std::swap(l, r);
  }
  std::optional<uint64_t> bits = constInt(r);
  if (is_shift && !bits)
    return false;
  MOperand a = mem(address(p, ty.size, (*f)[op].flags & AlignMask));
  unsigned n = log2Of(ty.size);
  if (is_shift) {
    emit(at(shift, n), {a, imm(*bits & (ty.bits - 1))});
    return true;
  }
  if (std::optional<int64_t> c = immOperand(r, ty.is64())) {
    int64_t x = *c;
    if (alu_op == AluOp::SUB && isInt32(-x))
      alu_op = AluOp::ADD, x = -x;
    if (alu_op == AluOp::ADD && (x == 1 || x == -1))
      emit(at(x == 1 ? MOpcode::INC8m : MOpcode::DEC8m, n), {a});
    else if (alu_op == AluOp::XOR && x == -1)
      emit(at(MOpcode::NOT8m, n), {a});
    else
      emit(alu(alu_op, MI, ty.size), {a, imm(x)});
    return true;
  }
  emit(alu(alu_op, MR, ty.size), {a, low(r, ty.size)});
  return true;
}

void X86InstructionSelector::selectStore(OpId op) {
  const Op &op_i = (*f)[op];
  OpId v = f->operand(op, 0);
  Opcode opc = (*f)[v].opc;
  if (!(op_i.flags & Volatile) && opc == Opcode::ConstPoison)
    return;
  if (selectUpdate(op))
    return;
  const ValueTy ty = typeOf(v);
  if (ty.in_memory && opc == Opcode::ConstNull) {
    if (ty.size > 128)
      return failType("store of a", (*f)[v].type);
    MMem a = address(f->operand(op, 1), ty.size, op_i.flags & AlignMask, op_i.flags & Volatile);
    MReg zero = no_mreg;
    if (m.no_sse && ty.size >= 24)
      zero = intConstant(0, true);
    else if (!m.no_sse && ty.size >= 16)
      zero = make(RegClass::VR128, MOpcode::V_SET0, {});
    return forEachChunk(ty.size, [&](uint64_t offset, uint64_t n) {
      MMem at_n = offsetMem(a, offset, n);
      if (n == 16 || (m.no_sse && zero != no_mreg))
        storeChunk(zero, at_n);
      else
        emit(at(MOpcode::MOV8mi, log2Of(n)), {mem(at_n), imm(0)});
    });
  }
  if (ty.in_memory)
    return failType("store of a", (*f)[v].type);
  MMem a = address(f->operand(op, 1), ty.size, op_i.flags & AlignMask, op_i.flags & Volatile);
  if (opc == Opcode::ExtractElement && ty.size == 8 && !isRequested(v) && constInt(f->operand(v, 1)) == 1 &&
      isVector128(f->operand(v, 0)))
    return emit(MOpcode::MOVHPDmr, {mem(a), use(reg(f->operand(v, 0)))});
  for (unsigned p = 0; p != ty.num_parts; ++p) {
    Opcode part = (*f)[resolve(v, p).v].opc;
    if (ty.num_parts > 1 && part == Opcode::ConstPoison && !(op_i.flags & Volatile))
      continue;
    store(v, p, ty.parts[p], offsetMem(a, ty.offsets[p], ty.parts[p].size));
  }
}

void X86InstructionSelector::selectGEP(OpId op) {
  MMem a;
  OpId index = f->operand(op, 1);
  uint32_t scale = (*f)[op].extra;
  if (std::optional<uint64_t> c = constInt(index)) {
    if (!addDisp(a, int64_t(*c) * scale)) {
      MReg disp = intConstant(int64_t(*c) * scale, true);
      return emit(MOpcode::ADD64rr, {definition(result(op)), use(reg(f->operand(op, 0))), use(disp)});
    }
  } else {
    // A negative index needs a subtraction, where that is not `neg` and `lea` with a scale.
    const Op &def = (*f)[index];
    if (def.opc == Opcode::Sub && f->hasOneUse(index) && constInt(f->operand(index, 0)) == 0 &&
        (scale == 1 || scale > 8 || !std::has_single_bit(scale))) {
      const MReg distance = multiply(reg(f->operand(index, 1)), scale, true);
      return emit(MOpcode::SUB64rr, {definition(result(op)), use(reg(f->operand(op, 0))), use(distance)});
    }
    matchIndex(index, scale, a);
  }
  matchAddress(f->operand(op, 0), a);
  define(op, lea(a));
}

void X86InstructionSelector::selectDynamicAlloca(OpId op) {
  const Op &op_i = (*f)[op];
  uint64_t size = m.types[TypeId(op_i.extra)].size;
  uint64_t align = std::max(uint64_t(1) << (op_i.flags & AlignMask), uint64_t(16));
  if (size > 1u << 28 || align > 1u << 28)
    return fail("dynamic alloca");
  MReg bytes =
      op_i.numOperands() ? multiply(extend(f->operand(op, 0), false, 64), size, true) : intConstant(size, true);
  constexpr RegClass c = RegClass::GR64;
  MReg sp = make(c, MOpcode::COPY, {use(RSP)});
  sp = make(c, MOpcode::SUB64rr, {use(sp), use(bytes)});
  sp = make(c, alu(AluOp::AND, RI, 8), {use(sp), imm(-int64_t(align))});
  copy(RSP, use(sp));
  copy(result(op), use(sp));
}

//===----------------------------------------------------------------------===//
// Intrinsics
//===----------------------------------------------------------------------===//

// The sign of -x: `x` is chosen if it is set, and 0 is both.
void X86InstructionSelector::selectAbs(OpId op, MReg x) {
  RegClass c = classOf(x);
  MReg negative = make(c, at(MOpcode::NEG32r, c == RegClass::GR64), {use(x)});
  define(op, make(c, at(MOpcode::CMOV32rr, c == RegClass::GR64), {use(negative), use(x), imm(uint8_t(CC::S))}));
}

// x if `op` is x < 0 ? -x : x; else None.
OpId X86InstructionSelector::matchAbs(OpId op) {
  const Op &cmp = (*f)[opOf(f->operand(op, 0))];
  OpId t = f->operand(op, 1), e = f->operand(op, 2);
  if (cmp.opc != Opcode::ICmp)
    return OpId::None;
  OpId x = f->operand(opOf(f->operand(op, 0)), 0);
  std::optional<uint64_t> c = constInt(f->operand(opOf(f->operand(op, 0)), 1));
  if (!c || (t != x && e != x))
    return OpId::None;
  // It does not matter what 0 becomes.
  Pred p = getPred(cmp);
  int64_t bound = signExtend(*c, typeOf(x).parts[0].bits);
  bool if_negative = p == Pred::SLT && (bound == 0 || bound == 1);
  if (!if_negative && !(p == Pred::SGT && (bound == 0 || bound == -1)))
    return OpId::None;
  const OpId negative = if_negative ? t : e;
  const Op &neg = (*f)[negative];
  bool is_abs = (if_negative ? e : t) == x && neg.opc == Opcode::Sub && f->operand(negative, 1) == x &&
                constInt(f->operand(negative, 0)) == 0;
  return is_abs ? x : OpId::None;
}

InstructionSelector::Cond X86InstructionSelector::selectOverflow(OpId op) {
  Intrinsic kind = m.calls[(*f)[op].extra].kind;
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  bool is_signed =
      kind == Intrinsic::SAddOverflow || kind == Intrinsic::SSubOverflow || kind == Intrinsic::SMulOverflow;
  bool is_add = kind == Intrinsic::SAddOverflow || kind == Intrinsic::UAddOverflow;
  bool is_mul = kind == Intrinsic::SMulOverflow || kind == Intrinsic::UMulOverflow;
  PartTy ty = scalarTy(l);
  if (failed())
    return {};
  bool is64 = ty.is64();
  AluOp alu_op = is_add ? AluOp::ADD : AluOp::SUB;
  if (ty.isNarrow()) {
    // Compute in 64 bits; it overflows if extending the result changes it.
    if (ty.bits > 32 || ty.bits == 1) {
      fail("overflow intrinsic type");
      return {};
    }
    MReg a = extend(l, is_signed, 64), b = extend(r, is_signed, 64);
    a = make(RegClass::GR64, is_mul ? MOpcode::IMUL64rr : alu(alu_op, RR, 8), {use(a), use(b)});
    MReg low_half = make(RegClass::GR32, MOpcode::COPY, {use(a, SubReg::Low32)});
    if (regOf(op))
      copy(result(op, 0), use(low_half));
    MReg back = extend(low_half, ty, is_signed, 64);
    emit(alu(AluOp::CMP, RR, 8), {use(back), use(a)});
    return {Cond::One, CC::NE};
  }
  if (is_mul && !is_signed) {
    // mul sets OF if the high half of the product is not zero.
    copy(RAX, use(reg(l)));
    emit(at(MOpcode::MUL8r, log2Of(ty.size)), {use(reg(r))});
    copy(result(op, 0), use(RAX));
    return {Cond::One, CC::O};
  }
  MReg res = result(op, 0);
  if (is_mul) {
    emit(at(MOpcode::IMUL32rr, is64), {definition(res), use(reg(l)), use(reg(r))});
    return {Cond::One, CC::O};
  }
  if (std::optional<int64_t> c = immOperand(r, is64)) {
    emit(alu(alu_op, RI, ty.size), {definition(res), use(reg(l)), imm(*c)});
  } else if (foldsLoad(r)) {
    MOperand a = mem(loadMem(r));
    emit(alu(alu_op, RM, ty.size), {definition(res), use(reg(l)), a});
  } else {
    emit(alu(alu_op, RR, ty.size), {definition(res), use(reg(l)), use(reg(r))});
  }
  return {Cond::One, is_signed ? CC::O : CC::B};
}

// The number of the highest bit: 31 - __builtin_clz(x), or 63 ^ __builtin_clzl(x). Returns false if it is something
// else.
bool X86InstructionSelector::selectHighestBit(OpId op, PartTy ty) {
  const bool is_sub = (*f)[op].opc == Opcode::Sub;
  OpId zeros = f->operand(op, is_sub);
  if ((*f)[zeros].opc == Opcode::Trunc && f->hasOneUse(zeros))
    zeros = f->operand(zeros, 0);
  const Op &def = (*f)[zeros];
  if (ty.bits < 32 || def.opc != Opcode::Call || m.calls[def.extra].kind != Intrinsic::Ctlz || !f->hasOneUse(zeros))
    return false;
  const OpId x = f->operand(zeros, 0);
  const unsigned bits = m.types[(*f)[x].type].bits;
  if ((bits != 32 && bits != 64) || constInt(f->operand(op, !is_sub)) != bits - 1 ||
      constInt(f->operand(zeros, 1)) != 1)
    return false;
  const RegClass c = bits == 64 ? RegClass::GR64 : RegClass::GR32;
  const MReg n = make(c, at(MOpcode::BSR32rr, bits == 64), {use(make(c, MOpcode::IMPLICIT_DEF, {})), use(reg(x))});
  emit(MOpcode::COPY, {definition(result(op)), low(n, ty.is64() ? 8 : 4)});
  return true;
}

void X86InstructionSelector::selectBitCount(OpId op, bool is_leading, std::span<const OpId> args) {
  PartTy ty = scalarTy(args[0]);
  if (failed())
    return;
  bool is64 = ty.is64();
  unsigned width = is64 ? 64 : 32;
  // Without a result for 0, any will do.
  bool is_defined = constInt(args[1]) != 1;
  RegClass c = is64 ? RegClass::GR64 : RegClass::GR32;
  auto fallback = [&](unsigned n) { return is_defined ? intConstant(n, is64) : make(c, MOpcode::IMPLICIT_DEF, {}); };
  if (!is_leading) {
    MReg x = reg(args[0]);
    if (ty.bits == 1)
      x = extend(args[0], false);
    if (ty.bits != width) {
      // Stop at the bit above the type.
      x = ty.bits > 31 ? make(c, MOpcode::OR64rr, {use(x), use(intConstant(uint64_t(1) << ty.bits, true))})
                       : make(c, alu(AluOp::OR, RI, 4), {use(x), imm(int64_t(1) << ty.bits)});
      is_defined = false;
    }
    if (has(x86_bmi))
      return define(op, make(c, at(MOpcode::TZCNT32rr, is64), {use(x)}));
    return define(op, make(c, at(MOpcode::BSF32rr, is64), {use(fallback(width)), use(x)}));
  }
  MReg x = extend(args[0], false, width);
  if (has(x86_lzcnt)) {
    const MReg n = make(c, at(MOpcode::LZCNT32rr, is64), {use(x)});
    return define(op, ty.bits == width ? n : make(c, alu(AluOp::SUB, RI, width / 8), {use(n), imm(width - ty.bits)}));
  }
  // xor turns -1 into the width of the type if this is a mask, and x86 has bsr.
  MReg n = make(c, at(MOpcode::BSR32rr, is64), {use(fallback(2 * width - 1)), use(x)});
  n = make(c, alu(AluOp::XOR, RI, width / 8), {use(n), imm(width - 1)});
  if (ty.bits != width)
    n = make(c, alu(AluOp::ADD, RI, width / 8), {use(n), imm(int64_t(ty.bits) - width)});
  define(op, n);
}

void X86InstructionSelector::selectPopCount(OpId op, OpId v) {
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  bool is64 = ty.is64();
  RegClass c = is64 ? RegClass::GR64 : RegClass::GR32;
  unsigned size = is64 ? 8 : 4;
  if (has(x86_popcnt)) {
    const bool is_mem = ty.hasExactSize() && ty.size == size && foldsLoad(v);
    return emit(at(MOpcode::POPCNT32rr, 2 * is_mem + is64),
                {definition(result(op)), is_mem ? mem(loadMem(v)) : use(extend(v, false, 8 * size))});
  }
  MReg x = extend(v, false, 8 * size);
  // Add up neighboring fields of 1, 2 and 4 bits, then all bytes.
  auto shifted = [&](MReg r, unsigned n) { return make(c, at(MOpcode::SHR32ri, is64), {use(r), imm(n)}); };
  auto masked = [&](MReg r, uint64_t mask) {
    if (!is64)
      return make(c, MOpcode::AND32ri, {use(r), imm(int32_t(mask))});
    return make(c, MOpcode::AND64rr, {use(r), use(intConstant(mask, true))});
  };
  auto binary = [&](AluOp o, MReg a, MReg b) { return make(c, alu(o, RR, size), {use(a), use(b)}); };
  x = binary(AluOp::SUB, x, masked(shifted(x, 1), 0x5555555555555555));
  MReg low_fields = masked(x, 0x3333333333333333);
  x = binary(AluOp::ADD, masked(shifted(x, 2), 0x3333333333333333), low_fields);
  x = masked(binary(AluOp::ADD, x, shifted(x, 4)), 0x0f0f0f0f0f0f0f0f);
  define(op, shifted(multiply(x, 0x0101010101010101, is64), 8 * size - 8));
}

void X86InstructionSelector::selectFunnelShift(OpId op, bool is_left, std::span<const OpId> args) {
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  if (args[0] == args[1] && ty.hasExactSize())
    return rotate(op, args[0], args[2], is_left);
  std::optional<uint64_t> c = constInt(args[2]);
  if (c)
    *c %= ty.bits;
  if (ty.isNarrow())
    return fail("funnel shift");
  bool is64 = ty.is64();
  MReg to = reg(args[!is_left]), from = reg(args[is_left]);
  if (c)
    return !*c ? copy(result(op), use(to))
               : emit(at(is_left ? MOpcode::SHLD32rri8 : MOpcode::SHRD32rri8, is64),
                      {definition(result(op)), use(to), use(from), imm(*c)});
  shiftCount(args[2], ty.bits);
  emit(at(is_left ? MOpcode::SHLD32rrCL : MOpcode::SHRD32rrCL, is64), {definition(result(op)), use(to), use(from)});
}

// The classes are ranges of the bits of a number. In LLVM's mask they are
// signaling and quiet NaN, negative infinity, normal, subnormal and zero, then
// positive zero, subnormal, normal and infinity.
void X86InstructionSelector::selectFPClass(OpId op, OpId v, unsigned mask) {
  PartTy ty = scalarTy(v);
  if (failed())
    return;
  static constexpr uint8_t classes[] = {6, 7, 8, 9, 0, 1, 5, 4, 3, 2, 0, 1};
  bool is64 = ty.size == 8;
  unsigned mantissa = is64 ? 52 : 23;
  uint64_t sign = uint64_t(1) << (ty.bits - 1), infinity = sign - (uint64_t(1) << mantissa);
  // The first number of each class; for negative numbers, plus sign.
  const uint64_t begin[] = {
      0, 1, uint64_t(1) << mantissa, infinity, infinity + 1, infinity + (uint64_t(1) << (mantissa - 1)), sign};
  auto is_wanted = [&](unsigned i) { return mask >> classes[i] & 1; };
  bool ignores_sign = true;
  for (unsigned i = 0; i != 6; ++i)
    ignores_sign &= is_wanted(i) == is_wanted(i + 6);
  RegClass c = is64 ? RegClass::GR64 : RegClass::GR32;
  auto binary = [&](AluOp o, MReg a, uint64_t b) {
    return make(c, alu(o, RR, ty.size), {use(a), use(intConstant(is64 ? b : int32_t(b), is64))});
  };
  MReg x = make(c, is64 ? MOpcode::MOVSDto64rr : MOpcode::MOVSS2DIrr, {use(reg(v))}), res = no_mreg;
  if (ignores_sign)
    x = binary(AluOp::AND, x, sign - 1);
  unsigned count = ignores_sign ? 6 : 12;
  auto begin_of = [&](unsigned i) { return begin[i % 6] + (i >= 6 ? sign : 0); };
  for (unsigned i = 0; i != count;) {
    if (!is_wanted(i)) {
      ++i;
      continue;
    }
    uint64_t first = begin_of(i);
    while (i != count && is_wanted(i))
      ++i;
    uint64_t last = (i == count ? (ignores_sign ? sign : 2 * sign) : begin_of(i)) - 1;
    // first <= x <= last
    MReg t = first ? binary(AluOp::ADD, x, 0 - first) : x;
    MReg limit = intConstant(is64 ? last - first : int32_t(last - first), is64);
    emit(alu(AluOp::CMP, RR, ty.size), {use(t), use(limit)});
    MReg b = make(RegClass::GR8, MOpcode::SETCCr, {imm(uint8_t(CC::BE))});
    res = res != no_mreg ? make(RegClass::GR8, alu(AluOp::OR, RR, 1), {use(res), use(b)}) : b;
  }
  define(op, res != no_mreg ? res : make(RegClass::GR8, MOpcode::MOV8ri, {imm(0)}));
}

void X86InstructionSelector::selectRound(OpId op, Intrinsic kind, OpId v) {
  const char *name = kind == Intrinsic::Floor ? "floor" : kind == Intrinsic::Ceil ? "ceil" : "trunc";
  if ((*f)[v].opc != Opcode::ConstFP)
    return callMath(name, {&v, 1}, op);
  // Programs with constants link without the library.
  auto round = [&](auto x) {
    return kind == Intrinsic::Floor ? std::floor(x) : kind == Intrinsic::Ceil ? std::ceil(x) : std::trunc(x);
  };
  PartTy ty = scalarTy(v);
  uint64_t bits = f->constBits(v);
  bits = ty.size == 8 ? std::bit_cast<uint64_t>(round(std::bit_cast<double>(bits)))
                      : std::bit_cast<uint32_t>(round(std::bit_cast<float>(uint32_t(bits))));
  load(result(op), ty, constantMem(bits, 0, ty.size));
}

// The first word of a thread's block is its own address.
static constexpr MMem thread_pointer{.segment = Segment::FS, .align = 3, .is_invariant = true, .size = 8};

void X86InstructionSelector::selectThreadLocalAddress(OpId op, OpId v) {
  if ((*f)[v].opc != Opcode::ConstSymbol || f->symbolOffset(v))
    return fail("thread-local address");
  uint32_t symbol = (*f)[v].extra;
  constexpr RegClass c = RegClass::GR64;
  switch (m.symbols[symbol].tls) {
  case TLSModel::None:
    return fail("thread-local address");
  case TLSModel::GeneralDynamic:
    out->has_calls = true;
    out->tls_get_addr = librarySymbol("__tls_get_addr");
    emit(MOpcode::TLS_addr64, {mem({.base_kind = MMem::Symbol, .reloc = Reloc::TLSGD, .base = symbol})});
    return copy(result(op), use(RAX));
  case TLSModel::LocalExec: {
    MReg r = make(c, MOpcode::MOV64rm, {mem(thread_pointer)});
    // The register is the only one of the address.
    return emit(MOpcode::LEA64r,
                {definition(result(op)),
                 mem({.base_kind = MMem::Symbol, .reloc = Reloc::TPOFF32, .base = symbol, .index = r})});
  }
  case TLSModel::InitialExec: {
    MReg r = make(c, MOpcode::MOV64rm, {mem(thread_pointer)});
    return emit(MOpcode::ADD64rm, {definition(result(op)), use(r),
                                   mem({.base_kind = MMem::Symbol,
                                        .reloc = Reloc::GOTTPOFF,
                                        .base = symbol,
                                        .align = 3,
                                        .is_invariant = true,
                                        .size = 8})});
  }
  }
}

void X86InstructionSelector::selectVaStart(OpId list) {
  unsigned num_gp = 0, num_fp = 0;
  for (const ABIPart &p : argsOf(sig))
    if (p.reg != NoReg)
      ++(isXMM(p.reg) ? num_fp : num_gp);
  if (reg_save_area == ~0u)
    reg_save_area = frameObject(176, 4);
  uint32_t rest = out->frame.push({.size = 8, .align = 3, .is_fixed = true, .offset = sig.stack_size});
  MMem a = address(list, 0, 3);
  emit(MOpcode::MOV32mi, {mem(offsetMem(a, 0, 4)), imm(num_gp * 8)});
  emit(MOpcode::MOV32mi, {mem(offsetMem(a, 4, 4)), imm(48 + num_fp * 16)});
  storeChunk(lea(frameMem(rest, 0, 0)), offsetMem(a, 8, 8));
  storeChunk(lea(frameMem(reg_save_area, 0, 0)), offsetMem(a, 16, 8));
}

void X86InstructionSelector::selectAtomic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  if (call.kind == Intrinsic::Fence) {
    // Other fences only constrain the compiler.
    if (call.atomic.is_seq_cst)
      emit(MOpcode::MFENCE, {});
    return;
  }
  if (call.atomic.is_unaligned)
    return fail("atomic alignment");
  bool is_store = call.kind == Intrinsic::AtomicStore, is_load = call.kind == Intrinsic::AtomicLoad;
  OpId p = args[is_store], v = is_store ? args[0] : is_load ? op : args[1];
  PartTy ty = scalarTy(v);
  if (failed())
    return;
  if (!std::has_single_bit(ty.size))
    return fail("atomic type");
  unsigned size = ty.size, n = log2Of(size);
  // Like volatile accesses, atomic ones are neither moved nor merged.
  MMem a = address(p, size, n, /*is_volatile=*/true);
  RegClass c = size == 1 ? RegClass::GR8 : size == 2 ? RegClass::GR16 : classOf({ty.size, uint8_t(8 * size), false});
  auto define_int = [&](MReg r) {
    if (regOf(op))
      define(op, size < 4 ? make(RegClass::GR32, MOpcode::ANYEXT, {use(r)}) : r);
  };
  switch (call.kind) {
  case Intrinsic::AtomicLoad:
    return load(result(op), ty, a);
  case Intrinsic::AtomicStore: {
    if (!call.atomic.is_seq_cst)
      return store(v, 0, ty, a);
    MOperand x;
    if (ty.is_fp)
      x = use(make(c, size == 4 ? MOpcode::MOVSS2DIrr : MOpcode::MOVSDto64rr, {use(reg(v))}));
    else
      x = ty.bits % 8 && ty.bits != 1 ? low(extend(v, false, size == 8 ? 64 : 32), size) : low(v, size);
    make(c, at(MOpcode::XCHG8rm, n), {x, mem(a)});
    return;
  }
  case Intrinsic::AtomicRMW: {
    AtomicOp kind = call.atomic.op;
    if (ty.is_fp || ty.bits % 8)
      return fail("atomicrmw");
    if (kind == AtomicOp::Xchg)
      return define_int(make(c, at(MOpcode::XCHG8rm, n), {low(v, size), mem(a)}));
    if (!isRequested(op)) {
      struct Locked {
        MOpcode mr, mi;
      };
      std::optional<Locked> opc;
      switch (kind) {
      case AtomicOp::Add:
        opc = {MOpcode::LOCK_ADD8mr, MOpcode::LOCK_ADD8mi};
        break;
      case AtomicOp::Sub:
        opc = {MOpcode::LOCK_SUB8mr, MOpcode::LOCK_SUB8mi};
        break;
      case AtomicOp::And:
        opc = {MOpcode::LOCK_AND8mr, MOpcode::LOCK_AND8mi};
        break;
      case AtomicOp::Or:
        opc = {MOpcode::LOCK_OR8mr, MOpcode::LOCK_OR8mi};
        break;
      case AtomicOp::Xor:
        opc = {MOpcode::LOCK_XOR8mr, MOpcode::LOCK_XOR8mi};
        break;
      default:
        break;
      }
      if (opc) {
        std::optional<int64_t> x = immOperand(v, ty.is64());
        return x ? emit(at(opc->mi, n), {mem(a), imm(*x)}) : emit(at(opc->mr, n), {mem(a), low(v, size)});
      }
    }
    if (kind != AtomicOp::Add && kind != AtomicOp::Sub)
      return fail("atomicrmw");
    MOperand x = low(v, size);
    if (kind == AtomicOp::Sub) {
      MReg r = reg(v);
      x = low(make(classOf(r), at(MOpcode::NEG32r, ty.is64()), {use(r)}), size);
    }
    return define_int(make(c, at(MOpcode::LXADD8, n), {x, mem(a)}));
  }
  default: {
    if (ty.is_fp || ty.bits % 8)
      return fail("cmpxchg");
    MOperand expected = low(v, size), next = low(args[2], size);
    emit(MOpcode::COPY, {definition(RAX), expected});
    emit(at(MOpcode::LCMPXCHG8, n), {mem(a), next});
    bool needs_old = regOf(op);
    MReg old = needs_old ? make(c, MOpcode::COPY, {use(RAX)}) : no_mreg;
    if (regOf(op, 1))
      setCC(result(op, 1), {Cond::One, CC::E});
    if (needs_old)
      size < 4 ? emit(MOpcode::ANYEXT, {definition(result(op)), use(old)}) : copy(result(op), use(old));
    return;
  }
  }
}

void X86InstructionSelector::selectIntrinsic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  const TypeId type = (*f)[op].type;
  auto packed = [&](MOpcode opc) {
    bool is_mem;
    const MOperand v = vectorOperand(args[0], is_mem);
    emit(at(opc, is_mem), {definition(result(op)), v});
  };
  auto convert_first = [&](MOpcode opc, RegClass from) {
    const MReg v = fromVector(reg(args[0]), from);
    emit(at(opc, m.types[type].bits == 64 ? 4 : 0), {definition(result(op)), use(v)});
  };
  if (const int mode = roundingMode(call.kind);
      mode >= 0 && has(x86_sse41) && m.types[type].bits <= 64 && (*f)[args[0]].opc != Opcode::ConstFP) {
    const bool is64 = scalarTy(op).size == 8;
    return emit(at(MOpcode::ROUNDSSri, is64), {definition(result(op)), use(reg(args[0])), imm(mode)});
  }
  if (call.kind == Intrinsic::Floor || call.kind == Intrinsic::Ceil || call.kind == Intrinsic::FTrunc)
    return selectRound(op, call.kind, args[0]);
  switch (call.kind) {
  case Intrinsic::Sqrt: {
    bool is64 = scalarTy(op).size == 8;
    return failed() ? void() : emit(at(MOpcode::SQRTSSr, is64), {definition(result(op)), use(reg(args[0]))});
  }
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
                       args.first(3), op, type);
  case Intrinsic::IsConstant: {
    Opcode opc = (*f)[args[0]].opc;
    return emit(MOpcode::MOV8ri, {definition(result(op)),
                                  imm(opc == Opcode::ConstInt || opc == Opcode::ConstFP || opc == Opcode::ConstNull)});
  }
  case Intrinsic::PtrMask:
    return scalarTy(args[1]).bits == 64 ? selectALU(op, i64, AluOp::AND) : fail("intrinsic");
  case Intrinsic::SAddOverflow:
  case Intrinsic::UAddOverflow:
  case Intrinsic::SSubOverflow:
  case Intrinsic::USubOverflow:
  case Intrinsic::SMulOverflow:
  case Intrinsic::UMulOverflow: {
    if (!isOverflow(op))
      return fail("overflow intrinsic type");
    Cond c = selectOverflow(op);
    if (regOf(op, 1))
      setCC(result(op, 1), c);
    return;
  }
  case Intrinsic::Abs: {
    const PartTy ty = scalarTy(op);
    if (!failed())
      selectAbs(op, extend(args[0], /*is_signed=*/true, ty.is64() ? 64 : 32));
    return;
  }
  case Intrinsic::Ctlz:
  case Intrinsic::Cttz:
    return selectBitCount(op, call.kind == Intrinsic::Ctlz, args);
  case Intrinsic::Ctpop:
    return selectPopCount(op, args[0]);
  case Intrinsic::Bswap: {
    PartTy ty = scalarTy(op);
    if (failed())
      return;
    bool is64 = ty.is64();
    unsigned width = is64 ? 64 : 32;
    MReg r = make(classOf(ty), at(MOpcode::BSWAP32r, is64), {use(reg(args[0]))});
    if (ty.bits != width)
      r = make(classOf(ty), at(MOpcode::SHR32ri, is64), {use(r), imm(width - ty.bits)});
    return define(op, r);
  }
  case Intrinsic::Fshl:
  case Intrinsic::Fshr:
    return selectFunnelShift(op, call.kind == Intrinsic::Fshl, args);
  case Intrinsic::TypeIdFor: {
    const char *error = nullptr;
    int32_t number = out->catchType(*f, args[0], error);
    return error ? fail(error) : emit(MOpcode::MOV32ri, {definition(result(op)), imm(number)});
  }
  case Intrinsic::Trap:
    return emit(MOpcode::TRAP, {});
  case Intrinsic::DebugTrap:
    return emit(MOpcode::INT3, {});
  case Intrinsic::Pause:
    return emit(MOpcode::PAUSE, {});
  case Intrinsic::PMovMskB:
    return emit(MOpcode::PMOVMSKBrr, {definition(result(op)), use(reg(args[0]))});
  case Intrinsic::SMulH:
  case Intrinsic::UMulH:
    if (elementSize(op) != 2)
      return fail("high half of a product");
    return selectPacked(op, call.kind == Intrinsic::SMulH ? MOpcode::PMULHWrr : MOpcode::PMULHUWrr, args[0], args[1]);
#define INTRINSIC(Name, LLVMName)
#define X86_PACKED(Name, LLVMName, Commutes)                                                                           \
  case Intrinsic::Name:                                                                                                \
    return selectPacked(op, MOpcode::Name##rr, args[0], args[1]);
#define X86_REGISTERS(Name, LLVMName)                                                                                  \
  case Intrinsic::Name:                                                                                                \
    return emit(MOpcode::Name##rr, {definition(result(op)), use(reg(args[0])), use(reg(args[1]))});
#define X86_VECTOR(Name, LLVMName, Inst, Opcode)                                                                       \
  case Intrinsic::Name:                                                                                                \
    return selectVectorInstruction(op, MOpcode::Opcode, args);
#define X86_TEST(Name, LLVMName, Condition)                                                                            \
  case Intrinsic::Name:                                                                                                \
    return selectVectorTest(op, CC::Condition, args);
#define X86_SCALAR(Name, LLVMName, Opcode)                                                                             \
  case Intrinsic::Name:                                                                                                \
    return emit(MOpcode::Opcode, {definition(result(op)), use(reg(args[0])), use(reg(args[1]))});
#include "IR/Intrinsics.def"
  case Intrinsic::RcpPS:
    return packed(MOpcode::RCPPSr);
  case Intrinsic::RSqrtPS:
    return packed(MOpcode::RSQRTPSr);
  case Intrinsic::CvtPS2DQ:
    return packed(MOpcode::CVTPS2DQrr);
  case Intrinsic::CvttPS2DQ:
    return packed(MOpcode::CVTTPS2DQrr);
  case Intrinsic::CvtPD2DQ:
    return packed(MOpcode::CVTPD2DQrr);
  case Intrinsic::CvttPD2DQ:
    return packed(MOpcode::CVTTPD2DQrr);
  case Intrinsic::CvtPD2PS:
    return packed(MOpcode::CVTPD2PSrr);
  case Intrinsic::CvtSS2SI:
    return convert_first(MOpcode::CVTSS2SIrr, RegClass::FR32);
  case Intrinsic::CvttSS2SI:
    return convert_first(MOpcode::CVTTSS2SIrr, RegClass::FR32);
  case Intrinsic::CvtSD2SI:
    return convert_first(MOpcode::CVTSD2SIrr, RegClass::FR64);
  case Intrinsic::CvttSD2SI:
    return convert_first(MOpcode::CVTTSD2SIrr, RegClass::FR64);
  case Intrinsic::MovMskPS:
    return emit(MOpcode::MOVMSKPSrr, {definition(result(op)), use(reg(args[0]))});
  case Intrinsic::MovMskPD:
    return emit(MOpcode::MOVMSKPDrr, {definition(result(op)), use(reg(args[0]))});
  case Intrinsic::ThreadLocalAddress:
    return selectThreadLocalAddress(op, args[0]);
  case Intrinsic::ThreadPointer:
    return emit(MOpcode::MOV64rm, {definition(result(op)), mem(thread_pointer)});
  case Intrinsic::StackGuard: {
    MMem guard{.segment = m.guard_segment, .disp = 40, .align = 3, .is_volatile = true, .size = 8};
    if (m.stack_guard != ~0u)
      guard.base_kind = MMem::Symbol, guard.base = m.stack_guard, guard.disp = 0;
    return emit(MOpcode::MOV64rm, {definition(result(op)), mem(guard)});
  }
  case Intrinsic::Prefetch:
    if (!f->constBits(args[3]))
      return fail("instruction prefetch");
    return emit(at(MOpcode::PREFETCHNTA, f->constBits(args[2]) & 3), {mem(address(args[0]))});
  case Intrinsic::StackSave:
    if (!f->hasUses(op))
      return;
    return copy(result(op), use(RSP));
  case Intrinsic::StackRestore:
    return copy(RSP, use(reg(args[0])));
  case Intrinsic::ReturnAddress:
    if (constInt(args[0]) == 0) {
      uint32_t object = out->frame.push({.size = 8, .align = 3, .is_fixed = true, .is_immutable = true, .offset = -8});
      return load(result(op), i64, frameMem(object, 0, 8));
    }
    if (std::optional<MMem> record = frameRecord(args[0], MOpcode::MOV64rm))
      load(result(op), i64, offsetMem(*record, 8, 8));
    return;
  case Intrinsic::FrameAddress:
    if (std::optional<MMem> record = frameRecord(args[0], MOpcode::MOV64rm))
      copy(result(op), use(lea(*record)));
    return;
  case Intrinsic::VaStart:
    return selectVaStart(args[0]);
  case Intrinsic::VaCopy:
    return copyMemory(address(args[0], 0, 3), address(args[1], 0, 3), 24);
  case Intrinsic::IsFPClass:
    return selectFPClass(op, args[0], f->constBits(args[1]));
  case Intrinsic::CopySign: {
    PartTy ty = scalarTy(op);
    if (failed())
      return;
    bool is64 = ty.size == 8;
    uint64_t sign = uint64_t(1) << (ty.bits - 1);
    constexpr RegClass c = RegClass::VR128;
    MReg a = make(c, MOpcode::ANDPSrm, {use(toVector(reg(args[0]))), mem(splat(sign - 1, is64))});
    MReg b = make(c, MOpcode::ANDPSrm, {use(toVector(reg(args[1]))), mem(splat(sign, is64))});
    return define(op, fromVector(make(c, MOpcode::ORPSrr, {use(b), use(a)}), classOf(ty)));
  }
  case Intrinsic::MinNum:
  case Intrinsic::MaxNum: {
    PartTy ty = scalarTy(op);
    if (failed())
      return;
    // The instructions return the second operand if either is NaN.
    bool is64 = ty.size == 8;
    MReg a = reg(args[0]), b = reg(args[1]);
    MReg r = make(classOf(ty), at(call.kind == Intrinsic::MinNum ? MOpcode::MINSSrr : MOpcode::MAXSSrr, is64),
                  {use(b), use(a)});
    emit(at(MOpcode::UCOMISSrr, is64), {use(a), use(a)});
    return emit(at(MOpcode::CMOV_FR32, is64), {definition(result(op)), use(r), use(b), imm(uint8_t(CC::P))});
  }
  case Intrinsic::FAbs:
    return changeSign(op, MOpcode::ANDPSrm, args[0]);
  case Intrinsic::Fma:
    if (!has(x86_fma))
      break;
    [[fallthrough]];
  case Intrinsic::FMulAdd: {
    const bool is_fused = has(x86_fma);
    PartTy ty = is_fused && isVector128(op) ? PartTy{} : scalarTy(op);
    if (failed())
      return;
    if (is_fused)
      return selectFused(op, args[0], args[1], args[2]);
    bool is64 = ty.size == 8, is_mem;
    MOperand b = floatOperand(args[1], is_mem);
    MReg product = make(classOf(ty), at(MOpcode::MULSSrr, 2 * is_mem + is64), {use(reg(args[0])), b});
    MOperand c = floatOperand(args[2], is_mem);
    return emit(at(MOpcode::ADDSSrr, 2 * is_mem + is64), {definition(result(op)), use(product), c});
  }
  case Intrinsic::AtomicLoad:
  case Intrinsic::AtomicStore:
  case Intrinsic::AtomicRMW:
  case Intrinsic::CmpXchg:
  case Intrinsic::Fence:
    return selectAtomic(op, call, args);
  case Intrinsic::InlineAsm: {
    if (call.assembly == ~0u)
      return fail("inline asm of LLVM");
    const InlineAsm &a = m.assembly[call.assembly];
    // Without a text, `a` only hides values from the passes: asm("" : "+r"(x)). Only a result that no argument is
    // tied to, which has any value, takes the way below.
    if (a.text.empty() &&
        std::ranges::none_of(a.operands, [](const InlineAsm::Operand &o) { return o.result && !o.argument; })) {
      for (const InlineAsm::Operand &o : a.operands)
        if (o.result && regOf(op, o.result - 1)) {
          const MReg to = result(op, o.result - 1), from = reg(args[o.argument]);
          copy(to, classOf(to) == classOf(from) ? use(from) : low(from, 4));
        }
      return;
    }
    out->has_calls |= !a.text.empty();
    const uint64_t first_constant = out->asm_constants.size();
    if (!findAsmConstants(m, *f, a, args, out->asm_constants))
      return fail("inline asm: operand that is not constant");
    const bool has_block = (*f)[args[0]].opc != Opcode::ConstNull;
    MMem block =
        has_block ? address(args[0], a.blockSize(), m.no_sse ? 3 : 4, /*is_volatile=*/true) : MMem{.is_volatile = true};
    const std::span<AsmConstant> constants(out->asm_constants.begin() + first_constant, a.operands.size());
    AsmRegisters registers = assignAsmRegisters(a, constants);
    if (!has_block)
      for (size_t i = 0; i != a.operands.size(); ++i)
        if (const InlineAsm::Operand &o = a.operands[i];
            o.kind == InlineAsm::Operand::Memory && o.argument && constants[i].needsRegister()) {
          const MMem at = address(args[o.argument], 0, 0, /*is_volatile=*/true);
          // The base and the index cannot be in a register that the assembly overwrites, and the values of the other
          // operands can be in registers of their own.
          constexpr uint64_t general = 0xffff & ~(uint64_t(1) << RSP | uint64_t(1) << RBP);
          const size_t num_left = std::popcount(general & ~registers.clobbered);
          if ((at.base_kind == MMem::Reg || at.base_kind == MMem::Frame) && at.segment == Segment::None &&
              at.reloc == Reloc::None && num_left >= a.operands.size() + 3) {
            block = at, constants[i].is_address = true;
            registers = assignAsmRegisters(a, constants);
          }
          break;
        }
    if (!registers.error.empty())
      return fail("inline asm: registers");
    OwnedVec<MOperand> operands;
    operands.push(mem(block)), operands.push(imm(call.assembly | first_constant << 32));
    // The code of an argument can use the registers, so that the copies are behind all of it.
    OwnedVec<MReg> values;
    for (size_t i = 0; i != a.operands.size(); ++i) {
      const InlineAsm::Operand &o = a.operands[i];
      const bool is_constant = o.kind == InlineAsm::Operand::Constant || !constants[i].needsRegister();
      values.push(o.argument && !is_constant ? reg(args[o.argument]) : no_mreg);
    }
    for (size_t i = 0; i != a.operands.size(); ++i)
      if (const MReg r = values[i]; r != no_mreg) {
        copy(registers.regs[i], use(r));
        operands.push({.kind = MOperand::ImplicitUse, .sub = subOf(classOf(r)), .index = registers.regs[i]});
      }
    const ValueTy &ty = typeOf(op);
    bool has_flags = false;
    for (const InlineAsm::Operand &o : a.operands)
      if (o.kind == InlineAsm::Operand::Flag && o.result) {
        if (conditionNamed(o.name) < 0)
          return fail("inline asm: condition");
        has_flags = true;
      }
    for (size_t i = 0; i != a.operands.size(); ++i)
      if (const uint32_t n = a.operands[i].result; n && a.operands[i].kind != InlineAsm::Operand::Flag)
        operands.push(
            {.kind = MOperand::ImplicitDef, .sub = subOf(classOf(ty.parts[n - 1])), .index = registers.regs[i]});
    // The flags are the last result, as those of other instructions.
    if (has_flags)
      operands.push({.kind = MOperand::ImplicitDef, .index = EFLAGS});
    emit(MOpcode::INLINE_ASM, operands);
    for (size_t i = 0; i != a.operands.size(); ++i)
      if (const uint32_t n = a.operands[i].result; n && regOf(op, n - 1)) {
        if (a.operands[i].kind == InlineAsm::Operand::Flag)
          setCC(result(op, n - 1), {Cond::One, CC(conditionNamed(a.operands[i].name))});
        else
          copy(result(op, n - 1), use(registers.regs[i]));
      }
    return;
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

void X86InstructionSelector::selectOp(OpId op) {
  const Op &op_i = (*f)[op];
  if (selectVector(op))
    return;
  if (isBinary(op_i.opc))
    return selectBinary(op);
  if (isCast(op_i.opc))
    return selectCast(op);
  switch (op_i.opc) {
  case Opcode::FNeg:
    return changeSign(op, MOpcode::XORPSrm, f->operand(op, 0));
  case Opcode::ICmp:
  case Opcode::FCmp:
    if (m.types[op_i.type].kind != TypeKind::Int)
      return failType("compare giving a", op_i.type);
    return setCC(result(op), compare(op));
  case Opcode::Select:
    return selectSelect(op);
  case Opcode::ExtractElement:
  case Opcode::InsertElement:
    return selectVectorElement(op);
  case Opcode::Freeze: {
    // Of poison: all users must see the same value.
    OpId v = f->operand(op, 0);
    bool is_poison = (*f)[v].opc == Opcode::ConstPoison;
    const ValueTy ty = typeOf(op);
    for (unsigned p = 0; p != ty.num_parts && !ty.in_memory; ++p) {
      MReg r = result(op, p);
      RegClass c = classOf(r);
      if (!is_poison && ty.parts[p].bits == 1 && !isZeroOrOne(v))
        emit(alu(AluOp::AND, RI, 1), {definition(r), use(reg(v)), imm(1)});
      else if (!is_poison)
        copy(r, use(reg(v, p)));
      else if (c == RegClass::GR8)
        emit(MOpcode::MOV8ri, {definition(r), imm(0)});
      else if (ty.parts[p].is_fp)
        ty.parts[p].size == 16 ? emit(MOpcode::V_SET0, {definition(r)})
                               : emit(at(MOpcode::FsFLD0SS, c == RegClass::FR64), {definition(r)});
      else
        define(op, intConstant(0, c == RegClass::GR64), p);
    }
    return ty.in_memory ? failType("freeze of a", op_i.type) : void();
  }
  case Opcode::GEP:
    return selectGEP(op);
  case Opcode::Alloca:
    return selectDynamicAlloca(op);
  case Opcode::Load:
    return selectLoad(op);
  case Opcode::Store:
    return selectStore(op);
  case Opcode::Call:
    return selectCall(op);
  case Opcode::LandingPad:
    return selectLandingPad(op);
  default:
    return fail(getName(op_i.opc));
  }
}
