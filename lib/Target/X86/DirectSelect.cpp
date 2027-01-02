//===- DirectSelect.cpp - Instructions of the direct code generator -------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
#include "Target/X86/X86Assembler.h"
#include "Target/X86/X86DirectCodeGen.h"
#include "Target/X86/X86InlineAsm.h"
#include <cmath>

namespace lamvil {
static CC toCC(Pred p) {
  static constexpr CC table[] = {CC::E, CC::NE, CC::A, CC::AE, CC::B, CC::BE, CC::G, CC::GE, CC::L, CC::LE};
  return table[unsigned(p)];
}

//===----------------------------------------------------------------------===//
// Moves
//===----------------------------------------------------------------------===//

void X86DirectCodeGen::load(Reg r, PartTy ty, const Mem &a) {
  if (ty.is_fp)
    return e.inst(ty.size == 4 ? x86::MOVSSrm : ty.size == 8 ? x86::MOVSDrm : x86::MOVUPSrm, 4, r, a);
  unsigned done = std::bit_floor(ty.size);
  e.inst(done == 1 ? x86::MOVZX8 : done == 2 ? x86::MOVZX16 : x86::MOVrm, std::max(done, 4u), r, a);
  // Sizes such as 3 and 6 in pieces.
  while (done != ty.size) {
    unsigned n = std::bit_floor(uint8_t(ty.size - done));
    RegLock t = allocGP();
    Mem next = a;
    next.disp += done;
    load(t, {uint8_t(n), uint8_t(8 * n), false}, next);
    shiftImm(x86::SHLi, 8, t, 8 * done);
    e.alu(AluOp::OR, 8, r, t);
    done += n;
  }
}

void X86DirectCodeGen::store(Reg r, PartTy ty, const Mem &a) {
  if (ty.is_fp)
    return e.inst(ty.size == 4 ? x86::MOVSSmr : ty.size == 8 ? x86::MOVSDmr : x86::MOVUPSmr, 4, r, a);
  unsigned done = std::bit_floor(ty.size);
  e.inst(x86::MOVmr, done, r, a);
  while (done != ty.size) {
    unsigned n = std::bit_floor(uint8_t(ty.size - done));
    RegLock t = allocGP();
    move(t, r);
    shiftImm(x86::SHRi, 8, t, 8 * done);
    Mem next = a;
    next.disp += done;
    e.inst(x86::MOVmr, n, t, next);
    done += n;
  }
}

bool X86DirectCodeGen::storeImm(int64_t imm, PartTy ty, const Mem &a) {
  if (!std::has_single_bit(ty.size) || (ty.size == 8 && !isInt32(imm)))
    return false;
  e.instImm(x86::MOVmi, ty.size, NoReg, a, imm);
  return true;
}

void X86DirectCodeGen::lea(Reg dst, const Mem &a) {
  if (a.base != RIP && !a.disp && a.index == NoReg)
    return move(dst, a.base);
  e.lea(dst, a, m.target.hasLowAddresses());
}

void X86DirectCodeGen::move(Reg dst, Reg src) {
  if (dst == src)
    return;
  if (isXMM(dst))
    isXMM(src) ? e.inst(x86::MOVAPSrm, 4, dst, src) : e.inst(x86::MOVQrm, 8, dst, src);
  else
    e.inst(isXMM(src) ? x86::MOVQmr : x86::MOVmr, 8, src, dst);
}

void X86DirectCodeGen::moveFPImm(Reg r, uint64_t bits, PartTy ty) {
  if (!bits)
    return e.inst(x86::XORPS, 4, r, r);
  RegLock t = allocGP();
  e.movImm(t, bits);
  e.inst(x86::MOVQrm, ty.size == 4 ? 4 : 8, r, t);
}

void X86DirectCodeGen::extend(Reg dst, Reg src, PartTy ty, bool is_signed) {
  switch (ty.bits) {
  case 1:
    if (dst != src)
      e.inst(x86::MOVmr, 4, src, dst);
    e.aluImm(AluOp::AND, 4, dst, 1);
    if (is_signed)
      e.inst(x86::NEG, 8, dst);
    return;
  case 8:
    return e.inst(is_signed ? x86::MOVSX8 : x86::MOVZX8, is_signed ? 8 : 4, dst, src);
  case 16:
    return e.inst(is_signed ? x86::MOVSX16 : x86::MOVZX16, is_signed ? 8 : 4, dst, src);
  case 32:
    return is_signed ? e.inst(x86::MOVSXD, 8, dst, src) : e.inst(x86::MOVmr, 4, src, dst);
  case 64:
    return move(dst, src);
  default:
    move(dst, src);
    shiftImm(x86::SHLi, 8, dst, 64 - ty.bits);
    shiftImm(is_signed ? x86::SARi : x86::SHRi, 8, dst, 64 - ty.bits);
  }
}

void X86DirectCodeGen::addImm(Reg dst, Reg src, int64_t imm) {
  if (isInt32(imm))
    return e.inst(x86::LEA, 8, dst, Mem{.base = src, .disp = imm});
  RegLock t = allocGP();
  e.movImm(t, imm);
  move(dst, src);
  e.alu(AluOp::ADD, 8, dst, t);
}

void X86DirectCodeGen::fillSign(Reg dst, Reg src) {
  move(dst, src);
  shiftImm(x86::SARi, 8, dst, 63);
}

void X86DirectCodeGen::addScaled(Reg dst, Reg base, Reg index, int64_t stride) {
  Mem a{.base = base, .index = index};
  if (std::has_single_bit(uint64_t(stride)) && stride <= 8)
    a.scale = stride;
  else if (std::has_single_bit(uint64_t(stride)))
    shiftImm(x86::SHLi, 8, index, std::countr_zero(uint64_t(stride)));
  else if (isInt32(stride))
    e.imulImm(8, index, index, stride);
  else
    fail("gep scale");
  e.inst(x86::LEA, 8, dst, a);
}

bool X86DirectCodeGen::setCC(Reg r, Cond c) {
  if (failed())
    return false;
  e.setcc(CC(c.cc), r);
  if (c.combine != Cond::One) {
    RegLock t = allocGP();
    e.setcc(CC(c.cc2), t);
    e.alu(c.combine == Cond::And ? AluOp::AND : AluOp::OR, 4, r, t);
  }
  return false;
}

std::optional<Mem> X86DirectCodeGen::memOperand(OpId v, Addr &hold) {
  if (isDeferred(v, Value::Load)) {
    hold = address(f->operand(v, 0));
    return hold.mem;
  }
  if (int32_t slot = slotOnly(v); slot != no_slot)
    return frame(slot).mem;
  return std::nullopt;
}

void X86DirectCodeGen::instRV(X86Inst i, unsigned size, Reg a, OpId v) {
  Addr hold;
  if (std::optional<Mem> mem = memOperand(v, hold))
    e.inst(i, size, a, *mem);
  else
    e.inst(i, size, a, use(v));
}

void X86DirectCodeGen::aluRV(AluOp op, unsigned size, Reg a, OpId v) {
  Addr hold;
  if (std::optional<Mem> mem = memOperand(v, hold))
    e.alu(op, size, a, *mem);
  else
    e.alu(op, size, a, use(v));
}

std::optional<int64_t> X86DirectCodeGen::immOperand(OpId v, bool is64, bool is_signed) {
  const Op &def = (*f)[v];
  if (def.opc == Opcode::ConstNull && m.types[def.type].kind == TypeKind::Ptr)
    return 0;
  if (def.opc != Opcode::ConstInt || m.types[def.type].kind != TypeKind::Int)
    return std::nullopt;
  int64_t imm = f->constBits(v);
  if (is_signed)
    imm = signExtend(imm, m.types[def.type].bits);
  if (!is64)
    return int32_t(imm);
  return isInt32(imm) ? std::optional<int64_t>(imm) : std::nullopt;
}

//===----------------------------------------------------------------------===//
// Compares
//===----------------------------------------------------------------------===//

X86DirectCodeGen::Cond X86DirectCodeGen::testBit0(Reg r) {
  e.instImm(x86::TESTmi, 1, NoReg, r, 1);
  return {Cond::One, CC::NE};
}

X86DirectCodeGen::Cond X86DirectCodeGen::compareImm(Reg r, bool is64, int64_t imm, bool greater) {
  if (is64 && !isInt32(imm)) {
    RegLock t = allocGP();
    e.movImm(t, imm);
    e.alu(AluOp::CMP, 8, r, t);
  } else {
    e.aluImm(AluOp::CMP, is64 ? 8 : 4, r, imm);
  }
  return {Cond::One, greater ? CC::G : CC::E};
}

// The condition after ucomis; `swap` says to compare the operands swapped.
X86DirectCodeGen::Cond X86DirectCodeGen::compareFloat(unsigned pred, bool &swap) {
  swap = pred == OLT || pred == OLE || pred == UGT || pred == UGE;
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
  case UNO:
    return {Cond::One, CC::P};
  default:
    fail("fcmp predicate");
    return {};
  }
}

X86DirectCodeGen::Cond X86DirectCodeGen::compare(OpId op) {
  const Op &def = (*f)[op];
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (isX87(l))
    return compareX87(op);
  if (def.opc == Opcode::ICmp && isWide(l))
    return compareWide(op);
  PartTy ty = scalarTy(l);
  if (failed())
    return {};
  if (def.opc == Opcode::FCmp) {
    bool swap;
    Cond c = compareFloat(def.flags >> PredShift, swap);
    if (swap)
      std::swap(l, r);
    RegLock a = use(l);
    instRV(ty.size == 4 ? x86::UCOMISS : x86::UCOMISD, 4, a, r);
    return c;
  }
  Pred p = getPred(def);
  Cond c{Cond::One, toCC(p)};
  bool is64 = ty.is64();
  // Memory operands have the exact size.
  if (ty.hasExactSize()) {
    Addr hold;
    std::optional<int64_t> imm = immOperand(r, is64);
    auto is_in_memory = [&](OpId v) { return isDeferred(v, Value::Load) || slotOnly(v) != no_slot; };
    if (imm || is_in_memory(l)) {
      if (std::optional<Mem> mem = memOperand(l, hold)) {
        if (imm)
          e.aluImm(AluOp::CMP, ty.size, *mem, signExtend(*imm, 8 * ty.size));
        else
          e.alu(AluOp::CMP, ty.size, *mem, use(r));
        return c;
      }
    }
    if (!imm && is_in_memory(r)) {
      RegLock a = use(l);
      if (std::optional<Mem> mem = memOperand(r, hold)) {
        e.alu(AluOp::CMP, ty.size, a, *mem);
        return c;
      }
    }
  }
  // Narrow operands are extended in place.
  bool is_signed = p >= Pred::SGT;
  auto extend_operand = [&](Reg reg) {
    if (ty.isNarrow())
      is_signed ? sext(reg, ty) : zext(reg, ty);
  };
  RegLock a = use(l);
  extend_operand(a);
  if (std::optional<int64_t> imm = immOperand(r, is64, is_signed || ty.bits == 64)) {
    if (!*imm)
      e.inst(x86::TESTmr, is64 ? 8 : 4, a, a);
    else
      e.aluImm(AluOp::CMP, is64 ? 8 : 4, a, *imm);
    return c;
  }
  RegLock b = use(r);
  extend_operand(b);
  e.alu(AluOp::CMP, is64 ? 8 : 4, a, b);
  return c;
}

X86DirectCodeGen::Cond X86DirectCodeGen::compareWide(OpId op) {
  Pred p = getPred((*f)[op]);
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(l).in_memory || typeOf(l).parts[1].bits != 64) {
    failType("icmp of a", (*f)[l].type);
    return {};
  }
  if (p == Pred::EQ || p == Pred::NE) {
    RegLock lo = allocGP(), hi = allocGP();
    move(lo, use(l, 0));
    move(hi, use(l, 1));
    e.alu(AluOp::XOR, 8, lo, use(r, 0));
    e.alu(AluOp::XOR, 8, hi, use(r, 1));
    e.alu(AluOp::OR, 8, lo, hi);
    return {Cond::One, toCC(p)};
  }
  // The borrow of l - r gives l < r; l > r is r < l.
  if (p == Pred::UGT || p == Pred::ULE || p == Pred::SGT || p == Pred::SLE) {
    std::swap(l, r);
    p = swapPred(p);
  }
  RegLock hi = allocGP();
  move(hi, use(l, 1));
  RegLock r_hi = use(r, 1);
  {
    RegLock l_lo = use(l, 0), r_lo = use(r, 0);
    e.alu(AluOp::CMP, 8, l_lo, r_lo);
  }
  e.alu(AluOp::SBB, 8, hi, r_hi);
  return {Cond::One, toCC(p)};
}

//===----------------------------------------------------------------------===//
// Integer and floating-point operations
//===----------------------------------------------------------------------===//

void X86DirectCodeGen::compileBinary(OpId op) {
  const Op &def = (*f)[op];
  if (isX87(op))
    return compileX87(op);
  if (isWide(op))
    return compileWide(op);
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  bool is64 = ty.is64();
  // Narrow integers are computed in 32 or 64 bits.
  unsigned size = is64 ? 8 : 4;
  std::optional<AluOp> alu;
  X86Inst inst = x86::IMULrm;
  switch (def.opc) {
  case Opcode::Add:
    alu = AluOp::ADD;
    break;
  case Opcode::Sub:
    alu = AluOp::SUB;
    break;
  case Opcode::And:
    alu = AluOp::AND;
    break;
  case Opcode::Or:
    alu = AluOp::OR;
    break;
  case Opcode::Xor:
    alu = AluOp::XOR;
    break;
  case Opcode::Mul:
    break;
  case Opcode::FAdd:
    inst = is64 ? x86::ADDSD : x86::ADDSS;
    break;
  case Opcode::FSub:
    inst = is64 ? x86::SUBSD : x86::SUBSS;
    break;
  case Opcode::FMul:
    inst = is64 ? x86::MULSD : x86::MULSS;
    break;
  case Opcode::FDiv:
    inst = is64 ? x86::DIVSD : x86::DIVSS;
    break;
  case Opcode::FRem: {
    const OpId args[] = {l, r};
    return callMath("fmod", args, op);
  }
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr:
    return compileShift(op, ty);
  default:
    return compileDivision(op, ty);
  }
  std::optional<int64_t> imm = ty.is_fp ? std::nullopt : immOperand(r, is64);
  // Read an operand that is only in memory in place.
  bool is_commutative = def.opc != Opcode::Sub && def.opc != Opcode::FSub && def.opc != Opcode::FDiv;
  if (is_commutative && !imm && slotOnly(l) != no_slot && slotOnly(r) == no_slot && !isDeferred(r, Value::Load))
    std::swap(l, r);
  RegLock a;
  if (imm && def.opc == Opcode::Mul) {
    RegLock src = use(l);
    a = allocGP(hint(op));
    e.imulImm(size, a, src, *imm);
  } else {
    a = useMut(l, 0, hint(op));
    if (imm)
      e.aluImm(*alu, size, a, *imm);
    else if (alu)
      aluRV(*alu, size, a, r);
    else
      instRV(inst, size, a, r);
  }
  define(op, std::move(a), /*is_zext=*/ty.bits == 32 && !ty.is_fp);
}

void X86DirectCodeGen::compileShift(OpId op, PartTy ty) {
  Opcode opc = (*f)[op].opc;
  unsigned size = ty.is64() ? 8 : 4;
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  bool is_const = (*f)[r].opc == Opcode::ConstInt;
  RegLock count;
  if (!is_const)
    count = useIn(r, 0, RCX);
  RegLock a =
      opc == Opcode::Shl || !ty.isNarrow() ? useMut(l, 0, hint(op)) : useExt(l, ty, opc == Opcode::AShr, hint(op));
  if (is_const)
    shiftImm(opc == Opcode::Shl    ? x86::SHLi
             : opc == Opcode::LShr ? x86::SHRi
                                   : x86::SARi,
             size, a, f->constBits(r) & (8 * size - 1));
  else
    e.inst(opc == Opcode::Shl ? x86::SHLcl : opc == Opcode::LShr ? x86::SHRcl : x86::SARcl, size, a);
  // Shifting right keeps zero bits above the type zero. A shift by 0 leaves the
  // upper half of the register as it is.
  bool is_zext = opc == Opcode::LShr ? ty.isNarrow() : false;
  define(op, std::move(a), is_zext || (ty.bits == 32 && !(is_const && !(f->constBits(r) & 31))));
}

void X86DirectCodeGen::compileDivision(OpId op, PartTy ty) {
  Opcode opc = (*f)[op].opc;
  unsigned size = ty.is64() ? 8 : 4;
  bool is_signed = opc == Opcode::SDiv || opc == Opcode::SRem;
  auto extend_operand = [&](Reg r) {
    if (ty.isNarrow())
      is_signed ? sext(r, ty) : zext(r, ty);
  };
  RegLock lo = useIn(f->operand(op, 0), 0, RAX);
  extend_operand(lo);
  RegLock hi = claim(RDX);
  auto set_hi = [&] { is_signed ? e.inst(x86::CDQ, size) : e.movImm(hi, 0); };
  X86Inst div = is_signed ? x86::IDIV : x86::DIV;
  if (int32_t slot = ty.isNarrow() ? no_slot : slotOnly(f->operand(op, 1)); slot != no_slot) {
    set_hi();
    e.inst(div, size, frame(slot).mem);
  } else {
    RegLock r = use(f->operand(op, 1));
    extend_operand(r);
    set_hi();
    e.inst(div, size, r);
  }
  bool is_rem = opc == Opcode::URem || opc == Opcode::SRem;
  define(op, std::move(is_rem ? hi : lo), ty.bits == 32 || (ty.isNarrow() && !is_signed));
}

// Integers of 128 bits.
void X86DirectCodeGen::compileWide(OpId op) {
  const Op &def = (*f)[op];
  OpId l = f->operand(op, 0), r = f->operand(op, 1);
  if (typeOf(op).in_memory || typeOf(op).parts[1].bits != 64)
    return failType("arithmetic on a", def.type);
  AluOp op_lo, op_hi;
  switch (def.opc) {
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
    return callLibrary(def.opc == Opcode::UDiv   ? "__udivti3"
                       : def.opc == Opcode::SDiv ? "__divti3"
                       : def.opc == Opcode::URem ? "__umodti3"
                                                 : "__modti3",
                       args, op, def.type);
  }
  case Opcode::Mul: {
    // The low halves give a 128-bit product; the cross products add to its high
    // half.
    RegLock lo = useIn(l, 0, RAX), hi = claim(RDX);
    RegLock cross = useMut(l, 1), cross2 = useMut(r, 1);
    e.inst(x86::IMULrm, 8, cross, use(r, 0));
    e.inst(x86::IMULrm, 8, cross2, lo);
    e.alu(AluOp::ADD, 8, cross, cross2);
    cross2.reset();
    e.inst(x86::MUL, 8, use(r, 0));
    e.alu(AluOp::ADD, 8, hi, cross);
    define(op, std::move(lo), false, 0);
    return define(op, std::move(hi), false, 1);
  }
  case Opcode::Shl:
  case Opcode::LShr:
  case Opcode::AShr: {
    // Bits move from the half from to the half to.
    bool is_left = def.opc == Opcode::Shl, is_arith = def.opc == Opcode::AShr;
    unsigned from_part = !is_left;
    RegLock count = useIn(r, 0, RCX), from = useMut(l, from_part), to = useMut(l, !from_part), fill = allocGP();
    e.inst(is_left ? x86::SHLDcl : x86::SHRDcl, 8, from, to);
    if (is_arith) {
      move(fill, from);
      shiftImm(x86::SARi, 8, fill, 63);
    }
    e.inst(is_left ? x86::SHLcl : is_arith ? x86::SARcl : x86::SHRcl, 8, from);
    if (!is_arith)
      e.movImm(fill, 0);
    e.instImm(x86::TESTmi, 1, NoReg, count, 64);
    e.cmov(CC::NE, 8, to, from);
    e.cmov(CC::NE, 8, from, fill);
    define(op, std::move(from), false, from_part);
    return define(op, std::move(to), false, !from_part);
  }
  default:
    return fail("i128 operator");
  }
  RegLock lo = useMut(l, 0), hi = useMut(l, 1);
  // Loading the operands must not come between the two operations.
  RegLock r_lo = use(r, 0), r_hi = use(r, 1);
  e.alu(op_lo, 8, lo, r_lo);
  e.alu(op_hi, 8, hi, r_hi);
  define(op, std::move(lo), false, 0);
  define(op, std::move(hi), false, 1);
}

// Changes the sign bit of `v` in a general-purpose register.
void X86DirectCodeGen::compileSignBit(OpId op, OpId v, X86Inst change) {
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  RegLock t = allocGP();
  move(t, use(v));
  e.instImm(change, ty.size, NoReg, t, ty.bits - 1);
  RegLock x = alloc(true, hint(op));
  move(x, t);
  define(op, std::move(x));
}

void X86DirectCodeGen::compileFPCast(OpId op, PartTy from, PartTy to) {
  OpId src = f->operand(op, 0);
  Opcode opc = (*f)[op].opc;
  RegLock r = alloc(to.is_fp, hint(op));
  switch (opc) {
  case Opcode::SIToFP:
  case Opcode::UIToFP: {
    X86Inst convert = to.size == 8 ? x86::CVTSI2SD : x86::CVTSI2SS;
    bool is_unsigned = opc == Opcode::UIToFP;
    if (is_unsigned && from.bits == 64) {
      // Halve a value with the top bit set, keeping the lost bit for rounding.
      RegLock x = useMut(src), t = allocGP();
      e.inst(convert, 8, r, x);
      e.inst(x86::TESTmr, 8, x, x);
      uint32_t skip = jumpIf({Cond::One, CC::NS}, BlockId::None);
      move(t, x);
      shiftImm(x86::SHRi, 8, x, 1);
      e.aluImm(AluOp::AND, 4, t, 1);
      e.alu(AluOp::OR, 8, x, t);
      e.inst(convert, 8, r, x);
      e.inst(to.size == 8 ? x86::ADDSD : x86::ADDSS, 4, r, r);
      bindBranches(skip, skip + 1);
      break;
    }
    if (!is_unsigned && !from.isNarrow()) {
      instRV(convert, from.size, r, src);
      break;
    }
    // An unsigned i32 is converted as an i64.
    RegLock x = use(src);
    is_unsigned ? zext(x, from) : sext(x, from);
    e.inst(convert, 8, r, x);
    break;
  }
  case Opcode::FPToSI:
  case Opcode::FPToUI: {
    X86Inst convert = from.size == 8 ? x86::CVTTSD2SI : x86::CVTTSS2SI;
    bool is_unsigned = opc == Opcode::FPToUI;
    if (is_unsigned && to.bits > 63) {
      // Add the conversion of src - 2^63 if that of src is out of range.
      bool is_double = from.size == 8;
      RegLock x = useMut(src), bias = alloc(true);
      moveFPImm(bias, is_double ? 0x43e0000000000000 : 0x5f000000, from);
      e.inst(convert, 8, r, x);
      e.inst(is_double ? x86::SUBSD : x86::SUBSS, 4, x, bias);
      RegLock high = allocGP(), mask = allocGP();
      e.inst(convert, 8, high, x);
      move(mask, r);
      shiftImm(x86::SARi, 8, mask, 63);
      e.alu(AluOp::AND, 8, high, mask);
      e.alu(AluOp::OR, 8, r, high);
      break;
    }
    instRV(convert, to.is64() || is_unsigned ? 8 : 4, r, src);
    break;
  }
  case Opcode::FPExt:
    instRV(x86::CVTSS2SD, 4, r, src);
    break;
  case Opcode::FPTrunc:
    instRV(x86::CVTSD2SS, 4, r, src);
    break;
  default:
    return fail("cast");
  }
  define(op, std::move(r));
}

//===----------------------------------------------------------------------===//
// Aggregates and memory
//===----------------------------------------------------------------------===//

void X86DirectCodeGen::compileVectorElement(OpId op) {
  bool is_insert = (*f)[op].opc == Opcode::InsertElement;
  OpId vector = f->operand(op, 0), index = f->operand(op, is_insert ? 2 : 1);
  OpId element = is_insert ? f->operand(op, 1) : op;
  const ValueTy ty = typeOf(vector), element_ty = typeOf(element);
  const PartTy part = element_ty.parts[0];
  if (!ty.in_memory && part.hasExactSize() && (*f)[index].opc == Opcode::ConstInt) {
    // The bits move through a general-purpose register.
    unsigned offset = f->constBits(index) * part.bits & 63;
    Opcode opc = (*f)[vector].opc;
    bool is_poison = opc == Opcode::ConstPoison;
    if (part.is_fp && !offset && (!is_insert || is_poison))
      return define(op, useMut(is_insert ? element : vector, 0, hint(op)));
    RegLock bits = allocGP(), r = alloc(true, hint(op));
    if (!is_insert) {
      move(bits, use(vector));
      shiftImm(x86::SHRi, 8, bits, offset);
      if (!part.is_fp)
        return define(op, std::move(bits));
      move(r, bits);
      return define(op, std::move(r));
    }
    move(bits, use(element));
    if (part.bits != 64) {
      PartTy word{part.size, part.bits, false};
      zero_extended &= ~bit(bits);
      zext(bits, word);
      shiftImm(x86::SHLi, 8, bits, offset);
      if (!is_poison) {
        RegLock old = allocGP(), mask = allocGP();
        move(old, use(vector));
        e.movImm(mask, ~(((uint64_t(1) << part.bits) - 1) << offset));
        e.alu(AluOp::AND, 8, old, mask);
        e.alu(AluOp::OR, 8, bits, old);
      }
    }
    move(r, bits);
    return define(op, std::move(r));
  }
  DirectCodeGen::compileVectorElement(op);
}

void X86DirectCodeGen::compileDynamicAlloca(OpId op) {
  const Op &def = (*f)[op];
  uint64_t size = m.types[TypeId(def.extra)].size,
           align = std::max(uint64_t(1) << (def.flags & AlignMask), uint64_t(stack_align));
  if (size > 1u << 28 || align > 1u << 28)
    return fail("dynamic alloca");
  RegLock r;
  if (def.numOperands()) {
    PartTy ty = scalarTy(f->operand(op, 0));
    r = useMut(f->operand(op, 0), 0, hint(op));
    zext(r, ty);
    if (size != 1)
      e.imulImm(8, r, r, size);
  } else {
    r = allocGP(hint(op));
    e.movImm(r, size);
  }
  if (m.probes_stack) {
    RegLock to = allocGP();
    move(to, RSP);
    e.alu(AluOp::SUB, 8, to, r);
    e.aluImm(AluOp::AND, 8, to, -int64_t(align));
    e.moveStackTo(to);
  } else {
    e.alu(AluOp::SUB, 8, RSP, r);
    e.aluImm(AluOp::AND, 8, RSP, -int64_t(align));
  }
  stack_align = align;
  move(r, RSP);
  alloca_sums.push(offset() + 3);
  e.instImm({X86Form::MI, 0, 0, 0x81, uint8_t(AluOp::ADD)}, 8, NoReg, r, 0);
  define(op, std::move(r));
}

//===----------------------------------------------------------------------===//
// x87
//===----------------------------------------------------------------------===//

void X86DirectCodeGen::pushX87(OpId v) {
  if (m.no_x87)
    fail("-mno-80387 with long double");
  e.inst(x86::FLDt, 4, valueAddress(v).mem);
}
void X86DirectCodeGen::popX87(OpId op) { e.inst(x86::FSTPt, 4, frame(slotFor(op)).mem); }

void X86DirectCodeGen::compileX87(OpId op) {
  Opcode opc = (*f)[op].opc;
  if (opc == Opcode::FRem)
    return callMath("fmod", f->operands(op), op);
  pushX87(f->operand(op, 0));
  if (opc == Opcode::FNeg) {
    e.inst(x86::FCHS);
  } else {
    pushX87(f->operand(op, 1));
    e.inst(opc == Opcode::FAdd   ? x86::FADDP
           : opc == Opcode::FSub ? x86::FSUBP
           : opc == Opcode::FMul ? x86::FMULP
                                 : x86::FDIVP);
  }
  popX87(op);
}

X86DirectCodeGen::Cond X86DirectCodeGen::compareX87(OpId op) {
  bool swap;
  Cond c = compareFloat((*f)[op].flags >> PredShift, swap);
  pushX87(f->operand(op, !swap));
  pushX87(f->operand(op, swap));
  e.inst(x86::FUCOMIP);
  e.inst(x86::FSTP0);
  return c;
}

// Loads a control word that rounds to zero, or `saved`.
void X86DirectCodeGen::loadControlWord(bool truncate, int32_t saved) {
  if (!truncate)
    return e.inst(x86::FLDCW, 4, frame(saved).mem);
  RegLock t = allocGP();
  e.inst(x86::FNSTCW, 4, frame(saved).mem);
  e.inst(x86::MOVZX16, 4, t, frame(saved).mem);
  e.aluImm(AluOp::OR, 4, t, 0xc00);
  e.inst(x86::MOVmr, 2, t, frame(saved + 2).mem);
  e.inst(x86::FLDCW, 4, frame(saved + 2).mem);
}

void X86DirectCodeGen::compileX87Cast(OpId op) {
  Opcode opc = (*f)[op].opc;
  OpId src = f->operand(op, 0);
  if (isWide(src) || isWide(op)) {
    const OpId args[] = {src};
    return callLibrary(opc == Opcode::SIToFP   ? "__floattixf"
                       : opc == Opcode::UIToFP ? "__floatuntixf"
                       : opc == Opcode::FPToSI ? "__fixxfti"
                                               : "__fixunsxfti",
                       args, op, (*f)[op].type);
  }
  PartTy ty = scalarTy(isX87(src) ? op : src);
  if (failed())
    return;
  int32_t slot = allocFrame(16, 8);
  Mem mem = frame(slot).mem;
  constexpr uint64_t two63 = 0x5f000000, two64 = 0x5f800000; // as float
  switch (opc) {
  case Opcode::FPExt:
    store(use(src), ty, mem);
    e.inst(ty.size == 4 ? x86::FLDs : x86::FLDl, 4, mem);
    return popX87(op);
  case Opcode::FPTrunc: {
    pushX87(src);
    e.inst(ty.size == 4 ? x86::FSTPs : x86::FSTPl, 4, mem);
    RegLock r = alloc(true, hint(op));
    load(r, ty, mem);
    return define(op, std::move(r));
  }
  case Opcode::SIToFP:
  case Opcode::UIToFP: {
    RegLock r = useExt(src, ty, opc == Opcode::SIToFP);
    store(r, i64, mem);
    e.inst(x86::FILDll, 4, mem);
    if (opc == Opcode::UIToFP && ty.bits == 64) {
      storeImm(two64, i32, mem);
      e.inst(x86::TESTmr, 8, r, r);
      uint32_t skip = jumpIf({Cond::One, CC::NS}, BlockId::None);
      e.inst(x86::FLDs, 4, mem);
      e.inst(x86::FADDP);
      bindBranches(skip, skip + 1);
    }
    return popX87(op);
  }
  default:
    break;
  }
  // A value of at least 2^63 is reduced by it, and gets the top bit afterwards.
  bool is_big = opc == Opcode::FPToUI && ty.bits == 64;
  RegLock r = allocGP(hint(op)), top = allocGP();
  loadControlWord(true, slot + 8);
  e.movImm(top, 0);
  pushX87(src);
  if (is_big) {
    storeImm(two63, i32, mem);
    e.inst(x86::FLDs, 4, mem);
    e.inst(x86::FXCH);
    e.inst(x86::FUCOMIP); // Compares src with 2^63 and pops src.
    e.inst(x86::FSTP0);
    uint32_t skip = jumpIf({Cond::One, CC::B}, BlockId::None);
    e.movImm(top, uint64_t(1) << 63);
    bindBranches(skip, skip + 1);
    pushX87(src);
    e.inst(x86::TESTmr, 8, top, top);
    skip = jumpIf({Cond::One, CC::E}, BlockId::None);
    e.inst(x86::FLDs, 4, mem);
    e.inst(x86::FSUBP);
    bindBranches(skip, skip + 1);
  }
  e.inst(x86::FISTPll, 4, mem);
  loadControlWord(false, slot + 8);
  load(r, i64, mem);
  if (is_big)
    e.alu(AluOp::XOR, 8, r, top);
  define(op, std::move(r));
}

//===----------------------------------------------------------------------===//
// Intrinsics
//===----------------------------------------------------------------------===//

void X86DirectCodeGen::minMax(Reg l, Reg r, CC keep) {
  e.alu(AluOp::CMP, 8, l, r);
  e.cmov(lamvil::invert(keep), 8, l, r);
}

void X86DirectCodeGen::compileAbs(OpId op, OpId v) {
  const PartTy ty = scalarTy(op);
  if (failed())
    return;
  RegLock l = useExt(v, ty, /*is_signed=*/true, hint(op)), r = allocGP();
  move(r, l);
  e.inst(x86::NEG, 8, r);
  minMax(l, r, CC::G);
  define(op, std::move(l));
}

void X86DirectCodeGen::compileOverflow(OpId op, Intrinsic kind, std::span<const OpId> args) {
  OpId l = args[0], r = args[1];
  bool is_signed =
      kind == Intrinsic::SAddOverflow || kind == Intrinsic::SSubOverflow || kind == Intrinsic::SMulOverflow;
  bool is_add = kind == Intrinsic::SAddOverflow || kind == Intrinsic::UAddOverflow;
  bool is_mul = kind == Intrinsic::SMulOverflow || kind == Intrinsic::UMulOverflow;
  Cond overflow{Cond::One, is_signed || is_mul ? CC::O : CC::B};
  if (isWide(l)) {
    // The result {i128, i1} is in memory.
    if (is_mul || typeOf(l).in_memory || typeOf(l).parts[1].bits != 64)
      return fail("overflow intrinsic type");
    RegLock lo = useMut(l, 0), hi = useMut(l, 1), r_lo = use(r, 0), r_hi = use(r, 1), o = allocGP();
    e.alu(is_add ? AluOp::ADD : AluOp::SUB, 8, lo, r_lo);
    e.alu(is_add ? AluOp::ADC : AluOp::SBB, 8, hi, r_hi);
    setCC(o, overflow);
    zext(o, {1, 1, false});
    Addr a = frame(slotFor(op));
    store(lo, i64, a.at(0));
    store(hi, i64, a.at(8));
    return store(o, {1, 8, false}, a.at(16));
  }
  PartTy ty = scalarTy(l);
  if (failed())
    return;
  RegLock res, o;
  bool is_zext = false;
  if (ty.isNarrow()) {
    // Compute in 64 bits; it overflows if extending the result changes it.
    if (is_mul && ty.bits > 32)
      return fail("overflow intrinsic type");
    res = useExt(l, ty, is_signed);
    RegLock b = useExt(r, ty, is_signed);
    is_mul ? e.inst(x86::IMULrm, 8, res, b) : e.alu(is_add ? AluOp::ADD : AluOp::SUB, 8, res, b);
    extend(b, res, ty, is_signed);
    e.alu(AluOp::CMP, 8, b, res);
    overflow = {Cond::One, CC::NE};
  } else if (is_mul && !is_signed) {
    // mul sets OF if the high half of the product is not zero.
    res = useIn(l, 0, RAX);
    RegLock hi = claim(RDX);
    e.inst(x86::MUL, ty.size, use(r));
  } else {
    res = useMut(l);
    if (is_mul)
      instRV(x86::IMULrm, ty.size, res, r);
    else if (std::optional<int64_t> imm = immOperand(r, ty.is64()))
      e.aluImm(is_add ? AluOp::ADD : AluOp::SUB, ty.size, res, *imm);
    else
      aluRV(is_add ? AluOp::ADD : AluOp::SUB, ty.size, res, r);
  }
  o = allocGP();
  is_zext = setCC(o, overflow);
  define(op, std::move(res), false, 0);
  define(op, std::move(o), is_zext, 1);
}

void X86DirectCodeGen::compileBitCount(OpId op, bool is_leading, OpId v) {
  PartTy ty = scalarTy(v);
  if (failed())
    return;
  RegLock r = allocGP(hint(op)), t = allocGP();
  // bsr and bsf set ZF and no defined result if the input is zero.
  if (is_leading) {
    RegLock x = useExt(v, ty, /*is_signed=*/false);
    e.movImm(t, 127);
    e.inst(x86::BSR, 8, r, x);
  } else {
    RegLock x = useMut(v);
    if (ty.bits != 64)
      e.instImm(x86::BTS, 8, NoReg, x, ty.bits);
    e.movImm(t, 64);
    e.inst(x86::BSF, 8, r, x);
  }
  e.cmov(CC::E, 8, r, t);
  if (is_leading) {
    e.aluImm(AluOp::XOR, 4, r, 63);
    if (ty.bits != 64)
      e.aluImm(AluOp::SUB, 4, r, 64 - ty.bits);
  }
  define(op, std::move(r), true);
}

void X86DirectCodeGen::compilePopCount(OpId op, OpId v) {
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  RegLock x = useExt(v, ty, /*is_signed=*/false, hint(op));
  if (has(x86_popcnt)) {
    e.inst(x86::POPCNT, 8, x, x);
    return define(op, std::move(x), true);
  }
  // Add up neighboring fields of 1, 2 and 4 bits, then all bytes.
  RegLock t = allocGP(), mask = allocGP();
  auto shifted = [&](unsigned n) {
    move(t, x);
    shiftImm(x86::SHRi, 8, t, n);
  };
  shifted(1);
  e.movImm(mask, 0x5555555555555555);
  e.alu(AluOp::AND, 8, t, mask);
  e.alu(AluOp::SUB, 8, x, t);
  e.movImm(mask, 0x3333333333333333);
  shifted(2);
  e.alu(AluOp::AND, 8, t, mask);
  e.alu(AluOp::AND, 8, x, mask);
  e.alu(AluOp::ADD, 8, x, t);
  shifted(4);
  e.alu(AluOp::ADD, 8, x, t);
  e.movImm(mask, 0x0f0f0f0f0f0f0f0f);
  e.alu(AluOp::AND, 8, x, mask);
  e.movImm(mask, 0x0101010101010101);
  e.inst(x86::IMULrm, 8, x, mask);
  shiftImm(x86::SHRi, 8, x, 56);
  define(op, std::move(x), true);
}

void X86DirectCodeGen::compileFunnelShift(OpId op, bool is_left, std::span<const OpId> args) {
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  OpId amount = args[2];
  bool is_const = (*f)[amount].opc == Opcode::ConstInt;
  if (args[0] == args[1] && ty.hasExactSize()) {
    // Rotations reduce the amount modulo the size.
    RegLock count;
    if (!is_const)
      count = useIn(amount, 0, RCX);
    RegLock r = useMut(args[0], 0, hint(op));
    if (is_const)
      shiftImm(is_left ? x86::ROLi : x86::RORi, ty.size, r, f->constBits(amount) % ty.bits);
    else
      e.inst(is_left ? x86::ROLcl : x86::RORcl, ty.size, r);
    return define(op, std::move(r));
  }
  if (ty.isNarrow())
    return fail("funnel shift");
  RegLock count = useIn(amount, 0, RCX);
  RegLock to = useMut(args[!is_left], 0, hint(op)), from = use(args[is_left]);
  e.inst(is_left ? x86::SHLDcl : x86::SHRDcl, ty.size, from, to);
  define(op, std::move(to));
}

// The classes are ranges of the bits of a number. In LLVM's mask they are
// signaling and quiet NaN, negative infinity, normal, subnormal and zero, then
// positive zero, subnormal, normal and infinity.
void X86DirectCodeGen::compileFPClass(OpId op, OpId v, unsigned mask) {
  if (isX87(v))
    return compileX87Class(op, v, mask);
  PartTy ty = scalarTy(v);
  if (failed())
    return;
  static constexpr uint8_t classes[] = {6, 7, 8, 9, 0, 1, 5, 4, 3, 2, 0, 1};
  unsigned mantissa = ty.size == 8 ? 52 : 23;
  uint64_t sign = uint64_t(1) << (ty.bits - 1), infinity = sign - (uint64_t(1) << mantissa);
  // The first number of each class; for negative numbers, plus sign.
  const uint64_t begin[] = {
      0, 1, uint64_t(1) << mantissa, infinity, infinity + 1, infinity + (uint64_t(1) << (mantissa - 1)), sign};
  auto is_wanted = [&](unsigned i) { return mask >> classes[i] & 1; };
  bool ignores_sign = true;
  for (unsigned i = 0; i != 6; ++i)
    ignores_sign &= is_wanted(i) == is_wanted(i + 6);
  RegLock x = allocGP(), result = allocGP(hint(op)), t = allocGP();
  move(x, use(v));
  if (ignores_sign)
    e.instImm(x86::BTR, ty.size, NoReg, x, ty.bits - 1);
  e.movImm(result, 0);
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
    RegLock limit = allocGP();
    e.movImm(t, 0 - first);
    e.alu(AluOp::ADD, ty.size, t, x);
    e.movImm(limit, last - first);
    e.alu(AluOp::CMP, ty.size, t, limit);
    e.setcc(CC::BE, t);
    e.alu(AluOp::OR, 4, result, t);
  }
  define(op, std::move(result));
}

void X86DirectCodeGen::compileX87Class(OpId op, OpId v, unsigned mask) {
  static constexpr uint8_t fxam[] = {0xd9, 0xe5}, fnstsw_ax[] = {0xdf, 0xe0};
  if ((mask & 3) == 1 || (mask & 3) == 2)
    return fail("floating-point class");
  // The class by C3, C2, C1 (the sign) and C0. Invalid numbers count as NaN.
  static constexpr uint8_t classes[] = {0, 0, 0, 0, 8, 9, 3, 2, 6, 0, 5, 0, 7, 0, 4, 0};
  uint32_t wanted = 0;
  for (unsigned i = 0; i != 16; ++i)
    wanted |= (mask >> classes[i] & 1) << i;
  RegLock status = claim(RAX), count = claim(RCX), r = allocGP(hint(op));
  pushX87(v);
  e.bytes(fxam);
  e.bytes(fnstsw_ax);
  e.inst(x86::FSTP0);
  // C0 to C2 are bits 8 to 10, C3 is bit 14.
  move(count, status);
  shiftImm(x86::SHRi, 4, count, 8);
  e.aluImm(AluOp::AND, 4, count, 7);
  shiftImm(x86::SHRi, 4, status, 11);
  e.aluImm(AluOp::AND, 4, status, 8);
  e.alu(AluOp::OR, 4, count, status);
  e.movImm(r, wanted);
  e.inst(x86::SHRcl, 4, r);
  define(op, std::move(r));
}

void X86DirectCodeGen::compileRound(OpId op, Intrinsic kind, OpId v) {
  const char *name = kind == Intrinsic::Floor ? "floor" : kind == Intrinsic::Ceil ? "ceil" : "trunc";
  if ((*f)[v].opc != Opcode::ConstFP || isX87(v))
    return callMath(name, {&v, 1}, op);
  // Programs with constants link without the library.
  auto round = [&](auto x) {
    return kind == Intrinsic::Floor ? std::floor(x) : kind == Intrinsic::Ceil ? std::ceil(x) : std::trunc(x);
  };
  PartTy ty = scalarTy(v);
  uint64_t bits = f->constBits(v);
  bits = ty.size == 8 ? std::bit_cast<uint64_t>(round(std::bit_cast<double>(bits)))
                      : std::bit_cast<uint32_t>(round(std::bit_cast<float>(uint32_t(bits))));
  RegLock r = alloc(true, hint(op));
  moveFPImm(r, bits, ty);
  define(op, std::move(r));
}

void X86DirectCodeGen::compileCopySign(OpId op, std::span<const OpId> args) {
  if (isX87(op))
    return callMath("copysign", args, op);
  PartTy ty = scalarTy(op);
  if (failed())
    return;
  RegLock magnitude = allocGP(), sign = allocGP();
  move(magnitude, use(args[0]));
  move(sign, use(args[1]));
  unsigned top = ty.bits - 1;
  e.instImm(x86::BTR, ty.size, NoReg, magnitude, top);
  shiftImm(x86::SHRi, ty.size, sign, top);
  shiftImm(x86::SHLi, ty.size, sign, top);
  e.alu(AluOp::OR, 8, magnitude, sign);
  RegLock r = alloc(true, hint(op));
  move(r, magnitude);
  define(op, std::move(r));
}

void X86DirectCodeGen::compileMinMaxNum(OpId op, bool is_min, std::span<const OpId> args) {
  if (isX87(op))
    return callMath(is_min ? "fmin" : "fmax", args, op);
  bool is64 = scalarTy(op).size == 8;
  if (failed())
    return;
  // The instructions return the second operand if either is NaN.
  RegLock r = alloc(true, hint(op));
  RegLock l = use(args[0]), other = use(args[1]);
  move(r, other);
  e.inst(is64 ? is_min ? x86::MINSD : x86::MAXSD : is_min ? x86::MINSS : x86::MAXSS, 4, r, l);
  e.inst(is64 ? x86::UCOMISD : x86::UCOMISS, 4, l, l);
  uint32_t skip = jumpIf({Cond::One, CC::NP}, BlockId::None);
  move(r, other);
  bindBranches(skip, skip + 1);
  define(op, std::move(r));
}

void X86DirectCodeGen::compileThreadLocalAddress(OpId op, OpId v) {
  if ((*f)[v].opc != Opcode::ConstSymbol || f->symbolOffset(v))
    return fail("thread-local address");
  uint32_t symbol = (*f)[v].extra;
  Mem thread_pointer{.segment = Segment::FS};
  switch (m.symbols[symbol].tls) {
  case TLSModel::None:
    return fail("thread-local address");
  case TLSModel::GeneralDynamic: {
    // The linker replaces this sequence, whose size is fixed.
    static constexpr uint8_t before[] = {0x66}, after[] = {0x66, 0x66, 0x48};
    consumeOperands(op);
    for (uint64_t regs = used; regs; regs &= regs - 1)
      if (Reg r = std::countr_zero(regs); owner[r] != no_owner)
        evict(r);
    valueEvent(ValueEvent::Clobber);
    e.bytes(before);
    e.inst(x86::LEA, 8, RDI, Mem{.base = RIP, .reloc = Reloc::TLSGD, .symbol = symbol});
    e.bytes(after);
    e.branch(/*is_call=*/true, librarySymbol("__tls_get_addr"));
    has_calls = true;
    return define(op, take(RAX));
  }
  case TLSModel::LocalExec: {
    RegLock r = allocGP(hint(op));
    e.inst(x86::MOVrm, 8, r, thread_pointer);
    e.inst(x86::LEA, 8, r, Mem{.base = r, .reloc = Reloc::TPOFF32, .symbol = symbol});
    return define(op, std::move(r));
  }
  case TLSModel::InitialExec: {
    RegLock r = allocGP(hint(op));
    e.inst(x86::MOVrm, 8, r, thread_pointer);
    e.alu(AluOp::ADD, 8, r, Mem{.base = RIP, .reloc = Reloc::GOTTPOFF, .symbol = symbol});
    return define(op, std::move(r));
  }
  }
}

void X86DirectCodeGen::compileVaStart(OpId v) {
  unsigned num_gp = 0, num_fp = 0;
  for (const ABIPart &p : argsOf(sig))
    if (p.reg != NoReg)
      ++(isXMM(p.reg) ? num_fp : num_gp);
  Addr list = address(v);
  storeImm(num_gp * 8, i32, list.at(0));
  storeImm(48 + num_fp * 16, i32, list.at(4));
  RegLock t = allocGP();
  lea(t, frame(sig.stack_size + 16).mem);
  store(t, i64, list.at(8));
  lea(t, frame(reg_save_area).mem);
  store(t, i64, list.at(16));
}

uint64_t X86DirectCodeGen::asmClobbers(const InlineAsm &a) const { return assignAsmRegisters(a).clobbered; }

void X86DirectCodeGen::compileVectorInstruction(OpId op, X86Inst inst, std::span<const OpId> args) {
  const bool has_immediate = m.types[(*f)[args.back()].type].kind != TypeKind::Vector;
  const size_t num_vectors = args.size() - has_immediate;
  std::optional<RegLock> third;
  if (num_vectors == 3)
    load(third.emplace(claim(XMM0)), v128, valueAddress(args[2]).mem);
  RegLock a = alloc(true), b = alloc(true);
  load(a, v128, valueAddress(args[0]).mem);
  // An instruction of one vector reads it from b and writes a.
  load(b, v128, valueAddress(args[num_vectors == 1 ? 0 : 1]).mem);
  if (has_immediate)
    e.instImm(inst, 4, a, b, f->constBits(args.back()));
  else
    e.inst(inst, 4, a, b);
  store(a, v128, valueAddress(op).mem);
}

void X86DirectCodeGen::compileVectorTest(OpId op, CC condition, std::span<const OpId> args) {
  RegLock a = alloc(true), b = alloc(true), r = allocGP(hint(op));
  load(a, v128, valueAddress(args[0]).mem);
  load(b, v128, valueAddress(args[1]).mem);
  // Clears the bytes that setcc leaves, before the flags are set.
  e.alu(AluOp::XOR, 4, r, r);
  e.inst(x86::PTEST, 4, a, b);
  e.setcc(condition, r);
  define(op, std::move(r), /*is_zext=*/true);
}

void X86DirectCodeGen::compileCRC32(OpId op, std::span<const OpId> args) {
  const PartTy crc_type = scalarTy(args[0]), data_type = scalarTy(args[1]);
  if (failed())
    return;
  RegLock crc = useMut(args[0], 0, hint(op)), data = useExt(args[1], data_type, /*is_signed=*/false);
  // crc32 r, r/m, which has no row in X86Insts.def: the assembler takes its operands of two sizes by itself.
  e.inst({X86Form::RM, 0xf2, 2, 0xf1, 0}, data_type.bits / 8, crc, data);
  return define(op, std::move(crc), /*is_zext=*/crc_type.bits == 32);
}

void X86DirectCodeGen::compileInlineAsm(OpId op, const CallInfo &call, std::span<const OpId> args) {
  if (call.assembly == ~0u)
    return fail("inline asm of LLVM");
  const InlineAsm &a = m.assembly[call.assembly];
  OwnedVec<AsmConstant> constants;
  if (!findAsmConstants(m, *f, a, args, constants))
    return fail("inline asm: operand that is not constant");
  const AsmRegisters registers = assignAsmRegisters(a, constants);
  if (!registers.error.empty())
    return fail(("inline asm: " + registers.error).c_str());
  // The text may push.
  has_calls |= !a.text.empty();
  std::vector<RegLock> held;
  uint64_t others = registers.clobbered;
  for (size_t i = 0; i != a.operands.size(); ++i)
    if (const InlineAsm::Operand &o = a.operands[i];
        o.argument && o.kind != InlineAsm::Operand::Constant && constants[i].needsRegister()) {
      const OpId v = args[o.argument];
      const Reg r = registers.regs[i];
      // Vectors are in memory.
      if (typeOf(v).in_memory)
        held.push_back(claim(r)), load(r, v128, valueAddress(v).mem);
      else
        held.push_back(useIn(v, 0, r));
      others &= ~bit(r);
    }
  for (; others; others &= others - 1)
    held.push_back(claim(std::countr_zero(others)));
  // The block is a frame object, whose address needs no register.
  const Mem block = (*f)[args[0]].opc == Opcode::ConstNull ? Mem() : address(args[0]).mem;
  if (std::string error = encodeInlineAsm(m, e, a, block, constants); !error.empty())
    fail(("inline asm: " + error).c_str());
  held.clear();
  // Take all registers first, as define() may not use them.
  RegLock results[2];
  for (size_t i = 0; i != a.operands.size(); ++i)
    if (const uint32_t n = a.operands[i].result; n && a.operands[i].kind != InlineAsm::Operand::Flag)
      results[n - 1] = take(registers.regs[i]);
  for (const InlineAsm::Operand &o : a.operands)
    if (o.result && o.kind == InlineAsm::Operand::Flag) {
      const int cc = conditionNamed(o.name);
      if (cc < 0)
        return fail("inline asm: condition");
      results[o.result - 1] = allocGP();
      e.setcc(CC(cc), results[o.result - 1]);
    }
  const TypeInfo &type = m.types[(*f)[op].type];
  for (unsigned i = 0; i != 2; ++i) {
    if (results[i] == NoReg)
      continue;
    if (!typeOf(op).in_memory) {
      define(op, std::move(results[i]), false, i);
      continue;
    }
    // A vector, or a struct that has one.
    const Field field = type.kind == TypeKind::Struct ? m.fields[type.first_field + i] : Field{(*f)[op].type, 0};
    store(results[i], typeOf(field.type).parts[0], frame(slotFor(op)).at(field.offset));
  }
}

void X86DirectCodeGen::compileAtomicLoop(OpId op, AtomicOp kind, OpId p, OpId v, PartTy ty) {
  bool is_signed = kind == AtomicOp::Max || kind == AtomicOp::Min;
  RegLock old = claim(RAX);
  Addr a = address(p);
  RegLock x = useExt(v, ty, is_signed), next = allocGP();
  load(old, ty, a.mem);
  // A failed cmpxchg loads the current value into rax.
  uint32_t loop = offset();
  extend(next, old, ty, is_signed);
  switch (kind) {
  case AtomicOp::And:
  case AtomicOp::Nand:
    e.alu(AluOp::AND, 8, next, x);
    if (kind == AtomicOp::Nand)
      e.inst(x86::NOT, 8, next);
    break;
  case AtomicOp::Or:
    e.alu(AluOp::OR, 8, next, x);
    break;
  case AtomicOp::Xor:
    e.alu(AluOp::XOR, 8, next, x);
    break;
  default:
    minMax(next, x,
           kind == AtomicOp::Max    ? CC::G
           : kind == AtomicOp::Min  ? CC::L
           : kind == AtomicOp::UMax ? CC::A
                                    : CC::B);
  }
  static constexpr uint8_t lock[] = {0xf0};
  e.bytes(lock);
  e.inst(x86::CMPXCHG, ty.size, next, a.mem);
  uint32_t back = jumpIf({Cond::One, CC::NE}, BlockId::None);
  branches[back].target = loop;
  define(op, std::move(old));
}

void X86DirectCodeGen::compileAtomic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  static constexpr uint8_t lock[] = {0xf0}, mfence[] = {0x0f, 0xae, 0xf0};
  if (call.kind == Intrinsic::Fence) {
    // Other fences only constrain the compiler.
    if (call.atomic.is_seq_cst)
      e.bytes(mfence);
    return;
  }
  if (call.atomic.is_unaligned)
    return fail("atomic alignment");
  bool is_store = call.kind == Intrinsic::AtomicStore;
  OpId p = args[is_store], v = is_store ? args[0] : call.kind == Intrinsic::AtomicLoad ? op : args[1];
  PartTy ty = scalarTy(v);
  if (failed())
    return;
  if (!std::has_single_bit(ty.size))
    return fail("atomic type");
  switch (call.kind) {
  case Intrinsic::AtomicLoad:
    return loadValue(op, address(p));
  case Intrinsic::AtomicStore: {
    Addr a = address(p);
    if (!call.atomic.is_seq_cst)
      return storeValue(v, a);
    RegLock r;
    if (ty.is_fp) {
      r = allocGP();
      move(r, use(v));
    } else {
      r = useMut(v);
      if (ty.bits % 8)
        zext(r, ty);
    }
    return e.inst(x86::XCHG, ty.size, r, a.mem);
  }
  case Intrinsic::AtomicRMW: {
    AtomicOp kind = call.atomic.op;
    if (ty.is_fp || ty.bits % 8 || kind == AtomicOp::Other)
      return fail("atomicrmw");
    if (kind != AtomicOp::Add && kind != AtomicOp::Sub && kind != AtomicOp::Xchg)
      return compileAtomicLoop(op, kind, p, v, ty);
    Addr a = address(p);
    RegLock r = useMut(v);
    if (kind == AtomicOp::Sub)
      e.inst(x86::NEG, 8, r);
    if (kind != AtomicOp::Xchg)
      e.bytes(lock);
    e.inst(kind == AtomicOp::Xchg ? x86::XCHG : x86::XADD, ty.size, r, a.mem);
    return define(op, std::move(r));
  }
  default: {
    if (ty.is_fp || ty.bits % 8)
      return fail("cmpxchg");
    RegLock old = useIn(v, 0, RAX);
    Addr a = address(p);
    RegLock ok = allocGP(), next = use(args[2]);
    e.bytes(lock);
    e.inst(x86::CMPXCHG, ty.size, next, a.mem);
    setCC(ok, {Cond::One, CC::E});
    define(op, std::move(old), false, 0);
    return define(op, std::move(ok), false, 1);
  }
  }
}

void X86DirectCodeGen::compileScalarSelect(OpId op) {
  OpId cond = f->operand(op, 0), t = f->operand(op, 1), other = f->operand(op, 2);
  PartTy part = typeOf(op).parts[0];
  RegLock r = useMut(t, 0, hint(op));
  int32_t slot = slotOnly(other);
  RegLock b;
  if (slot == no_slot)
    b = use(other);
  // Comes last, as materializing the operands may clobber the flags.
  Cond c = condition(cond);
  if (failed())
    return;
  if (part.is_fp || c.combine != Cond::One) {
    uint32_t first = jumpIf(c, BlockId::None), last = branches.size();
    if (slot != no_slot)
      load(r, part.is_fp ? f64 : i64, frame(slot).mem);
    else
      move(r, b);
    // A Cond::And jump leaves only its last branch unbound.
    bindBranches(first, last);
  } else {
    unsigned size = part.is64() ? 8 : 4;
    if (slot != no_slot)
      e.cmov(CC(c.cc ^ 1), size, r, frame(slot).mem);
    else
      e.cmov(CC(c.cc ^ 1), size, r, b);
  }
  define(op, std::move(r));
}

void X86DirectCodeGen::compileIntrinsic(OpId op, const CallInfo &call, std::span<const OpId> args) {
  // The others of the library are calls.
  if (const int mode = roundingMode(call.kind);
      mode >= 0 && has(x86_sse41) && !isX87(op) && (*f)[args[0]].opc != Opcode::ConstFP) {
    RegLock r = alloc(true, hint(op));
    // Not from memory: an address relative to the instruction would have to know of the immediate.
    e.inst(scalarTy(op).size == 8 ? x86::ROUNDSD : x86::ROUNDSS, 4, r, use(args[0]));
    e.imm(mode, 1);
    return define(op, std::move(r));
  }
  if (call.kind == Intrinsic::Floor || call.kind == Intrinsic::Ceil || call.kind == Intrinsic::FTrunc)
    return compileRound(op, call.kind, args[0]);
  if (call.kind == Intrinsic::Sqrt) {
    if (isX87(op)) {
      pushX87(args[0]);
      e.inst(x86::FSQRT);
      return popX87(op);
    }
    bool is64 = scalarTy(op).size == 8;
    if (failed())
      return;
    RegLock r = alloc(true, hint(op));
    instRV(is64 ? x86::SQRTSD : x86::SQRTSS, 4, r, args[0]);
    return define(op, std::move(r));
  }
  switch (call.kind) {
  case Intrinsic::PtrMask: {
    RegLock r = useMut(args[0], 0, hint(op));
    if (std::optional<int64_t> imm = immOperand(args[1], true))
      e.aluImm(AluOp::AND, 8, r, *imm);
    else
      aluRV(AluOp::AND, 8, r, args[1]);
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
    return compileBitCount(op, call.kind == Intrinsic::Ctlz, args[0]);
  case Intrinsic::Ctpop:
    return compilePopCount(op, args[0]);
  case Intrinsic::Bswap: {
    PartTy ty = scalarTy(op);
    if (failed())
      return;
    RegLock r = useMut(args[0], 0, hint(op));
    e.bswap(8, r);
    shiftImm(x86::SHRi, 8, r, 64 - ty.bits);
    return define(op, std::move(r), true);
  }
  case Intrinsic::Fshl:
  case Intrinsic::Fshr:
    return compileFunnelShift(op, call.kind == Intrinsic::Fshl, args);
  case Intrinsic::Trap:
    return e.inst(x86::UD2);
  case Intrinsic::DebugTrap:
    return e.inst(x86::INT3);
  case Intrinsic::Pause:
    return e.inst(x86::PAUSE);
  case Intrinsic::ThreadLocalAddress:
    return compileThreadLocalAddress(op, args[0]);
  case Intrinsic::ThreadPointer:
  case Intrinsic::StackGuard: {
    RegLock r = allocGP(hint(op));
    Mem address{.segment = Segment::FS};
    if (call.kind == Intrinsic::StackGuard && m.stack_guard != ~0u)
      address = {.base = RIP, .segment = m.guard_segment, .reloc = Reloc::PC32, .symbol = m.stack_guard};
    else if (call.kind == Intrinsic::StackGuard)
      address = {.segment = m.guard_segment, .disp = 40};
    e.inst(x86::MOVrm, 8, r, address);
    return define(op, std::move(r));
  }
  case Intrinsic::Prefetch: {
    if (!f->constBits(args[3]))
      return fail("instruction prefetch");
    static constexpr X86Inst insts[] = {x86::PREFETCHNTA, x86::PREFETCHT2, x86::PREFETCHT1, x86::PREFETCHT0};
    return e.inst(insts[f->constBits(args[2]) & 3], 8, address(args[0]).mem);
  }
  case Intrinsic::VaStart:
    return compileVaStart(args[0]);
  case Intrinsic::VaCopy:
    return copyMemory(address(args[0]), address(args[1]), 24);
  case Intrinsic::IsFPClass:
    return compileFPClass(op, args[0], f->constBits(args[1]));
  case Intrinsic::CopySign:
    return compileCopySign(op, args);
  case Intrinsic::MinNum:
  case Intrinsic::MaxNum:
    return compileMinMaxNum(op, call.kind == Intrinsic::MinNum, args);
  case Intrinsic::FAbs:
    if (!isX87(op))
      return compileSignBit(op, args[0], x86::BTR);
    pushX87(args[0]);
    e.inst(x86::FABS);
    return popX87(op);
  case Intrinsic::Fma:
    if (!has(x86_fma) || isX87(op))
      return DirectCodeGen::compileIntrinsic(op, call, args);
    [[fallthrough]];
  case Intrinsic::FMulAdd: {
    if (isX87(op)) {
      pushX87(args[0]);
      pushX87(args[1]);
      e.inst(x86::FMULP);
      pushX87(args[2]);
      e.inst(x86::FADDP);
      return popX87(op);
    }
    bool is64 = scalarTy(op).size == 8;
    if (failed())
      return;
    RegLock a = useMut(args[0], 0, hint(op));
    if (has(x86_fma)) {
      // vfmadd213ss a, b, c
      const RegLock b = use(args[1]), c = use(args[2]);
      const VexFields v{.prefix = 0x66,
                        .map = 2,
                        .byte = 0xa9,
                        .is_wide = is64,
                        .reg = uint8_t(a - XMM0),
                        .other = uint8_t(b - XMM0)};
      e.vex(v, c - XMM0);
      return define(op, std::move(a));
    }
    instRV(is64 ? x86::MULSD : x86::MULSS, 4, a, args[1]);
    instRV(is64 ? x86::ADDSD : x86::ADDSS, 4, a, args[2]);
    return define(op, std::move(a));
  }
  case Intrinsic::AtomicLoad:
  case Intrinsic::AtomicStore:
  case Intrinsic::AtomicRMW:
  case Intrinsic::CmpXchg:
  case Intrinsic::Fence:
    return compileAtomic(op, call, args);
  case Intrinsic::InlineAsm:
    return compileInlineAsm(op, call, args);
#define INTRINSIC(Name, LLVMName)
#define X86_PACKED(Name, LLVMName, Commutes)                                                                           \
  case Intrinsic::Name:                                                                                                \
    return compileVectorInstruction(op, x86::Name, args);
#define X86_REGISTERS(Name, LLVMName)                                                                                  \
  case Intrinsic::Name:                                                                                                \
    return compileVectorInstruction(op, x86::Name, args);
#define X86_VECTOR(Name, LLVMName, Inst, Opcode)                                                                       \
  case Intrinsic::Name:                                                                                                \
    return compileVectorInstruction(op, x86::Inst, args);
#define X86_SCALAR(Name, LLVMName, Opcode)                                                                             \
  case Intrinsic::Name:                                                                                                \
    return compileCRC32(op, args);
#define X86_TEST(Name, LLVMName, Condition)                                                                            \
  case Intrinsic::Name:                                                                                                \
    return compileVectorTest(op, CC::Condition, args);
#include "IR/Intrinsics.def"
  default:
    return DirectCodeGen::compileIntrinsic(op, call, args);
  }
}

void X86DirectCodeGen::compileCast(OpId op) {
  if ((*f)[op].opc != Opcode::BitCast && (isX87(op) || isX87(f->operand(op, 0))))
    return compileX87Cast(op);
  DirectCodeGen::compileCast(op);
}

void X86DirectCodeGen::compileFNeg(OpId op) {
  return isX87(op) ? compileX87(op) : compileSignBit(op, f->operand(op, 0), x86::BTC);
}
} // namespace lamvil
