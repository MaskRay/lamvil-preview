//===- Select.h - Instruction selection for x86-64 -------------*- C++ -*-===//
#pragma once

#include "CodeGen/InstructionSelector.h"
#include "Target/X86/X86ABI.h"

namespace lamvil {
inline CC toCC(Pred p) {
  constexpr CC table[] = {CC::E, CC::NE, CC::A, CC::AE, CC::B, CC::BE, CC::G, CC::GE, CC::L, CC::LE};
  return table[unsigned(p)];
}

class X86InstructionSelector final : public InstructionSelector {
public:
  explicit X86InstructionSelector(ModuleInfo &m)
      : InstructionSelector(m, {.bool_class = RegClass::GR8,
                                .move32 = MOpcode::MOV32rr,
                                .call = MOpcode::CALL64pcrel32,
                                .first_arg = RDI,
                                .exception = RAX,
                                .selector = RDX,
                                .sret_result = RAX,
                                .max_tail_call_args = 5,
                                .callee_saved = 1 << RBX | 1 << RBP | 0xf << R12,
                                .max_parts = 2,
                                .ms_callee_saved = ms_callee_saved}) {}
  std::string select(const Func &f, uint32_t i, MFunction &out) {
    reg_save_area = ~0u;
    return InstructionSelector::select(f, i, out);
  }

private:
  //===--------------------------------------------------------------------===//
  // Values
  //===--------------------------------------------------------------------===//

  using InstructionSelector::low;
  // The low `size` bytes of `v`.
  MOperand low(OpId v, unsigned size);
  MReg extend(OpId v, bool is_signed, unsigned bits = 32) override;
  MReg extend(MReg r, PartTy from, bool is_signed, unsigned bits) override;
  bool extendsForFree(OpId v, unsigned depth);
  MReg signExtend64(OpId v);
  bool masksForFree(OpId v, unsigned bits, unsigned depth);
  MReg lowBits(OpId v, unsigned bits);
  // The immediate that `v` is in an operation of 32 or 64 bits, if it fits.
  std::optional<int64_t> immOperand(OpId v, bool is64);
  // The address `v` of a symbol as an immediate of 32 bits with a sign, if it is known when the program is linked.
  std::optional<MOperand> addressOperand(OpId v);
  void rematerialize(const Rematerialized &x) override;
  MReg intConstant(uint64_t v, bool is64) override;

  enum AluForm { RR, RM, RI, MR, MI };
  static MOpcode alu(AluOp op, AluForm form, unsigned size) {
    return at(MOpcode::ADD8rr, 20 * unsigned(op) + 4 * form + log2Of(size));
  }
  // `opc` of a 32-bit form that the 64-bit one follows.
  static MOpcode wide(MOpcode opc, bool is64) { return at(opc, is64); }

  //===--------------------------------------------------------------------===//
  // Memory
  //===--------------------------------------------------------------------===//

  // An access of `size` bytes at `p`.
  MMem address(OpId p, uint32_t size = 0, uint8_t align = 0, bool is_volatile = false);
  void matchAddress(OpId p, MMem &a);
  void matchIndex(OpId v, int64_t scale, MMem &a);
  bool addDisp(MMem &a, int64_t disp);
  bool foldsGEP(OpId op);
  MMem symbolMem(uint32_t symbol, int64_t offset);
  // The register with the address `a`.
  MReg lea(const MMem &a);
  MMem loadMem(OpId load);
  void load(MReg r, PartTy ty, const MMem &a);
  void store(OpId v, unsigned part, PartTy ty, const MMem &a);
  // Of the size of the access.
  MReg loadChunk(const MMem &a);
  void storeChunk(MReg r, const MMem &a);
  // The bytes that copyMemory() can have in registers.
  static constexpr uint32_t max_copy = 128;
  void copyMemory(const MMem &to, const MMem &from, uint64_t size);
  bool selectSmallMemory(const CallInfo &call, std::span<const OpId> args);

  //===--------------------------------------------------------------------===//
  // Operations
  //===--------------------------------------------------------------------===//

  Cond condition(OpId v) override;
  Cond compare(OpId op) override;
  Cond compareWide(OpId op);
  Cond compareFloat(OpId op);
  Cond testBits(OpId v, PartTy ty, CC cc);
  void setCC(MReg r, Cond c) override;
  Cond selectOverflow(OpId op) override;

  void selectOp(OpId op) override;
  void selectBinary(OpId op);
  void selectALU(OpId op, PartTy ty, AluOp alu_op);
  bool selectSum(OpId op, PartTy ty);
  // `base` may be no_mreg.
  MReg leaOf(MReg base, MReg index, unsigned scale, int32_t disp, bool is64);
  void selectAnd(OpId op, PartTy ty);
  bool selectRotate(OpId op, PartTy ty);
  void rotate(OpId op, OpId v, OpId count, bool is_left);
  MReg countRegister(OpId n, unsigned bits);
  void shiftCount(OpId n, unsigned bits);
  void selectShift(OpId op, PartTy ty);
  void selectMul(OpId op, PartTy ty);
  MReg multiply(MReg x, int64_t by, bool is64) override;
  MReg arithmetic(Opcode opc, MReg l, MReg r, bool is64) override;
  MReg shift(Opcode opc, MReg x, unsigned n, bool is64) override;
  MReg maskBits(MReg x, uint64_t mask, bool is64) override;
  MReg addToNegative(MReg x, unsigned n, bool is64) override;
  MReg mulWide(MReg x, uint32_t by, bool is_signed) override;
  MReg mulHigh(MReg x, uint64_t by, bool is_signed) override;
  void selectDivisionBy(OpId op, OpId divisor, PartTy ty, bool is_signed, bool is_rem) override;
  void selectWide(OpId op);
  void selectFloat(OpId op, PartTy ty);
  void selectCast(OpId op);
  void selectFPCast(OpId op, PartTy from, PartTy to);
  void selectSelect(OpId op);
  void selectVectorElement(OpId op);
  bool selectFloatSelect(OpId op, PartTy ty);
  void selectLoad(OpId op);
  void selectStore(OpId op);
  bool selectUpdate(OpId op);
  void selectGEP(OpId op);
  void selectDynamicAlloca(OpId op);
  // `v` from memory, if that is possible, or a register.
  MOperand floatOperand(OpId v, bool &is_mem);
  MReg toVector(MReg r);
  MReg fromVector(MReg r, RegClass c);
  // Copies of the `bits` of a float or double.
  MMem splat(uint64_t bits, bool is64);
  void changeSign(OpId op, MOpcode opc, OpId v);

  //===--------------------------------------------------------------------===//
  // Vectors of 128 bits
  //===--------------------------------------------------------------------===//

  void defineConstant(MReg r, Bits128 bits);
  bool lanesFit(OpId v, unsigned width, unsigned bits, unsigned depth = 6);
  bool isSigned16(OpId v);
  bool isMask(OpId v, unsigned width, unsigned depth = 6);
  MOperand vectorOperand(OpId v, bool &is_mem);
  void selectPacked(OpId op, MOpcode opc, OpId l, OpId r);
  // x * y + z with one rounding, also of vectors.
  void selectFused(OpId op, OpId x, OpId y, OpId z);
  // The operands are vectors, a third one of which goes to xmm0, and then a constant, which is the immediate.
  void selectVectorInstruction(OpId op, MOpcode opc, std::span<const OpId> args);
  // Whether the flags of PTEST of the two vectors satisfy `condition`.
  void selectVectorTest(OpId op, CC condition, std::span<const OpId> args);
  bool selectVector(OpId op);
  void selectVectorBinary(OpId op);
  void selectVectorCompare(OpId op, MReg to);
  void selectVectorSelect(OpId op);
  void selectShuffle(OpId op);
  bool selectOnFirst(OpId op, OpId base, OpId x);
  void selectVectorInsert(OpId op);
  void selectVectorExtract(OpId op);
  void selectVectorCast(OpId op);

  void lowerCall(const Signature &s, std::span<const OpId> args, OpId callee, uint32_t library, OpId op, bool is_vararg,
                 uint32_t pad, bool is_tail) override;
  void selectIntrinsic(OpId op, const CallInfo &call, std::span<const OpId> args) override;
  void selectAbs(OpId op, MReg x);
  OpId matchAbs(OpId op);
  bool selectHighestBit(OpId op, PartTy ty);
  void selectBitCount(OpId op, bool is_leading, std::span<const OpId> args);
  void selectPopCount(OpId op, OpId v);
  void selectFunnelShift(OpId op, bool is_left, std::span<const OpId> args);
  void selectFPClass(OpId op, OpId v, unsigned mask);
  // Whether the function may use the extensions of `features`.
  bool has(uint32_t features) const { return (info->x86_features & features) == features; }
  void selectRound(OpId op, Intrinsic kind, OpId v);
  void selectThreadLocalAddress(OpId op, OpId v);
  void selectVaStart(OpId list);
  void selectAtomic(OpId op, const CallInfo &call, std::span<const OpId> args);

  Cond compareInt(MReg r, int64_t v, bool is64, Pred p) override;
  MReg subtractInt(MReg r, int64_t v, bool is64) override;
  Cond testBit(uint64_t mask, MReg bit, bool is64) override;
  void jumpToTable(uint32_t table, MReg index) override;
  void selectArguments() override;

  // The frame object of the registers of variable arguments, or ~0.
  uint32_t reg_save_area = ~0u;
};
} // namespace lamvil
