//===- Select.h - Instruction selection for AArch64 -------------*- C++ -*-===//
#pragma once

#include "CodeGen/InstructionSelector.h"
#include "Support/DenseMap.h"
#include "Target/AArch64/AArch64Encoder.h"

namespace lamvil {
class AArch64InstructionSelector final : public InstructionSelector {
public:
  explicit AArch64InstructionSelector(ModuleInfo &m)
      : InstructionSelector(m, {.bool_class = RegClass::GR32,
                                .move32 = MOpcode::MOVWrr,
                                .call = MOpcode::BL,
                                .first_arg = a64::X0,
                                .exception = a64::X0,
                                .selector = a64::X1,
                                .sret_result = NoReg,
                                .max_tail_call_args = 8,
                                .callee_saved = 0x3ffull << 19,
                                .max_parts = 4}) {}

private:
  //===--------------------------------------------------------------------===//
  // Values
  //===--------------------------------------------------------------------===//

  // The form for 32 bits comes first in the table, and that of a float.
  static MOpcode wide(MOpcode opc, bool is64) { return at(opc, is64); }
  static RegClass gpr(bool is64) { return is64 ? RegClass::GR64 : RegClass::GR32; }
  // `r` as an operand of 32 or 64 bits. The upper half may be arbitrary.
  MOperand as(MReg r, bool is64);
  // A register whose low `size` bytes are those of `v`.
  MReg lowBytes(OpId v, unsigned size);
  // The bits of the constant `v`, zero- or sign-extended.
  std::optional<int64_t> constant(OpId v, bool is_signed);
  MReg extend(OpId v, bool is_signed, unsigned bits) override;
  MReg extend(MReg r, PartTy from, bool is_signed, unsigned bits) override;
  void rematerialize(const Rematerialized &x) override;
  void defineInt(MReg r, uint64_t v);
  void defineFloat(MReg r, uint64_t bits);
  MReg intConstant(uint64_t v, bool is64) override;

  //===--------------------------------------------------------------------===//
  // Memory
  //===--------------------------------------------------------------------===//

  // An access of `size` bytes at `p`, in a form that a load or store has.
  MMem address(OpId p, uint32_t size, uint8_t align, bool is_volatile = false);
  bool isExtendedIndex(OpId v);
  void matchAddress(OpId p, MMem &a);
  // The accesses to one symbol in the block.
  struct SymbolUses {
    // The address with the lowest offset.
    OpId lowest;
    uint32_t count, num_ranges, last_call;
  };
  DenseMap<uint32_t, SymbolUses> symbol_uses;
  void beginBlock(BlockId b) override;
  void matchIndex(OpId v, int64_t scale, MMem &a);
  bool addDisp(MMem &a, int64_t disp);
  // Whether the instructions reach all of the accesses of `size` bytes at `a`.
  MMem legalize(MMem a, uint32_t size);
  // A register with the address `a`.
  MReg lea(const MMem &a);
  MMem symbolMem(uint32_t symbol, int64_t offset);
  MMem loadMem(OpId load);
  void load(MReg r, PartTy ty, const MMem &a);
  void store(OpId v, unsigned part, PartTy ty, const MMem &a);
  void loadChunk(MReg r, const MMem &a);
  void storeChunk(MReg r, const MMem &a);
  void copyMemory(const MMem &to, const MMem &from, uint64_t size);
  bool selectSmallMemory(const CallInfo &call, std::span<const OpId> args);

  //===--------------------------------------------------------------------===//
  // Operations
  //===--------------------------------------------------------------------===//

  Cond condition(OpId v) override;
  Cond compare(OpId op) override;
  // The condition of `op` if it joins two i1 by `and` or `or`, of which one is a compare that only it uses.
  std::optional<Cond> joinedCondition(OpId op);
  Cond compareWide(OpId op);
  static Cond floatCondition(unsigned pred);
  Cond compareFloat(OpId op);
  Cond compareInt(MReg r, int64_t v, bool is64, Pred p) override;
  Cond selectOverflow(OpId op) override;
  void setCC(MReg r, Cond c) override;
  // Makes the result of `op` all ones or 0.
  void defineMask(OpId op, Cond c, bool is64);

  MReg arithmetic(Opcode opc, MReg l, MReg r, bool is64) override;
  MReg shift(Opcode opc, MReg x, unsigned n, bool is64) override;
  MReg maskBits(MReg x, uint64_t mask, bool is64) override;
  MReg multiply(MReg x, int64_t by, bool is64) override { return addProduct(no_mreg, x, by, is64); }
  MReg subtractProduct(MReg x, MReg y, int64_t by, bool is64) override {
    return addProduct(x, y, int64_t(0 - uint64_t(by)), is64);
  }
  // base + x * by, or the product alone without `base`.
  MReg addProduct(MReg base, MReg x, int64_t by, bool is64);
  MReg signedRemainder(MReg x, unsigned n, bool is64) override;
  MReg addShifted(MReg x, MReg y, unsigned n, bool is64) override {
    return make(gpr(is64), wide(MOpcode::ADDWrs, is64), {use(x), use(y), imm(1 << 6 | n)});
  }
  MReg mulWide(MReg x, uint32_t by, bool is_signed) override;
  MReg mulHigh(MReg x, uint64_t by, bool is_signed) override;
  void selectDivisionBy(OpId op, OpId divisor, PartTy ty, bool is_signed, bool is_rem) override;
  MReg shiftLeft(MReg x, unsigned n, bool is64);
  // Bits [lsb, lsb + width) of `x`, extended.
  MReg extractBits(MReg x, unsigned lsb, unsigned width, bool is_signed, bool is64);
  MReg addConstant(MReg x, int64_t c, bool is64);

  // Whether only the current op uses `v`, an `opc` in the same block, so that
  // one instruction can do both. With `repeats`, also where the current op is a condition that several others compute.
  bool folds(OpId v, Opcode opc, bool repeats = false) const;
  // `v`, or if it is a shift by a constant, what it shifts. `kind_and_count` is
  // the immediate operand for the shift.
  OpId matchShift(OpId v, PartTy ty, unsigned &kind_and_count);
  // Also rotations, which only the logical instructions have.
  OpId matchShiftOrRotation(OpId v, PartTy ty, unsigned &kind_and_count);
  // `v`, or if it extends 8, 16 or 32 bits and shifts them left by up to 4, the
  // number whose low bits they are.
  OpId matchExtension(OpId v, bool is64, unsigned &kind_and_count);
  bool matchWideningMul(OpId mul, bool &is_signed, OpId &a, OpId &b);

  void selectOp(OpId op) override;
  void selectBinary(OpId op);
  // Defines `op` as `x`, plus 1 if `cond` is `value`.
  void increment(OpId op, MReg x, OpId cond, bool value, bool is64);
  void selectSum(OpId op, PartTy ty);
  void selectLogic(OpId op, PartTy ty);
  void selectShift(OpId op, PartTy ty);
  void selectMul(OpId op, PartTy ty);
  void selectWide(OpId op);
  void selectWideShift(OpId op);
  void selectFloat(OpId op, PartTy ty);
  void selectFMA(OpId op, OpId a, OpId b, OpId c);
  void selectCast(OpId op);
  void selectSelect(OpId op);
  // The instruction of the family of csel that also does the last step of
  // computing `v`, and what it does that to.
  MOpcode matchSelected(OpId v, PartTy ty, OpId &from);

  //===--------------------------------------------------------------------===//
  // Vectors of 128 bits
  //===--------------------------------------------------------------------===//

  void defineConstant(MReg r, Bits128 bits);
  // Selects `op` if it computes a vector of 128 bits or from one.
  bool selectVector(OpId op);
  void selectPacked(OpId op, MOpcode opc, OpId l, OpId r);
  void selectVectorBinary(OpId op);
  bool selectBitSelect(OpId op);
  bool selectShiftInsert(OpId op);
  void selectVectorShift(OpId op);
  void selectVectorProduct(OpId op);
  void selectVectorCompare(OpId op, MReg to);
  void selectVectorMinMax(OpId op);
  void selectShuffle(OpId op);
  MReg vectorReg(OpId v);
  void selectNeon(OpId op, std::span<const OpId> args);
  void selectNeonTable(OpId op, uint64_t word, std::span<const OpId> vectors);
  void selectNeonLoad(OpId op, std::span<const OpId> args);
  void selectNeonStore(std::span<const OpId> args);
  void copyToSequence(std::span<const OpId> vectors, MOperand *uses);
  void selectVectorInsert(OpId op);
  void selectVectorExtract(OpId op);
  void selectVectorCast(OpId op);
  // The register of 128 bits that has the vector `v` of 64 bits in its low half,
  // or in the high one if `is_high` is set.
  OpId halfOf(OpId v, bool &is_high) const;
  MReg halfVector(OpId v, bool &is_high);
  bool selectWideProduct(OpId op, OpId product, OpId sum, bool is_sub = false);
  bool selectWideSum(OpId op);
  bool isHighHalf(OpId v) const;
  bool haveSameHalf(OpId a, OpId b) const;
  std::optional<uint32_t> copiedLane(OpId v, OpId &from) const;
  bool selectByLane(OpId op, uint32_t word, OpId sum, OpId a, OpId b);

  void selectIntrinsic(OpId op, const CallInfo &call, std::span<const OpId> args) override;
  void selectAbs(OpId op, OpId v);
  void selectBitCount(OpId op, Intrinsic kind, OpId v);
  void selectFunnelShift(OpId op, bool is_left, std::span<const OpId> args);
  void selectFPClass(OpId op, OpId v, unsigned mask);
  void selectCopySign(OpId op, std::span<const OpId> args);
  void selectAtomic(OpId op, const CallInfo &call, std::span<const OpId> args);
  void selectThreadLocalAddress(OpId op, OpId v);
  void selectDynamicAlloca(OpId op);

  //===--------------------------------------------------------------------===//
  // Control flow
  //===--------------------------------------------------------------------===//

  MReg subtractInt(MReg r, int64_t v, bool is64) override { return addConstant(r, -v, is64); }
  Cond testBit(uint64_t mask, MReg bit, bool is64) override;
  void jumpToTable(uint32_t table, MReg index) override;
  void selectArguments() override;
  void lowerCall(const Signature &s, std::span<const OpId> args, OpId callee, uint32_t library, OpId op, bool is_vararg,
                 uint32_t pad, bool is_tail) override;
};
} // namespace lamvil
