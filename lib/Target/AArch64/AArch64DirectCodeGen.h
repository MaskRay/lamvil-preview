//===- AArch64DirectCodeGen.h - Direct code generation for AArch64 -*- C++ -*-//
#pragma once

#include "CodeGen/DirectCodeGen.h"
#include "Target/AArch64/AArch64Encoder.h"

namespace lamvil {
class AArch64DirectCodeGen final : public DirectCodeGen {
public:
  explicit AArch64DirectCodeGen(ModuleInfo &m) : DirectCodeGen(m, e, special_regs) {}
  std::string compile(const Func &f, uint32_t i, FunctionCode &out) override;

private:
  static const SpecialRegs special_regs;

  Addr symbolAddress(uint32_t symbol, int64_t offset) override;
  // An operand for `size` bytes at `a` that an instruction can have. It may
  // refer to x16.
  Mem legalize(const Mem &a, unsigned size);
  void access(a64::Access kind, Reg r, unsigned size, const Mem &a);
  // A register with the address `a`, which may be x16.
  Reg addressIn(const Mem &a);
  void load(Reg r, PartTy ty, const Mem &a) override;
  void loadSigned(Reg r, PartTy ty, const Mem &a) override { access(a64::Access::LoadSigned, r, ty.size, a); }
  void store(Reg r, PartTy ty, const Mem &a) override;
  bool storeImm(int64_t imm, PartTy ty, const Mem &a) override;
  void lea(Reg dst, const Mem &a) override;

  uint32_t jump(BlockId b) override;
  uint32_t jumpOn(uint8_t cc, BlockId b) override;

  void move(Reg dst, Reg src) override;
  void moveImm(Reg r, uint64_t imm) override { e.moveImm(r, imm); }
  void moveFPImm(Reg r, uint64_t bits, PartTy ty) override;
  void extend(Reg dst, Reg src, PartTy ty, bool is_signed) override;
  void addImm(Reg dst, Reg src, int64_t imm) override;
  void fillSign(Reg dst, Reg src) override { e.bitfield(/*is_signed=*/true, true, dst, src, 63, 1); }
  void addScaled(Reg dst, Reg base, Reg index, int64_t stride) override;
  bool setCC(Reg r, Cond c) override;
  // The value of an integer constant or a null pointer.
  std::optional<int64_t> constantInt(OpId v, bool is_signed);
  // Extends a narrow integer in its register.
  void widen(Reg r, PartTy ty, bool is_signed);

  bool foldsLoad(OpId user, OpId load) override;
  void prologue() override;
  void epilogue(Reg callee, bool is_notrack) override;
  void finish() override;

  void compileDynamicAlloca(OpId op) override;
  void compileFPCast(OpId op, PartTy from, PartTy to) override;
  void compileScalarSelect(OpId op) override;
  void compileFNeg(OpId op) override { compileFP(op, a64::FNEG, f->operands(op)); }
  // An instruction whose operands and result are scalars of one type.
  void compileFP(OpId op, a64::Inst i, std::span<const OpId> args);

  void compileBinary(OpId op) override;
  void compileShift(OpId op, PartTy ty);
  void compileDivision(OpId op, PartTy ty);
  void compileWide(OpId op);
  void compileWideShift(OpId op);
  Cond testBit0(Reg r) override;
  Cond compare(OpId op) override;
  Cond compareWide(OpId op);
  Cond compareImm(Reg r, bool is64, int64_t imm, bool greater) override;

  void call(Reg callee, uint32_t symbol, bool is_notrack) override;
  void compileIntrinsic(OpId op, const CallInfo &info, std::span<const OpId> args) override;
  void compileOverflow(OpId op, Intrinsic kind, std::span<const OpId> args);
  void compileAbs(OpId op, OpId v);
  void compileBitCount(OpId op, Intrinsic kind, OpId v);
  void compileFunnelShift(OpId op, bool is_left, std::span<const OpId> args);
  void compileFPClass(OpId op, OpId v, unsigned mask);
  void readVector(Reg r, OpId v);
  void defineVector(OpId op, RegLock r);
  void compileNeon(OpId op, std::span<const OpId> args);
  void compileNeonTable(OpId op, uint64_t word, std::span<const OpId> vectors);
  void compileNeonAccess(OpId op, std::span<const OpId> args);
  void compileCopySign(OpId op, std::span<const OpId> args);
  void compileThreadLocalAddress(OpId op, OpId v);
  uint64_t asmClobbers(const InlineAsm &a) const override;
  void compileInlineAsm(const CallInfo &call, std::span<const OpId> args);
  void compileAtomic(OpId op, const CallInfo &info, std::span<const OpId> args);
  void compileAtomicRMW(OpId op, AtomicOp kind, OpId v, PartTy ty, Reg address);

  AArch64Encoder e;
  // A load or store at `pos` whose offset is that of `disp` from the top of
  // the frame. finish() writes it, relative to sp.
  struct FrameAccess {
    uint32_t pos;
    int32_t disp;
    uint8_t log2_size;
  };
  OwnedVec<FrameAccess> frame_accesses;
  // The offsets of each "mov sp, x29" at the end of the function.
  OwnedVec<uint32_t> returns;
  // The function refers to x29.
  bool uses_frame = false;
  // The function has offsets or branches that are out of the reach of one
  // instruction, so it is compiled again.
  bool has_far_frame = false, has_far_branches = false;
};
} // namespace lamvil
