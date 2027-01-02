//===- X86DirectCodeGen.h - Direct code generation for x86-64 ---*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
#pragma once

#include "CodeGen/DirectCodeGen.h"
#include "Target/X86/X86ABI.h"

namespace lamvil {
class X86DirectCodeGen final : public DirectCodeGen {
public:
  explicit X86DirectCodeGen(ModuleInfo &m) : DirectCodeGen(m, e, special_regs) {}

private:
  static const SpecialRegs special_regs;

  Addr symbolAddress(uint32_t symbol, int64_t offset) override;
  void load(Reg r, PartTy ty, const Mem &a) override;
  void loadSigned(Reg r, PartTy ty, const Mem &a) override {
    e.inst(ty.size == 1 ? x86::MOVSX8 : ty.size == 2 ? x86::MOVSX16 : x86::MOVSXD, 8, r, a);
  }
  void store(Reg r, PartTy ty, const Mem &a) override;
  bool storeImm(int64_t imm, PartTy ty, const Mem &a) override;
  void lea(Reg dst, const Mem &a) override;

  uint32_t jump(BlockId b) override;
  uint32_t jumpOn(uint8_t cc, BlockId b) override;
  struct CodeRange {
    uint32_t begin, size;
  };
  void relax(std::span<const CodeRange> drops);

  void move(Reg dst, Reg src) override;
  void moveImm(Reg r, uint64_t imm) override { e.movImm(r, imm); }
  void moveFPImm(Reg r, uint64_t bits, PartTy ty) override;
  void extend(Reg dst, Reg src, PartTy ty, bool is_signed) override;
  void shiftImm(X86Inst i, unsigned size, Reg r, int64_t amount) {
    if (amount)
      e.instImm(i, size, NoReg, r, amount);
  }
  void addImm(Reg dst, Reg src, int64_t imm) override;
  void fillSign(Reg dst, Reg src) override;
  void addScaled(Reg dst, Reg base, Reg index, int64_t stride) override;
  bool setCC(Reg r, Cond c) override;
  // The memory that `v` can be read from as an operand: the address of a
  // deferred load, or the slot if it is in no register.
  std::optional<Mem> memOperand(OpId v, Addr &hold);
  // a = a op v.
  void instRV(X86Inst i, unsigned size, Reg a, OpId v);
  void aluRV(AluOp op, unsigned size, Reg a, OpId v);
  // The immediate that `v` is in an operation of 4 or 8 bytes, if it fits.
  std::optional<int64_t> immOperand(OpId v, bool is64, bool is_signed = true);

  bool foldsLoad(OpId user, OpId load) override;
  void markJumpTarget() override;
  void prologue() override;
  void epilogue(Reg callee, bool is_notrack) override;
  void finish() override;

  void compileVectorElement(OpId op) override;
  void compileDynamicAlloca(OpId op) override;
  void compileCast(OpId op) override;
  void compileFPCast(OpId op, PartTy from, PartTy to) override;
  void compileScalarSelect(OpId op) override;
  void compileFNeg(OpId op) override;
  void compileSignBit(OpId op, OpId v, X86Inst change);

  void compileBinary(OpId op) override;
  void compileShift(OpId op, PartTy ty);
  void compileDivision(OpId op, PartTy ty);
  void compileWide(OpId op);
  Cond testBit0(Reg r) override;
  Cond compare(OpId op) override;
  Cond compareWide(OpId op);
  Cond compareX87(OpId op);
  Cond compareFloat(unsigned pred, bool &swap);
  Cond compareImm(Reg r, bool is64, int64_t imm, bool greater) override;

  void call(Reg callee, uint32_t symbol, bool is_notrack) override;
  void copyByVal(const Addr &dst, OpId v, uint64_t size) override;
  void compileIntrinsic(OpId op, const CallInfo &info, std::span<const OpId> args) override;
  void compileOverflow(OpId op, Intrinsic kind, std::span<const OpId> args);
  void compileAbs(OpId op, OpId v);
  void minMax(Reg l, Reg r, CC keep);
  void compileBitCount(OpId op, bool is_leading, OpId v);
  void compilePopCount(OpId op, OpId v);
  void compileFunnelShift(OpId op, bool is_left, std::span<const OpId> args);
  void compileFPClass(OpId op, OpId v, unsigned mask);
  void compileX87Class(OpId op, OpId v, unsigned mask);
  // Whether the function may use the extensions of `features`.
  bool has(uint32_t features) const { return (info->x86_features & features) == features; }
  void compileRound(OpId op, Intrinsic kind, OpId v);
  void compileCopySign(OpId op, std::span<const OpId> args);
  void compileMinMaxNum(OpId op, bool is_min, std::span<const OpId> args);
  void compileThreadLocalAddress(OpId op, OpId v);
  void compileVaStart(OpId list);
  void compileAtomic(OpId op, const CallInfo &info, std::span<const OpId> args);
  uint64_t asmClobbers(const InlineAsm &a) const override;
  void compileInlineAsm(OpId op, const CallInfo &call, std::span<const OpId> args);
  // An instruction of SSE on vectors, whose first operand is also its result. `args`: vectors, a third one of which
  // goes to xmm0, and then a constant, which is the immediate.
  void compileVectorInstruction(OpId op, X86Inst inst, std::span<const OpId> args);
  // Whether the flags of PTEST of the two vectors satisfy `condition`.
  void compileVectorTest(OpId op, CC condition, std::span<const OpId> args);
  // CRC32 of args[1], of 1 to 8 bytes, into args[0].
  void compileCRC32(OpId op, std::span<const OpId> args);
  void compileAtomicLoop(OpId op, AtomicOp kind, OpId p, OpId v, PartTy ty);

  // Values of the x87 type are only in memory.
  bool isX87(OpId v) { return typeOf(v).is_x87; }
  void pushX87(OpId v);
  void popX87(OpId op);
  void compileX87(OpId op);
  void compileX87Cast(OpId op);
  void loadControlWord(bool truncate, int32_t saved);
  void loadX87Results(OpId v) override;
  void storeX87Result(OpId op, const ABIPart &p) override;

  X86Encoder e;
  // Offsets of "sub rsp, imm32" and of each "mov rsp, rbp".
  // Where the prologue touches whole pages, for ModuleInfo::probes_stack, and where it subtracts the rest.
  uint32_t drop_pages = 0, sub_rsp = 0;
  OwnedVec<uint32_t> restore_rsp;
  // The register save area of a variadic function.
  int32_t reg_save_area = 0;
};
} // namespace lamvil
