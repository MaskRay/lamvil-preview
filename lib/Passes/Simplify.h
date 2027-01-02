//===- Simplify.h - Folds that create no instruction -----------*- C++ -*-===//
#pragma once

#include "IR/IR.h"
#include <optional>
#include <span>

namespace lamvil {
bool evaluate(Pred p, uint64_t a, uint64_t b, unsigned bits);
// Returns whether comparison `b` is true (1) or false (0) if comparison `a` of the same operands is `is_true`, or -1
// if that is not known. `a` and `b` may be any ops.
int isImplied(const Func &f, OpId b, OpId a, bool is_true);

inline bool isCommutative(Opcode opc) {
  return opc == Opcode::Add || opc == Opcode::Mul || opc == Opcode::And || opc == Opcode::Or || opc == Opcode::Xor ||
         opc == Opcode::FAdd || opc == Opcode::FMul || isMinMax(opc);
}

// Flags of a GEP that adds the constant offsets of two.
inline unsigned mergeOffsetFlags(unsigned a, unsigned b) {
  unsigned both = a & b;
  return both & InBounds ? both : both & ~unsigned(NSW);
}

// The values for which a comparison with a constant is true: `size` of them
// from `begin` on, modulo a power of two. 0: none or all.
struct ValueRange {
  uint64_t begin, size, mask;

  ValueRange(Pred p, uint64_t c, unsigned bits) : mask(lowBits(bits)) {
    uint64_t min = isSigned(p) ? 1ull << (bits - 1) : 0, distance = (c - min) & mask;
    p = toUnsigned(p);
    bool is_above = p == Pred::UGT || p == Pred::UGE;
    bool is_next = p == Pred::NE || p == Pred::UGT;
    begin = p == Pred::ULT || p == Pred::ULE ? min : (c + is_next) & mask;
    size = p == Pred::EQ   ? 1
           : p == Pred::NE ? mask
           : is_above      ? mask - distance + (p == Pred::UGE)
                           : distance + (p == Pred::ULE);
    size &= mask;
  }
  bool contains(const ValueRange &r) const {
    uint64_t distance = (r.begin - begin) & mask;
    return distance < size && r.size <= size - distance;
  }
};

// Returns the constant data from `ptr` to the end of its variable or to the next address in it, or an empty span.
std::span<const uint8_t> constantData(const Func &f, const ModuleInfo &m, OpId ptr);
// Returns the length of the constant string at `ptr`, or nullopt.
std::optional<uint64_t> stringLength(const Func &f, const ModuleInfo &m, OpId ptr);

// How deep possibleBits() and similar functions look into operands.
constexpr unsigned max_depth = 5;
// The bits of `v`, an integer, that may be set.
uint64_t possibleBits(const Func &f, const ModuleInfo &m, OpId v, unsigned depth = 0);

// An existing value or a constant that equals the result of `op`, or None.
// The operands of `op` are not replaced by other values already.
OpId simplify(Func &f, const ModuleInfo &m, OpId op);

// OwnFolds.cpp: what miniopt's simplify() does not know about casts, loads and calls.
OpId simplifyMore(Func &f, const ModuleInfo &m, OpId op);
// Whether all uses of the integer `v` are comparisons with 0 by == or !=.
bool isTestedForZero(const Func &f, OpId v);
// Inserts a call that reverses the bytes of the integer `v`.
OpId swapBytes(Func &f, ModuleInfo &m, OpId before, OpId v);
} // namespace lamvil
