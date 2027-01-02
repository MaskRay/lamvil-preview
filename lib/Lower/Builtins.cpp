//===- Builtins.cpp - Operations that look like calls ---------------------===//
#include "Lower/FunctionLowering.h"
#include "Support/X86Features.h"

using namespace lamvil;
using namespace lamvil::hir;
using Int = unsigned __int128;
using HK = hir::TypeKind;

//===----------------------------------------------------------------------===//
// Floating-point numbers
//===----------------------------------------------------------------------===//

OpId FunctionLowering::signBit(OpId v, QualType type) {
  if (type->kind != HK::LongDouble) {
    const TypeId bits = type->kind == HK::Float ? l.i32 : l.i64;
    return compare(8, bitCast(v, bits), integer(bits, 0));
  }
  OpId slot = newSlot(l.x87, 16);
  storeValue(v, slot, 16);
  return compare(8, loadValue(l.i16, pointerOffset(slot, 8), 8), integer(l.i16, 0));
}

// Whether the highest bit behind the point is set, which makes a NaN a quiet one.
OpId FunctionLowering::quietBit(OpId v, QualType type) {
  TypeId bits = type->kind == HK::Float ? l.i32 : l.i64;
  if (type->kind != HK::LongDouble) {
    v = bitCast(v, bits);
  } else {
    const OpId slot = newSlot(l.x87, 16);
    storeValue(v, slot, 16);
    v = loadValue(bits, slot, 16);
  }
  const OpId mask = integer(bits, uint64_t(1) << (formatOf(type).precision - 2));
  return compare(Pred::NE, arithmetic(Opcode::And, v, mask), integer(bits, 0));
}

// Exchanges ever larger groups of bits, then the bytes.
OpId FunctionLowering::reverseBits(OpId v) {
  const TypeId type = f[v].type;
  static constexpr uint64_t masks[] = {0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f};
  for (unsigned i = 0; i != 3; ++i) {
    const OpId mask = integer(type, masks[i]), n = integer(type, 1 << i);
    const OpId high = arithmetic(Opcode::Shl, arithmetic(Opcode::And, v, mask), n);
    v = arithmetic(Opcode::Or, high, arithmetic(Opcode::And, arithmetic(Opcode::LShr, v, n), mask));
  }
  return type == l.i8 ? v : intrinsic(Intrinsic::Bswap, type, {v});
}

// `classes`: as LLVM's FPClassTest.
OpId FunctionLowering::isFPClass(OpId v, QualType type, unsigned classes) {
  constexpr unsigned nan = 3, infinity = 0x204, normal = 0x108, subnormal = 0x90, zero = 0x60;
  auto magnitude = [&] { return intrinsic(Intrinsic::FAbs, f[v].type, {v}); };
  const FloatFormat format = formatOf(type);
  const Int least_normal = type->kind == HK::Float        ? Int(1) << 23
                           : type->kind == HK::LongDouble ? Int(1) << 64 | Int(1) << 63
                                                          : Int(1) << 52;
  OpId infinite = constant(SoftFloat(format).infinity(), type);
  switch (classes) {
  case nan:
    return compareFloat(8, v, v);
  case infinity:
    return compareFloat(1, magnitude(), infinite);
  case normal | subnormal | zero:
    return compareFloat(4, magnitude(), infinite);
  case zero:
    return compareFloat(1, v, constant(0, type));
  case normal: {
    OpId x = magnitude(), is_finite = compareFloat(4, x, infinite);
    return append(Opcode::And, l.i1, 0, {is_finite, compareFloat(3, x, constant(least_normal, type))});
  }
  case subnormal: {
    OpId x = magnitude(), is_small = compareFloat(4, x, constant(least_normal, type));
    return append(Opcode::And, l.i1, 0, {is_small, compareFloat(2, x, constant(0, type))});
  }
  default: {
    OpId result = integer(l.i1, 0);
    for (unsigned group : {nan, infinity, normal, subnormal, zero}) {
      const unsigned part = classes & group;
      if (!part)
        continue;
      OpId holds = isFPClass(v, type, group);
      if (part != group) {
        // Half of it: quiet or signaling, negative or positive.
        OpId is_half = group == nan ? quietBit(v, type) : signBit(v, type);
        if (part == 1 || (group != nan && !(part & 0x3c)))
          is_half = arithmetic(Opcode::Xor, is_half, integer(l.i1, 1));
        holds = arithmetic(Opcode::And, holds, is_half);
      }
      result = arithmetic(Opcode::Or, result, holds);
    }
    return result;
  }
  }
}

//===----------------------------------------------------------------------===//
// Vectors
//===----------------------------------------------------------------------===//

// The predicate of a comparison of float vectors, or 0.
static unsigned floatPredicateOf(Builtin id) {
  switch (id) {
  case Builtin::__builtin_ia32_cmpeqps:
  case Builtin::__builtin_ia32_cmpeqpd:
  case Builtin::__builtin_ia32_cmpeqss:
  case Builtin::__builtin_ia32_cmpeqsd:
  case Builtin::__builtin_ia32_comieq:
  case Builtin::__builtin_ia32_comisdeq:
  case Builtin::__builtin_ia32_ucomieq:
  case Builtin::__builtin_ia32_ucomisdeq:
    return OEQ;
  case Builtin::__builtin_ia32_cmpltps:
  case Builtin::__builtin_ia32_cmpltpd:
  case Builtin::__builtin_ia32_cmpltss:
  case Builtin::__builtin_ia32_cmpltsd:
  case Builtin::__builtin_ia32_comilt:
  case Builtin::__builtin_ia32_comisdlt:
  case Builtin::__builtin_ia32_ucomilt:
  case Builtin::__builtin_ia32_ucomisdlt:
    return OLT;
  case Builtin::__builtin_ia32_cmpleps:
  case Builtin::__builtin_ia32_cmplepd:
  case Builtin::__builtin_ia32_cmpless:
  case Builtin::__builtin_ia32_cmplesd:
  case Builtin::__builtin_ia32_comile:
  case Builtin::__builtin_ia32_comisdle:
  case Builtin::__builtin_ia32_ucomile:
  case Builtin::__builtin_ia32_ucomisdle:
    return OLE;
  case Builtin::__builtin_ia32_cmpunordps:
  case Builtin::__builtin_ia32_cmpunordpd:
  case Builtin::__builtin_ia32_cmpunordss:
  case Builtin::__builtin_ia32_cmpunordsd:
    return UNO;
  case Builtin::__builtin_ia32_cmpneqps:
  case Builtin::__builtin_ia32_cmpneqpd:
  case Builtin::__builtin_ia32_cmpneqss:
  case Builtin::__builtin_ia32_cmpneqsd:
  case Builtin::__builtin_ia32_comineq:
  case Builtin::__builtin_ia32_comisdneq:
  case Builtin::__builtin_ia32_ucomineq:
  case Builtin::__builtin_ia32_ucomisdneq:
    return UNE;
  case Builtin::__builtin_ia32_cmpnltps:
  case Builtin::__builtin_ia32_cmpnltpd:
  case Builtin::__builtin_ia32_cmpnltss:
  case Builtin::__builtin_ia32_cmpnltsd:
    return UGE;
  case Builtin::__builtin_ia32_cmpnleps:
  case Builtin::__builtin_ia32_cmpnlepd:
  case Builtin::__builtin_ia32_cmpnless:
  case Builtin::__builtin_ia32_cmpnlesd:
    return UGT;
  case Builtin::__builtin_ia32_cmpordps:
  case Builtin::__builtin_ia32_cmpordpd:
  case Builtin::__builtin_ia32_cmpordss:
  case Builtin::__builtin_ia32_cmpordsd:
    return ORD;
  case Builtin::__builtin_ia32_comigt:
  case Builtin::__builtin_ia32_comisdgt:
  case Builtin::__builtin_ia32_ucomigt:
  case Builtin::__builtin_ia32_ucomisdgt:
    return OGT;
  case Builtin::__builtin_ia32_comige:
  case Builtin::__builtin_ia32_comisdge:
  case Builtin::__builtin_ia32_ucomige:
  case Builtin::__builtin_ia32_ucomisdge:
    return OGE;
  default:
    return 0;
  }
}

// As MINSS and MAXSS do, returns `b` if one of them is a NaN or both are zeros.
OpId FunctionLowering::lesserOrGreater(bool is_min, OpId a, OpId b) {
  return select(compareFloat(is_min ? OLT : OGT, a, b, /*is_signaling=*/true), a, b);
}

// Element i is element index(i) of the vectors `a` and `b` of type `from`, and undefined for ~0.
OpId FunctionLowering::shuffle(OpId a, OpId b, QualType from, QualType to,
                               const std::function<uint32_t(uint64_t)> &index) {
  const uint64_t count = from->count;
  if (const auto part = vectorPartType(from); part && sizeOf(from) <= 16 && vectorPartType(to)) {
    // The number of elements of a part, where those of `b` begin.
    const uint32_t size = 16 / sizeOf(from.element());
    return makeVectorOfParts(to, [&](uint64_t offset) {
      std::vector<uint32_t> mask(size, ~0u);
      for (uint64_t i = 0, first = offset / 16 * size; i != size && first + i < to->count; ++i)
        if (const uint32_t j = index(first + i); j != ~0u)
          mask[i] = j < count ? j : size + j - count;
      OpId x = vectorPart(a, from, 0), y = vectorPart(b, from, 0);
      // ZIP2 of two vectors of 8 bytes is the high half of ZIP1.
      const uint32_t half = count / 2;
      bool is_zip2 = count != size && half;
      for (uint32_t i = 0; i != size; ++i)
        is_zip2 &= mask[i] == (i < count ? half + i / 2 + i % 2 * size : ~0u);
      if (is_zip2) {
        SmallVector<uint32_t, 16> zip1, high;
        for (uint32_t i = 0; i != size; ++i) {
          zip1.push_back(i / 2 + i % 2 * size);
          high.push_back(i < count ? count + i : ~0u);
        }
        x = append(Opcode::ShuffleVector, *part, size, {x, y}, f.addWords(zip1));
        return append(Opcode::ShuffleVector, *part, size, {x, poison(*part)}, f.addWords(high));
      }
      // Two vectors of 8 bytes are one of 16, unless ZIP1, TRN1 or TRN2 takes elements from both or INS replaces some.
      const bool is_in_pairs = mask[0] < 2 && mask[1] == size + mask[0];
      bool has_second = false, is_replaced = true;
      for (uint32_t i = 0; i != size; ++i)
        if (mask[i] != ~0u)
          has_second |= mask[i] >= size, is_replaced &= mask[i] == i || mask[i] >= size;
      if (count != size && has_second && !is_in_pairs && !is_replaced) {
        std::vector<uint32_t> halves(size);
        for (uint32_t i = 0; i != size; ++i)
          halves[i] = i < count ? i : size + i - count;
        x = append(Opcode::ShuffleVector, *part, size, {x, y}, f.addWords(halves));
        y = poison(*part);
        for (uint32_t &j : mask)
          if (j != ~0u && j >= size)
            j -= size - count;
      }
      return append(Opcode::ShuffleVector, *part, size, {x, y}, f.addWords(mask));
    });
  }
  return makeVector(to, [&](uint64_t i) {
    const uint32_t j = index(i);
    return j == ~0u ? poison(l.valueType(from.element())) : vectorElement(j < count ? a : b, from, j % count);
  });
}

// Shifts the elements of `v` by the i32 `n`. As in the instructions, all bits are shifted out if it is too large.
OpId FunctionLowering::shiftElements(Opcode opc, OpId v, QualType type, OpId n) {
  const uint64_t bits = 8 * sizeOf(type.element());
  const TypeId element = l.integerType(bits);
  const OpId in_range = compare(Pred::ULT, n, integer(l.i32, bits));
  OpId keep = OpId::None;
  if (opc == Opcode::AShr) {
    n = select(in_range, n, integer(l.i32, bits - 1));
  } else {
    n = arithmetic(Opcode::And, n, integer(l.i32, bits - 1));
    keep = append(Opcode::SExt, element, 0, {in_range});
  }
  if (bits != 32)
    n = append(bits < 32 ? Opcode::Trunc : Opcode::ZExt, element, 0, {n});
  auto shift = [&](OpId x, OpId by, OpId mask) {
    const OpId shifted = arithmetic(opc, x, by);
    return mask == OpId::None ? shifted : arithmetic(Opcode::And, shifted, mask);
  };
  if (const auto part = vectorPartType(type))
    return makeVectorOfParts(type, [&](uint64_t offset) {
      return shift(vectorPart(v, type, offset), splat(n, *part), keep == OpId::None ? keep : splat(keep, *part));
    });
  return makeVector(type, [&](uint64_t i) { return shift(vectorElement(v, type, i), n, keep); });
}

OpId FunctionLowering::elementwiseBuiltin(const Node &n, std::span<const NodeId> args) {
  const Builtin id = Builtin(n.extra);
  const QualType type = n.type->isVector() ? n.type.element() : n.type;
  const TypeId element = l.valueType(type);
  if (type->isBitInt())
    return fail("elementwise operation of a _BitInt", element);
  const bool is_signed = type->isInteger() && isSigned(type), is_float = type->isFloat();
  const OpId a = scalar(args[0]), b = args.size() > 1 ? scalar(args[1]) : OpId::None;
  if (id == Builtin::elementwise_fma) {
    const OpId c = scalar(args[2]);
    if (type->kind == HK::Float16)
      return fail("fma of _Float16", element);
    auto fused = [&](OpId x, OpId y, OpId z) { return intrinsic(Intrinsic::Fma, f[x].type, {x, y, z}); };
    if (!n.type->isVector())
      return fused(a, b, c);
    if (l.hasFMA() && vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t i) {
        return fused(vectorPart(a, n.type, i), vectorPart(b, n.type, i), vectorPart(c, n.type, i));
      });
    return makeVector(n.type, [&](uint64_t i) {
      return fused(vectorElement(a, n.type, i), vectorElement(b, n.type, i), vectorElement(c, n.type, i));
    });
  }
  auto compute = [&](OpId x, OpId y) {
    switch (id) {
    case Builtin::elementwise_abs:
      return is_float    ? intrinsic(Intrinsic::FAbs, element, {x})
             : is_signed ? intrinsic(Intrinsic::Abs, element, {x, integer(l.i1, 0)})
                         : x;
    case Builtin::elementwise_sqrt:
      return intrinsic(Intrinsic::Sqrt, element, {x});
    case Builtin::elementwise_max:
      return is_float ? intrinsic(Intrinsic::MaxNum, element, {x, y})
                      : select(compare(is_signed ? Pred::SGT : Pred::UGT, x, y), x, y);
    case Builtin::elementwise_min:
      return is_float ? intrinsic(Intrinsic::MinNum, element, {x, y})
                      : select(compare(is_signed ? Pred::SLT : Pred::ULT, x, y), x, y);
    default: {
      const bool is_add = id == Builtin::elementwise_add_sat;
      const Intrinsic kind = is_add      ? is_signed ? Intrinsic::SAddOverflow : Intrinsic::UAddOverflow
                             : is_signed ? Intrinsic::SSubOverflow
                                         : Intrinsic::USubOverflow;
      OpId both = intrinsic(kind, l.pairType(element, l.i1), {x, y}), limit;
      if (is_signed) {
        // The opposite sign of the wrapped result, and all other bits its complement.
        const unsigned bits = widthOf(type);
        OpId sign = arithmetic(Opcode::AShr, extract(both, 0, element), integer(element, bits - 1));
        limit = arithmetic(Opcode::Xor, sign, arithmetic(Opcode::Shl, integer(element, 1), integer(element, bits - 1)));
      } else {
        limit = arithmetic(Opcode::Sub, integer(element, 0), integer(element, is_add));
      }
      return append(Opcode::Select, element, 0, {extract(both, 1, l.i1), limit, extract(both, 0, element)});
    }
    }
  };
  if (!n.type->isVector())
    return compute(a, b);
  return makeVector(n.type, [&](uint64_t i) {
    const OpId x = vectorElement(a, n.type, i);
    return compute(x, b != OpId::None ? vectorElement(b, n.type, i) : b);
  });
}

//===----------------------------------------------------------------------===//
// Arithmetic with overflow
//===----------------------------------------------------------------------===//

// Whether the product of two i128 needs more bits, from products of the halves.
OpId FunctionLowering::productOverflow(OpId a, OpId b, TypeId type, bool is_signed) {
  const OpId zero = integer(type, 0), half = integer(type, 64), mask = constant(~uint64_t(0), {});
  const OpId is_negative = is_signed ? compare(8, arithmetic(Opcode::Xor, a, b), zero) : integer(l.i1, 0);
  auto magnitude = [&](OpId v) {
    if (!is_signed)
      return v;
    const OpId sign = arithmetic(Opcode::AShr, v, integer(type, 127));
    return arithmetic(Opcode::Sub, arithmetic(Opcode::Xor, v, sign), sign);
  };
  auto low = [&](OpId v) { return arithmetic(Opcode::And, v, mask); };
  auto high = [&](OpId v) { return arithmetic(Opcode::LShr, v, half); };
  a = magnitude(a), b = magnitude(b);
  const OpId a0 = low(a), a1 = high(a), b0 = low(b), b1 = high(b);
  const OpId p0 = arithmetic(Opcode::Mul, a0, b0), p1 = arithmetic(Opcode::Mul, a1, b0),
             p2 = arithmetic(Opcode::Mul, a0, b1);
  const OpId middle = arithmetic(Opcode::Add, arithmetic(Opcode::Add, high(p0), low(p1)), low(p2));
  OpId overflow = arithmetic(Opcode::And, compare(1, a1, zero), compare(1, b1, zero));
  for (OpId v : {p1, p2, middle})
    overflow = arithmetic(Opcode::Or, overflow, compare(1, high(v), zero));
  if (!is_signed)
    return overflow;
  // The magnitude is at most 2^127 - 1, or 2^127 of a negative number.
  const OpId product = arithmetic(Opcode::Or, arithmetic(Opcode::Shl, middle, half), low(p0));
  const OpId largest =
      arithmetic(Opcode::Sub, arithmetic(Opcode::Shl, integer(type, 1), integer(type, 127)),
                 append(Opcode::ZExt, type, 0, {append(Opcode::Xor, l.i1, 0, {is_negative, integer(l.i1, 1)})}));
  return arithmetic(Opcode::Or, overflow, compare(2, product, largest));
}

// Operands or results of 128 bits, some with a sign and some without: arithmetic on signs and magnitudes.
OpId FunctionLowering::mixedOverflow(Builtin id, std::span<const NodeId> args, QualType to) {
  const TypeId type = l.integerType(128);
  const OpId zero = integer(type, 0);
  auto wide = [&](OpId bit) { return append(Opcode::ZExt, type, 0, {bit}); };
  auto negateIf = [&](OpId bit, OpId v) {
    const OpId mask = arithmetic(Opcode::Sub, zero, wide(bit));
    return arithmetic(Opcode::Sub, arithmetic(Opcode::Xor, v, mask), mask);
  };
  OpId sign[2], magnitude[2];
  for (unsigned i = 0; i != 2; ++i) {
    const QualType from = body[args[i]].type;
    OpId v = scalar(args[i]);
    if (widthOf(from) != 128)
      v = append(isSigned(from) ? Opcode::SExt : Opcode::ZExt, type, 0, {v});
    sign[i] = isSigned(from) ? compare(8, v, zero) : integer(l.i1, 0);
    magnitude[i] = isSigned(from) ? negateIf(sign[i], v) : v;
  }
  const Place place{pointer(args[2]), to, alignOf(to), to.isVolatile()};
  OpId result, is_negative, overflow;
  if (id == Builtin::MulWithOverflow) {
    result = arithmetic(Opcode::Mul, magnitude[0], magnitude[1]);
    is_negative = append(Opcode::Xor, l.i1, 0, {sign[0], sign[1]});
    overflow = productOverflow(magnitude[0], magnitude[1], type, false);
  } else {
    // With different signs it is a difference, which has the sign of the larger one.
    if (id == Builtin::SubWithOverflow)
      sign[1] = append(Opcode::Xor, l.i1, 0, {sign[1], integer(l.i1, 1)});
    const OpId differ = append(Opcode::Xor, l.i1, 0, {sign[0], sign[1]});
    const OpId sum = arithmetic(Opcode::Add, magnitude[0], negateIf(differ, magnitude[1]));
    const OpId is_less = append(Opcode::And, l.i1, 0, {differ, compare(4, magnitude[0], magnitude[1])});
    result = negateIf(is_less, sum);
    is_negative = append(Opcode::Xor, l.i1, 0, {sign[0], is_less});
    overflow = append(Opcode::And, l.i1, 0,
                      {append(Opcode::Xor, l.i1, 0, {differ, integer(l.i1, 1)}), compare(4, sum, magnitude[0])});
  }
  // The largest magnitude of the type is one more for a negative number, or 0 without a sign.
  const unsigned width = widthOf(to);
  const OpId positive = append(Opcode::Xor, l.i1, 0, {is_negative, integer(l.i1, 1)});
  OpId largest;
  if (isSigned(to))
    largest =
        arithmetic(Opcode::Sub, arithmetic(Opcode::Shl, integer(type, 1), integer(type, width - 1)), wide(positive));
  else
    largest = arithmetic(
        Opcode::And, arithmetic(Opcode::Sub, zero, wide(positive)),
        arithmetic(Opcode::LShr, arithmetic(Opcode::Sub, zero, integer(type, 1)), integer(type, 128 - width)));
  overflow = arithmetic(Opcode::Or, overflow, compare(2, result, largest));
  result = negateIf(is_negative, result);
  store(place, width == 128 ? result : append(Opcode::Trunc, l.integerType(width), 0, {result}));
  return overflow;
}

OpId FunctionLowering::overflowBuiltin(const Node &n, std::span<const NodeId> args) {
  const Builtin id = Builtin(n.extra);
  const bool is_mul = id == Builtin::MulWithOverflow;
  const QualType types[] = {body[args[0]].type, body[args[1]].type, body[args[2]].type.element()};
  // The exact result of the operands as numbers of this type is right, or the intrinsic says that it is not.
  bool is_signed = false;
  unsigned width = 0;
  for (QualType t : types) {
    if (t->isBitInt())
      return fail("overflow of a _BitInt", l.i1);
    is_signed |= isSigned(t);
  }
  for (QualType t : types)
    width = std::max(width, widthOf(t) + (is_signed && !isSigned(t)));
  width = std::max(8u, std::bit_ceil(width));
  if (width > 128)
    return mixedOverflow(id, args, types[2]);
  const TypeId wide = l.integerType(width);
  OpId v[2];
  for (unsigned i = 0; i != 2; ++i) {
    v[i] = scalar(args[i]);
    if (widthOf(types[i]) != width)
      v[i] = append(isSigned(types[i]) ? Opcode::SExt : Opcode::ZExt, wide, 0, {v[i]});
  }
  const Place to{pointer(args[2]), types[2], alignOf(types[2]), types[2].isVolatile()};
  const unsigned width_a = widthOf(types[0]), width_b = widthOf(types[1]);
  OpId result, overflow = integer(l.i1, 0);
  // The product of two unsigned numbers needs the bit of the sign, too: unsigned * unsigned in long.
  const bool needs_sign = is_signed && !isSigned(types[0]) && !isSigned(types[1]);
  if (is_mul ? width_a + width_b + needs_sign <= width
             : (is_signed || id != Builtin::SubWithOverflow) && std::max(width_a, width_b) < width) {
    result = append(is_mul                           ? Opcode::Mul
                    : id == Builtin::AddWithOverflow ? Opcode::Add
                                                     : Opcode::Sub,
                    wide, 0, {v[0], v[1]});
  } else if (is_mul && width == 128) {
    result = arithmetic(Opcode::Mul, v[0], v[1]);
    overflow = productOverflow(v[0], v[1], wide, is_signed);
  } else {
    const Intrinsic kind = is_mul ? (is_signed ? Intrinsic::SMulOverflow : Intrinsic::UMulOverflow)
                           : id == Builtin::AddWithOverflow
                               ? (is_signed ? Intrinsic::SAddOverflow : Intrinsic::UAddOverflow)
                               : (is_signed ? Intrinsic::SSubOverflow : Intrinsic::USubOverflow);
    OpId both = intrinsic(kind, l.pairType(wide, l.i1), {v[0], v[1]});
    result = extract(both, 0, wide), overflow = extract(both, 1, l.i1);
  }
  const unsigned to_width = widthOf(types[2]);
  OpId stored = result;
  if (to_width != width || isSigned(types[2]) != is_signed) {
    if (to_width != width)
      stored = append(Opcode::Trunc, l.integerType(to_width), 0, {result});
    // Does the number survive?
    OpId is_lost;
    if (to_width != width) {
      OpId back = append(isSigned(types[2]) ? Opcode::SExt : Opcode::ZExt, wide, 0, {stored});
      is_lost = compare(1, back, result);
    } else {
      is_lost = compare(8, result, integer(wide, 0));
    }
    overflow = arithmetic(Opcode::Or, is_lost, overflow);
  }
  store(to, stored);
  return overflow;
}

//===----------------------------------------------------------------------===//
// Atomic operations
//===----------------------------------------------------------------------===//

// `order`: as __ATOMIC_RELAXED and its like. Only the strongest needs other instructions.
static AtomicInfo orderOf(uint32_t order) { return {AtomicOp::Other, order >= 5}; }

OpId FunctionLowering::atomicLoad(TypeId type, OpId address, uint32_t order) {
  if (m.types[type].size > l.options.max_atomic_size) {
    const OpId old = newSlot(type, 16);
    wideAtomicFunction(Builtin::__atomic_load, address, {old, integer(l.i32, order)});
    return loadValue(type, old, 16);
  }
  if (type == l.i128) {
    // Writes 0 if the object is 0, and otherwise nothing.
    const OpId zero = integer(type, 0);
    OpId is_equal;
    return compareExchange(address, zero, zero, is_equal);
  }
  return intrinsic(Intrinsic::AtomicLoad, type, {address}, true, orderOf(order));
}

// A store or a fence. If `order` is not constant yet, such as in the functions of std::atomic, both cases are there for
// the inliner to choose from.
void FunctionLowering::withOrder(Intrinsic id, std::initializer_list<OpId> operands, OpId order) {
  if (f[order].opc == Opcode::ConstInt) {
    intrinsic(id, l.void_type, operands, true, orderOf(uint32_t(f.constBits(order))));
    return;
  }
  const LabelId strongest = newLabel(), weaker = newLabel(), end = newLabel();
  branch(compare(Pred::EQ, order, integer(l.i32, 5)), strongest, weaker);
  place(strongest);
  intrinsic(id, l.void_type, operands, true, orderOf(5));
  branch(end);
  place(weaker);
  intrinsic(id, l.void_type, operands, true, orderOf(0));
  place(end);
}

void FunctionLowering::atomicStore(OpId v, OpId address, OpId order) {
  const TypeId type = f[v].type;
  if (m.types[type].size > l.options.max_atomic_size) {
    const OpId p = newSlot(type, 16);
    storeValue(v, p, 16);
    wideAtomicFunction(Builtin::__atomic_store, address, {p, order});
  } else if (type == l.i128) {
    atomicExchange(address, v);
  } else {
    withOrder(Intrinsic::AtomicStore, {v, address}, order);
  }
}

// Returns what was there. `v` is an integer.
OpId FunctionLowering::atomicExchange(OpId address, OpId v) {
  const TypeId type = f[v].type;
  if (type == l.i128)
    return atomicLoop(type, address, [&](OpId) { return v; });
  return intrinsic(Intrinsic::AtomicRMW, type, {address, v}, true, {AtomicOp::Xchg, true});
}

// Returns what was there. The values are integers.
OpId FunctionLowering::compareExchange(OpId address, OpId expected, OpId desired, OpId &is_equal) {
  const TypeId type = f[expected].type;
  if (m.types[type].size > l.options.max_atomic_size) {
    const OpId seen = newSlot(type, 16), p = newSlot(type, 16);
    storeValue(expected, seen, 16), storeValue(desired, p, 16);
    const OpId order = integer(l.i32, 5);
    is_equal = wideAtomicFunction(Builtin::__atomic_compare_exchange, address, {seen, p, order, order});
    return loadValue(type, seen, 16);
  }
  if (type == l.i128) {
    using Operand = InlineAsm::Operand;
    auto low = [&](OpId v) { return append(Opcode::Trunc, l.i64, 0, {v}); };
    auto high = [&](OpId v) { return low(arithmetic(Opcode::LShr, v, integer(type, 64))); };
    auto fixed = [](const char *name, bool is_written) {
      return Operand{.kind = Operand::Fixed, .is_read = true, .is_written = is_written, .size = 8, .name = name};
    };
    const OpId inputs[] = {low(expected), high(expected), low(desired), high(desired), address};
    const TypeId outputs[] = {l.i8, l.i64, l.i64};
    const SmallVector<OpId> v = assembly("lock; cmpxchg16b %5",
                                         {{.kind = Operand::Flag, .is_written = true, .size = 1, .name = "e"},
                                          fixed("rax", true),
                                          fixed("rdx", true),
                                          fixed("rbx", false),
                                          fixed("rcx", false),
                                          {.kind = Operand::Memory, .is_read = true, .size = 16}},
                                         inputs, outputs);
    is_equal = append(Opcode::Trunc, l.i1, 0, {v[0]});
    return arithmetic(Opcode::Or, append(Opcode::ZExt, type, 0, {v[1]}),
                      arithmetic(Opcode::Shl, append(Opcode::ZExt, type, 0, {v[2]}), integer(type, 64)));
  }
  OpId v = intrinsic(Intrinsic::CmpXchg, l.pairType(type, l.i1), {address, expected, desired}, true, orderOf(5));
  is_equal = extract(v, 1, l.i1);
  return extract(v, 0, type);
}

// A function of libatomic.
OpId FunctionLowering::atomicFunction(Builtin function, std::span<const OpId> args) {
  const bool has_result = function == Builtin::__atomic_compare_exchange;
  OpId v = libraryCall(builtinInfo(uint16_t(function)).name, has_result ? l.i8 : l.void_type, args, /*is_pure=*/false);
  return has_result ? append(Opcode::Trunc, l.i1, 0, {v}) : v;
}

// For an object of 16 bytes.
OpId FunctionLowering::wideAtomicFunction(Builtin function, OpId address, std::initializer_list<OpId> rest) {
  std::vector<OpId> operands{longInteger(16), address};
  operands.insert(operands.end(), rest);
  return atomicFunction(function, operands);
}

// An operation on an object whose value is not in one register, by copies that have the size of the object. A class or
// a complex number as the result is given by its address.
OpId FunctionLowering::atomicInMemory(const Node &n, std::span<const NodeId> args) {
  const QualType object = body[args[0]].type.element();
  const QualType type = (object->kind == HK::Atomic ? object.element() : object).unqualified();
  const uint64_t size = sizeOf(object);
  const bool has_instruction =
      size <= l.options.max_atomic_size && std::has_single_bit(size) && alignOf(object) >= size;
  const TypeId bits = has_instruction ? l.integerType(8 * size) : l.void_type;
  const uint32_t order = uint32_t(body[args[1]].int_value);
  const OpId address = scalar(args[0]), order_operand = scalar(args[1]);
  // The padding is compared, too.
  auto zeroes = [&] {
    const Place p = temporary(object);
    setMemory(p.address.base, integer(l.i8, 0), longInteger(size), p.align);
    return Place{p.address, type, p.align};
  };
  auto copy = [&](NodeId value) {
    const Place p = zeroes();
    initialize(p, value);
    return p.address.base;
  };
  auto copy_value = [&](const Place &to, const Place &from) {
    if (type->isComplex())
      storeComplex(to, loadComplex(from));
    else
      isInMemory(type) ? copyObject(to, from) : store(to, load(from));
  };
  auto load_bits = [&](OpId p) { return loadValue(bits, p, uint32_t(size)); };
  auto call = [&](Builtin function, std::initializer_list<OpId> rest) {
    std::vector<OpId> operands{longInteger(size), address};
    operands.insert(operands.end(), rest);
    return atomicFunction(function, operands);
  };
  auto result = [&](const Place &old) {
    return isInMemory(type) || type->isComplex() ? old.address.base : load({old.address, type, old.align});
  };
  switch (Builtin(n.extra)) {
  case Builtin::AtomicLoad: {
    const Place old = temporary(object);
    if (has_instruction)
      storeValue(atomicLoad(bits, address, order), old.address.base, old.align);
    else
      call(Builtin::__atomic_load, {old.address.base, order_operand});
    return result(old);
  }
  case Builtin::AtomicStore: {
    const OpId v = copy(args[2]);
    if (has_instruction)
      atomicStore(load_bits(v), address, order_operand);
    else
      call(Builtin::__atomic_store, {v, order_operand});
    return OpId::None;
  }
  case Builtin::AtomicRMW: {
    if (AtomicOperation(uint32_t(body[args[2]].int_value)) != AtomicOperation::Exchange)
      break;
    const OpId v = copy(args[4]);
    const Place old = temporary(object);
    if (has_instruction)
      storeValue(atomicExchange(address, load_bits(v)), old.address.base, old.align);
    else
      call(Builtin::__atomic_exchange, {v, old.address.base, order_operand});
    return result(old);
  }
  case Builtin::AtomicCompareExchange: {
    const Place expected{{scalar(args[2]), 0}, type, alignOf(type)};
    const OpId v = copy(args[3]);
    const Place old = zeroes();
    const OpId seen = old.address.base;
    copy_value(old, expected);
    OpId is_equal;
    if (has_instruction)
      storeValue(compareExchange(address, load_bits(seen), load_bits(v), is_equal), seen, uint32_t(size));
    else
      is_equal = call(Builtin::__atomic_compare_exchange, {seen, v, order_operand, integer(l.i32, 5)});
    const LabelId differs = newLabel(), end = newLabel();
    branch(is_equal, end, differs);
    place(differs);
    copy_value(expected, old);
    place(end);
    return is_equal;
  }
  default:
    break;
  }
  return fail("atomic object that is not aligned", l.valueType(n.type));
}

OpId FunctionLowering::atomicBuiltin(const Node &n, std::span<const NodeId> args) {
  if (Builtin(n.extra) == Builtin::AtomicLibraryCall) {
    std::vector<OpId> operands;
    for (NodeId a : args.subspan(1))
      operands.push_back(scalar(a));
    return atomicFunction(Builtin(body[args[0]].int_value), operands);
  }
  QualType type = body[args[0]].type.element();
  const uint64_t size = sizeOf(type);
  const bool is_aligned = alignOf(type) >= size;
  if (type->kind == HK::Atomic)
    type = type.element();
  type = type.unqualified();
  if (type->isBitInt())
    return fail("atomic operation of a _BitInt", l.valueType(type));
  if (size > (type->isInteger() ? 16 : 8) || !is_aligned || isInMemory(type) || type->isComplex() || type->isVector())
    return atomicInMemory(n, args);
  const uint32_t order = uint32_t(body[args[1]].int_value);
  const OpId address = scalar(args[0]);
  const TypeId memory_type = l.memoryType(type), bits = l.integerType(8 * sizeOf(type));
  auto to_bits = [&](OpId v) { return bitCast(toMemoryType(v, type), bits); };
  auto from_bits = [&](OpId v) { return fromMemoryType(bitCast(v, memory_type), type); };
  switch (Builtin(n.extra)) {
  case Builtin::AtomicLoad:
    return fromMemoryType(atomicLoad(memory_type, address, order), type);
  case Builtin::AtomicStore:
    atomicStore(toMemoryType(scalar(args[2]), type), address, scalar(args[1]));
    return OpId::None;
  case Builtin::AtomicRMW: {
    static constexpr AtomicOp operations[] = {AtomicOp::Xchg, AtomicOp::Add, AtomicOp::Sub, AtomicOp::And,
                                              AtomicOp::Nand, AtomicOp::Or,  AtomicOp::Xor};
    const AtomicOp op = operations[uint32_t(body[args[2]].int_value)];
    OpId operand = scalar(args[4]);
    if (type->isFloat() && op != AtomicOp::Xchg) {
      auto update = [&](OpId old) {
        return append(op == AtomicOp::Add ? Opcode::FAdd : Opcode::FSub, f[operand].type, 0, {old, operand});
      };
      const auto [old, now] = atomicLoop(type, address, update);
      return body[args[3]].int_value ? now : old;
    }
    // The operand of an addition to a pointer is an integer.
    operand = f[operand].type == bits ? operand : to_bits(operand);
    auto update = [&](OpId old) {
      switch (op) {
      case AtomicOp::Xchg:
        return operand;
      case AtomicOp::Add:
        return append(Opcode::Add, bits, 0, {old, operand});
      case AtomicOp::Sub:
        return append(Opcode::Sub, bits, 0, {old, operand});
      case AtomicOp::Or:
        return append(Opcode::Or, bits, 0, {old, operand});
      case AtomicOp::Xor:
        return append(Opcode::Xor, bits, 0, {old, operand});
      default: {
        OpId v = append(Opcode::And, bits, 0, {old, operand});
        return op == AtomicOp::Nand ? append(Opcode::Xor, bits, 0, {v, integer(bits, ~0ull)}) : v;
      }
      }
    };
    const OpId old = bits == l.i128 ? atomicLoop(bits, address, update)
                                    : intrinsic(Intrinsic::AtomicRMW, bits, {address, operand}, true, {op, true});
    return from_bits(body[args[3]].int_value ? update(old) : old);
  }
  case Builtin::AtomicCompareExchange: {
    OpId expected = scalar(args[2]), desired = to_bits(scalar(args[3])), is_equal;
    const uint32_t align = alignOf(body[args[2]].type.element());
    OpId old = compareExchange(address, loadValue(bits, expected, align), desired, is_equal);
    const LabelId differs = newLabel(), end = newLabel();
    branch(is_equal, end, differs);
    place(differs);
    storeValue(old, expected, align);
    place(end);
    return is_equal;
  }
  default: {
    OpId expected = to_bits(scalar(args[2])), desired = to_bits(scalar(args[3])), is_equal;
    OpId old = compareExchange(address, expected, desired, is_equal);
    return Builtin(n.extra) == Builtin::SyncCompareAndSwap ? is_equal : from_bits(old);
  }
  }
}

//===----------------------------------------------------------------------===//
// The others
//===----------------------------------------------------------------------===//

// The extensions of x86-64 that the instruction of the builtin `id` is from.
static uint32_t requiredFeatures(Builtin id) {
  switch (id) {
  case Builtin::__builtin_ia32_addsubpd:
  case Builtin::__builtin_ia32_addsubps:
  case Builtin::__builtin_ia32_haddpd:
  case Builtin::__builtin_ia32_haddps:
  case Builtin::__builtin_ia32_hsubpd:
  case Builtin::__builtin_ia32_hsubps:
  case Builtin::__builtin_ia32_lddqu:
    return x86_sse3;
  case Builtin::__builtin_ia32_palignr128:
  case Builtin::__builtin_ia32_phaddd128:
  case Builtin::__builtin_ia32_phaddsw128:
  case Builtin::__builtin_ia32_phaddw128:
  case Builtin::__builtin_ia32_phsubd128:
  case Builtin::__builtin_ia32_phsubsw128:
  case Builtin::__builtin_ia32_phsubw128:
  case Builtin::__builtin_ia32_pmaddubsw128:
  case Builtin::__builtin_ia32_pmulhrsw128:
  case Builtin::__builtin_ia32_pshufb128:
  case Builtin::__builtin_ia32_psignb128:
  case Builtin::__builtin_ia32_psignd128:
  case Builtin::__builtin_ia32_psignw128:
    return x86_ssse3;
  case Builtin::__builtin_ia32_crc32qi:
  case Builtin::__builtin_ia32_crc32hi:
  case Builtin::__builtin_ia32_crc32si:
  case Builtin::__builtin_ia32_crc32di:
    return x86_crc32;
  case Builtin::__builtin_ia32_pclmulqdq128:
    return x86_pclmul;
  case Builtin::__builtin_ia32_aesdec128:
  case Builtin::__builtin_ia32_aesdeclast128:
  case Builtin::__builtin_ia32_aesenc128:
  case Builtin::__builtin_ia32_aesenclast128:
  case Builtin::__builtin_ia32_aesimc128:
  case Builtin::__builtin_ia32_aeskeygenassist128:
    return x86_aes;
  case Builtin::__builtin_ia32_sha1msg1:
  case Builtin::__builtin_ia32_sha1msg2:
  case Builtin::__builtin_ia32_sha1nexte:
  case Builtin::__builtin_ia32_sha1rnds4:
  case Builtin::__builtin_ia32_sha256msg1:
  case Builtin::__builtin_ia32_sha256msg2:
  case Builtin::__builtin_ia32_sha256rnds2:
    return x86_sha;
  case Builtin::__builtin_ia32_blendpd:
  case Builtin::__builtin_ia32_blendps:
  case Builtin::__builtin_ia32_blendvpd:
  case Builtin::__builtin_ia32_blendvps:
  case Builtin::__builtin_ia32_dppd:
  case Builtin::__builtin_ia32_dpps:
  case Builtin::__builtin_ia32_insertps128:
  case Builtin::__builtin_ia32_mpsadbw128:
  case Builtin::__builtin_ia32_packusdw128:
  case Builtin::__builtin_ia32_pblendvb128:
  case Builtin::__builtin_ia32_pblendw128:
  case Builtin::__builtin_ia32_phminposuw128:
  case Builtin::__builtin_ia32_pmuldq128:
  case Builtin::__builtin_ia32_ptestc128:
  case Builtin::__builtin_ia32_ptestnzc128:
  case Builtin::__builtin_ia32_ptestz128:
  case Builtin::__builtin_ia32_roundpd:
  case Builtin::__builtin_ia32_roundps:
  case Builtin::__builtin_ia32_roundsd:
  case Builtin::__builtin_ia32_roundss:
    return x86_sse41;
  default:
    return 0;
  }
}

OpId FunctionLowering::builtin(const Node &n) {
  const std::span<const NodeId> args = body.list(n);
  const Builtin id = Builtin(n.extra);
  if (id >= Builtin::AtomicLoad)
    return atomicBuiltin(n, args);
  auto arg = [&](unsigned i) { return scalar(args[i]); };
  auto lowest_byte = [&](OpId v) {
    return f[v].opc == Opcode::ConstInt ? integer(l.i8, f.constBits(v)) : append(Opcode::Trunc, l.i8, 0, {v});
  };
  auto type_of = [&](unsigned i) { return body[args[i]].type; };
  auto to_int = [&](OpId v) {
    const uint32_t bits = m.types[f[v].type].bits;
    return bits == 32 ? v : append(bits > 32 ? Opcode::Trunc : Opcode::ZExt, l.i32, 0, {v});
  };
  // An __int128 is counted in two parts.
  auto halves = [&](OpId v) {
    return std::pair{append(Opcode::Trunc, l.i64, 0, {v}),
                     append(Opcode::Trunc, l.i64, 0, {arithmetic(Opcode::LShr, v, integer(l.i128, 64))})};
  };
  auto count_zeros = [&](Intrinsic kind, OpId v, bool is_zero_undefined) {
    if (f[v].type != l.i128)
      return intrinsic(kind, f[v].type, {v, integer(l.i1, is_zero_undefined)});
    auto [first, second] = halves(v);
    if (kind == Intrinsic::Ctlz)
      std::swap(first, second);
    first = intrinsic(kind, l.i64, {first, integer(l.i1, 0)}),
    second = intrinsic(kind, l.i64, {second, integer(l.i1, 0)});
    second = arithmetic(Opcode::Add, second, longInteger(64));
    return select(compare(0, first, longInteger(64)), second, first);
  };
  // Those of an unsigned _BitInt are fewer than those of its register.
  auto leading_zeros = [&](OpId v, bool is_zero_undefined) {
    const unsigned unused = registerWidthOf(type_of(0)) - widthOf(type_of(0));
    const OpId zeros = to_int(count_zeros(Intrinsic::Ctlz, v, is_zero_undefined));
    return unused ? arithmetic(Opcode::Sub, zeros, integer(l.i32, unused)) : zeros;
  };
  // The vector `v` of type n.type with `first` as its first element.
  auto replace_first = [&](OpId v, OpId first) {
    if (const auto part = vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        return append(Opcode::InsertElement, *part, 0, {vectorPart(v, n.type, 0), first, longInteger(0)});
      });
    return makeVector(n.type, [&](uint64_t i) { return i ? vectorElement(v, n.type, i) : first; });
  };
  // The 16 bytes of a vector operand as one value, also where vectors are not kept whole.
  auto wholeVector = [&](uint32_t i) {
    const QualType type = type_of(i);
    const OpId v = arg(i);
    return vectorPartType(type) ? vectorPart(v, type, 0)
                                : loadValue(l.vectorType(l.valueType(type.element()), type->count), v,
                                            std::min(alignOf(type), 16u));
  };
  // The last argument, as the immediate of an instruction.
  auto immediate = [&](TypeId type) { return integer(type, body[args.back()].int_value & 0xff); };
  // The instruction of x86-64 that the builtin stands for.
  auto x86Instruction = [&](Intrinsic kind, TypeId type, std::vector<OpId> operands) {
    const OpId r = intrinsic(kind, type, std::move(operands));
    // No pass may move an instruction of an extension out of the code that runs if the processor has it.
    if (requiredFeatures(id)) {
      CallInfo call = m.calls[f[r].extra];
      call.speculatable = false;
      f[r].extra = l.callId(call);
    }
    return r;
  };
  // An instruction whose result is a whole vector, as that of the builtin.
  auto vectorInstruction = [&](Intrinsic kind, std::vector<OpId> operands) {
    const OpId r =
        x86Instruction(kind, l.vectorType(l.valueType(n.type.element()), n.type->count), std::move(operands));
    return makeVectorOfParts(n.type, [&](uint64_t) { return r; });
  };
  // An instruction of x86-64 with the vector `v` as its operand. No other operations give its result for each operand.
  auto instruction = [&](Intrinsic kind, std::string name, OpId v) {
    const QualType from = type_of(0);
    const TypeId type = l.valueType(n.type->isVector() ? n.type.element() : n.type);
    if (vectorPartType(from) && !body.is_strict_fp) {
      if (!n.type->isVector())
        return intrinsic(kind, type, {vectorPart(v, from, 0)});
      return makeVectorOfParts(
          n.type, [&](uint64_t) { return intrinsic(kind, *vectorPartType(n.type), {vectorPart(v, from, 0)}); });
    }
    const OpId slot = newSlot(from);
    const uint64_t size = sizeOf(from.element());
    for (uint64_t i = 0; i != from->count; ++i)
      storeValue(vectorElement(v, from, i), pointerOffset(slot, size * i), size);
    if (!n.type->isVector()) {
      const bool is64 = widthOf(n.type) == 64;
      assembly(name + (is64 ? " %0, %%rax; movq %%rax, %0" : " %0, %%eax; movl %%eax, %0"), slot, 16, {"rax"});
      return loadValue(type, slot, sizeOf(n.type));
    }
    assembly(name + " %0, %%xmm0; movups %%xmm0, %0", slot, 16, {"xmm0"});
    return makeVector(n.type, [&](uint64_t i) { return loadValue(type, pointerOffset(slot, 4 * i), 4); });
  };
  auto library_name = [&](const char *f32, const char *f64, const char *x87) {
    return n.type->kind == HK::Float ? f32 : n.type->kind == HK::LongDouble ? x87 : f64;
  };
  if (requiredFeatures(id) & ~info.x86_features)
    return fail("a builtin in a function without its target feature", l.valueType(n.type));
  switch (id) {
  case Builtin::expect:
    if (!l.options.opt_level)
      return arg(0);
    m.has_expect = true;
    return intrinsic(Intrinsic::Expect, l.valueType(n.type), {arg(0), arg(1)});
  case Builtin::expect_with_probability: {
    if (!l.options.opt_level)
      return arg(0);
    const OpId value = arg(0), probability = arg(2);
    if (f[probability].opc != Opcode::ConstFP)
      return value;
    m.has_expect = true;
    return intrinsic(Intrinsic::ExpectWithProbability, l.valueType(n.type), {value, arg(1), probability});
  }
  case Builtin::is_constant_evaluated:
    return integer(l.i1, 0);
  case Builtin::constant_p:
    if (!l.options.opt_level || !isPure(body, args[0]))
      return integer(l.i32, 0);
    return append(Opcode::ZExt, l.i32, 0, {intrinsic(Intrinsic::IsConstant, l.i1, {arg(0)})});
  case Builtin::AddWithOverflow:
  case Builtin::SubWithOverflow:
  case Builtin::MulWithOverflow:
    return overflowBuiltin(n, args);

  case Builtin::object_size:
  case Builtin::dynamic_object_size: {
    const bool is_least = body[args[1]].int_value & 2;
    if (!l.options.opt_level)
      return longInteger(is_least ? 0 : -1);
    m.has_object_sizes = true;
    return intrinsic(Intrinsic::ObjectSize, l.i64,
                     {arg(0), integer(l.i1, is_least), integer(l.i1, 1),
                      integer(l.i1, Builtin(n.extra) == Builtin::dynamic_object_size)});
  }
  case Builtin::__memcpy_chk:
  case Builtin::__memmove_chk:
  case Builtin::__memset_chk: {
    const OpId to = arg(0), from = arg(1), size = arg(2), limit = arg(3);
    // The function of the library does not return if the object is too small.
    const LabelId if_long = newLabel(), if_fits = newLabel();
    auto is_constant = [&](OpId v) { return f[v].opc == Opcode::ConstInt; };
    const bool fits = is_constant(limit) &&
                      (f.constBits(limit) == ~0ull || (is_constant(size) && f.constBits(size) <= f.constBits(limit)));
    if (!fits) {
      branch(compare(Pred::UGT, size, limit), if_long, if_fits);
      place(if_long);
      const OpId operands[] = {to, from, size, limit};
      libraryCall(builtinInfo(uint16_t(id)).name, l.ptr, operands, /*is_pure=*/false);
      unreachable();
      place(if_fits);
    }
    if (id == Builtin::__memset_chk)
      setMemory(to, lowest_byte(from), size, 1);
    else
      moveMemory(id == Builtin::__memmove_chk ? Intrinsic::Memmove : Intrinsic::Memcpy, to, from, size, 1, 1);
    return to;
  }
  case Builtin::memcpy:
  case Builtin::memmove:
  case Builtin::memcpy_inline: {
    OpId to = arg(0), from = arg(1);
    moveMemory(id == Builtin::memmove ? Intrinsic::Memmove : Intrinsic::Memcpy, to, from, arg(2), 1, 1);
    return to;
  }
  case Builtin::memset: {
    const OpId to = arg(0), byte = lowest_byte(arg(1));
    setMemory(to, byte, arg(2), 1);
    return to;
  }
  case Builtin::alloca:
  case Builtin::alloca_with_align: {
    if (frame)
      return fail("alloca in a coroutine", l.ptr);
    const uint32_t align = args.size() > 1 ? std::max(16u, uint32_t(body[args[1]].int_value / 8)) : 16;
    const OpId size = arg(0);
    const OpId memory = append(Opcode::Alloca, l.ptr, std::countr_zero(align), {size}, uint32_t(l.i8));
    if (l.options.initial_byte)
      setMemory(memory, integer(l.i8, *l.options.initial_byte), size, align);
    return memory;
  }

  case Builtin::abs:
  case Builtin::labs:
  case Builtin::llabs: {
    OpId v = arg(0), negative = negate(v, n.type);
    return select(compare(8, v, integer(f[v].type, 0)), negative, v);
  }
  case Builtin::isdigit:
    // The Linux kernel has no function for __builtin_isdigit().
    return append(Opcode::ZExt, l.i32, 0,
                  {compare(4, arithmetic(Opcode::Sub, arg(0), integer(l.i32, '0')), integer(l.i32, 10))});
  case Builtin::ffs:
  case Builtin::ffsl:
  case Builtin::ffsll: {
    OpId v = arg(0);
    OpId place_of_one = arithmetic(Opcode::Add, to_int(count_zeros(Intrinsic::Cttz, v, false)), integer(l.i32, 1));
    return select(compare(0, v, integer(f[v].type, 0)), integer(l.i32, 0), place_of_one);
  }
  case Builtin::clz:
  case Builtin::clzl:
  case Builtin::clzll:
  case Builtin::clzs:
    return leading_zeros(arg(0), true);
  case Builtin::ctz:
  case Builtin::ctzl:
  case Builtin::ctzll:
  case Builtin::ctzs:
    return to_int(count_zeros(Intrinsic::Cttz, arg(0), true));
  case Builtin::clzg:
  case Builtin::ctzg: {
    // The second argument is the result for 0.
    OpId v = arg(0), other = arg(1);
    OpId zeros = id == Builtin::clzg ? leading_zeros(v, false) : to_int(count_zeros(Intrinsic::Cttz, v, false));
    return select(compare(0, v, integer(f[v].type, 0)), other, zeros);
  }
  case Builtin::clrsb:
  case Builtin::clrsbl:
  case Builtin::clrsbll: {
    OpId v = arg(0), sign = arithmetic(Opcode::AShr, v, integer(f[v].type, widthOf(type_of(0)) - 1));
    OpId zeros = to_int(count_zeros(Intrinsic::Ctlz, append(Opcode::Xor, f[v].type, 0, {v, sign}), false));
    return arithmetic(Opcode::Sub, zeros, integer(l.i32, 1));
  }
  case Builtin::popcount:
  case Builtin::popcountl:
  case Builtin::popcountll:
  case Builtin::parity:
  case Builtin::parityl:
  case Builtin::parityll: {
    OpId v = arg(0);
    if (f[v].type == l.i128) {
      auto [low, high] = halves(v);
      v = arithmetic(Opcode::Add, intrinsic(Intrinsic::Ctpop, l.i64, {low}),
                     intrinsic(Intrinsic::Ctpop, l.i64, {high}));
    } else {
      v = intrinsic(Intrinsic::Ctpop, f[v].type, {v});
    }
    v = to_int(v);
    return id >= Builtin::parity ? arithmetic(Opcode::And, v, integer(l.i32, 1)) : v;
  }
  case Builtin::bswap16:
  case Builtin::bswap32:
  case Builtin::bswap64:
    return intrinsic(Intrinsic::Bswap, l.valueType(n.type), {arg(0)});
  case Builtin::bitreverse8:
  case Builtin::bitreverse16:
  case Builtin::bitreverse32:
  case Builtin::bitreverse64:
    return reverseBits(arg(0));
  case Builtin::rotateleft8:
  case Builtin::rotateleft16:
  case Builtin::rotateleft32:
  case Builtin::rotateleft64:
  case Builtin::rotateright8:
  case Builtin::rotateright16:
  case Builtin::rotateright32:
  case Builtin::rotateright64: {
    OpId v = arg(0);
    return intrinsic(id >= Builtin::rotateright8 ? Intrinsic::Fshr : Intrinsic::Fshl, f[v].type, {v, v, arg(1)});
  }

  case Builtin::fabs:
  case Builtin::fabsf:
  case Builtin::fabsl:
  case Builtin::fabsf128:
    return intrinsic(Intrinsic::FAbs, l.valueType(n.type), {arg(0)});
  case Builtin::copysign:
  case Builtin::copysignf:
  case Builtin::copysignl: {
    OpId v = arg(0);
    return intrinsic(Intrinsic::CopySign, f[v].type, {v, arg(1)});
  }
  case Builtin::powi:
  case Builtin::powif:
  case Builtin::powil: {
    OpId v = arg(0);
    const OpId operands[] = {v, arg(1)};
    return libraryCall(library_name("__powisf2", "__powidf2", "__powixf2"), f[v].type, operands);
  }
  case Builtin::nan:
  case Builtin::nanf:
  case Builtin::nanl: {
    const OpId operands[] = {arg(0)};
    return libraryCall(library_name("nanf", "nan", "nanl"), l.valueType(n.type), operands);
  }
  case Builtin::available: {
    const uint32_t version = body[args[0]].int_value;
    // The first one: macOS.
    const OpId operands[] = {integer(l.i32, 1), integer(l.i32, version >> 16), integer(l.i32, version >> 8 & 255),
                             integer(l.i32, version & 255)};
    return compare(Pred::NE, libraryCall("__isPlatformVersionAtLeast", l.i32, operands), integer(l.i32, 0));
  }
  case Builtin::IsFPClass:
    return to_int(isFPClass(arg(0), type_of(0), body[args[1]].int_value));
  case Builtin::signbit:
    return to_int(signBit(arg(0), type_of(0)));
  case Builtin::isinf_sign: {
    OpId v = arg(0), sign = select(signBit(v, type_of(0)), integer(l.i32, ~0ull), integer(l.i32, 1));
    return select(isFPClass(v, type_of(0), 0x204), sign, integer(l.i32, 0));
  }
  case Builtin::fpclassify: {
    // NaN, infinite, normal, subnormal, zero.
    static constexpr unsigned classes[] = {3, 0x204, 0x108};
    OpId numbers[5];
    for (unsigned i = 0; i != 5; ++i)
      numbers[i] = arg(i);
    OpId v = arg(5), result = select(isFPClass(v, type_of(5), 0x60), numbers[4], numbers[3]);
    for (unsigned i = 0; i != 3; ++i)
      result = select(isFPClass(v, type_of(5), classes[i]), numbers[i], result);
    return result;
  }
  case Builtin::islessgreater:
  case Builtin::isunordered: {
    OpId a = arg(0);
    return to_int(compareFloat(id == Builtin::isunordered ? 8 : 6, a, arg(1)));
  }

  case Builtin::ShuffleVector: {
    OpId a = arg(0), b = arg(1);
    return shuffle(a, b, type_of(0), n.type, [&](uint64_t i) { return uint32_t(body[args[2 + i]].int_value); });
  }
  case Builtin::elementwise_abs:
  case Builtin::elementwise_fma:
  case Builtin::elementwise_max:
  case Builtin::elementwise_min:
  case Builtin::elementwise_add_sat:
  case Builtin::elementwise_sub_sat:
  case Builtin::elementwise_sqrt:
    return elementwiseBuiltin(n, args);
  case Builtin::reduce_add:
  case Builtin::reduce_mul:
  case Builtin::reduce_and:
  case Builtin::reduce_or:
  case Builtin::reduce_xor: {
    const Opcode opc = id == Builtin::reduce_add   ? Opcode::Add
                       : id == Builtin::reduce_mul ? Opcode::Mul
                       : id == Builtin::reduce_and ? Opcode::And
                       : id == Builtin::reduce_or  ? Opcode::Or
                                                   : Opcode::Xor;
    const OpId v = arg(0);
    OpId result = vectorElement(v, type_of(0), 0);
    for (uint64_t i = 1; i != type_of(0)->count; ++i)
      result = arithmetic(opc, result, vectorElement(v, type_of(0), i));
    return result;
  }
  case Builtin::ConvertVector: {
    OpId v = arg(0);
    // Integers of half the size are the even elements of the same bytes: XTN on arm64.
    const QualType from = type_of(0), element = n.type.element();
    if (from.element()->isInteger() && element->isInteger() && sizeOf(from) == 16 && sizeOf(n.type) == 8 &&
        vectorPartType(from) && vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        const TypeId part = *vectorPartType(n.type);
        const OpId x = append(Opcode::BitCast, part, 0, {vectorPart(v, from, 0)});
        std::vector<uint32_t> mask(2 * n.type->count, ~0u);
        for (uint32_t i = 0; i != n.type->count; ++i)
          mask[i] = 2 * i;
        return append(Opcode::ShuffleVector, part, mask.size(), {x, poison(part)}, f.addWords(mask));
      });
    return makeVector(n.type, [&](uint64_t i) {
      return cast(vectorElement(v, type_of(0), i), type_of(0).element(), n.type.element());
    });
  }
  case Builtin::NeonLoad:
  case Builtin::NeonStore:
    neonAccess(n, args);
    return OpId::None;
  case Builtin::NeonTable:
    return neonTable(n, args);
  case Builtin::NeonInstruction: {
    auto vector_type = [&](QualType t) { return l.vectorType(l.valueType(t.element()), t->count); };
    std::vector<OpId> operands{constant(body[args[0]].int_value, type_of(0))};
    for (size_t i = 1; i != args.size(); ++i)
      operands.push_back(loadValue(vector_type(type_of(i)), arg(i), alignOf(type_of(i))));
    m.has_vector_operators |= l.options.whole_vectors;
    const OpId r = intrinsic(Intrinsic::NeonInstruction, vector_type(n.type), operands, body.is_strict_fp);
    const Place p = temporary(n.type);
    storeValue(r, p.address.base, p.align);
    return p.address.base;
  }
  case Builtin::va_start:
    return intrinsic(Intrinsic::VaStart, l.void_type, {arg(0)}, true);
  case Builtin::va_copy: {
    OpId to = arg(0);
    return intrinsic(Intrinsic::VaCopy, l.void_type, {to, arg(1)}, true);
  }
  case Builtin::va_end:
    discard(args[0]);
    return OpId::None;

  case Builtin::prefetch: {
    OpId address = arg(0);
    return intrinsic(Intrinsic::Prefetch, l.void_type,
                     {address, args.size() > 1 ? arg(1) : integer(l.i32, 0),
                      args.size() > 2 ? arg(2) : integer(l.i32, 3), integer(l.i32, 1)},
                     true);
  }
  case Builtin::trap:
    intrinsic(Intrinsic::Trap, l.void_type, {}, true);
    [[fallthrough]];
  case Builtin::unreachable:
    unreachable();
    requireBlock();
    return OpId::None;
  case Builtin::debugtrap:
    return intrinsic(Intrinsic::DebugTrap, l.void_type, {}, true);
  case Builtin::__builtin_ia32_addcarryx_u32:
  case Builtin::__builtin_ia32_addcarryx_u64:
  case Builtin::__builtin_ia32_subborrow_u32:
  case Builtin::__builtin_ia32_subborrow_u64: {
    const bool is_sub = id == Builtin::__builtin_ia32_subborrow_u32 || id == Builtin::__builtin_ia32_subborrow_u64;
    const Opcode opc = is_sub ? Opcode::Sub : Opcode::Add;
    OpId c = arg(0), a = arg(1), b = arg(2), p = arg(3);
    const TypeId type = f[a].type;
    c = append(Opcode::ZExt, type, 0, {compare(1, c, integer(l.i8, 0))});
    OpId part = arithmetic(opc, a, b), result = arithmetic(opc, part, c);
    // 2: greater, 4: less.
    OpId first = is_sub ? compare(4, a, b) : compare(4, part, a);
    OpId second = is_sub ? compare(4, part, c) : compare(4, result, part);
    storeValue(result, p, type == l.i64 ? 8 : 4);
    return append(Opcode::ZExt, l.i8, 0, {arithmetic(Opcode::Or, first, second)});
  }
  case Builtin::__builtin_ia32_undef128:
    return makeVector(n.type, [&](uint64_t) { return constant(0, n.type.element()); });
  case Builtin::__builtin_ia32_vec_ext_v2di:
  case Builtin::__builtin_ia32_vec_ext_v4si:
  case Builtin::__builtin_ia32_vec_ext_v4sf:
  case Builtin::__builtin_ia32_vec_ext_v8hi:
  case Builtin::__builtin_ia32_vec_ext_v4hi:
  case Builtin::__builtin_ia32_vec_ext_v16qi: {
    const QualType type = type_of(0);
    return vectorElement(arg(0), type, body[args[1]].int_value & (type->count - 1));
  }
  case Builtin::__builtin_ia32_vec_set_v2di:
  case Builtin::__builtin_ia32_vec_set_v4si:
  case Builtin::__builtin_ia32_vec_set_v8hi:
  case Builtin::__builtin_ia32_vec_set_v4hi:
  case Builtin::__builtin_ia32_vec_set_v16qi: {
    const uint64_t at = body[args[2]].int_value & (n.type->count - 1);
    const OpId v = arg(0), x = arg(1);
    if (sizeOf(n.type) == 16 && vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        const OpId part = vectorPart(v, n.type, 0);
        return append(Opcode::InsertElement, f[part].type, 0, {part, x, integer(l.i64, at)});
      });
    return makeVector(n.type, [&](uint64_t i) { return i == at ? x : vectorElement(v, n.type, i); });
  }
  case Builtin::__builtin_ia32_pshufd:
  case Builtin::__builtin_ia32_pshuflw:
  case Builtin::__builtin_ia32_pshufhw: {
    const uint64_t control = body[args[1]].int_value, first = id == Builtin::__builtin_ia32_pshufhw ? 4 : 0;
    const OpId v = arg(0);
    return shuffle(v, v, n.type, n.type,
                   [&](uint64_t i) { return i - first < 4 ? first + (control >> 2 * (i - first) & 3) : i; });
  }
  case Builtin::__builtin_ia32_shufps:
  case Builtin::__builtin_ia32_shufpd: {
    const uint64_t control = body[args[2]].int_value, count = n.type->count;
    const OpId a = arg(0), b = arg(1);
    return shuffle(a, b, n.type, n.type, [&](uint64_t i) {
      return (control >> i * (count / 2) & (count - 1)) + (i < count / 2 ? 0 : count);
    });
  }
  case Builtin::__builtin_ia32_addsubpd:
    return vectorInstruction(Intrinsic::ADDSUBPD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_addsubps:
    return vectorInstruction(Intrinsic::ADDSUBPS, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_haddpd:
    return vectorInstruction(Intrinsic::HADDPD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_haddps:
    return vectorInstruction(Intrinsic::HADDPS, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_hsubpd:
    return vectorInstruction(Intrinsic::HSUBPD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_hsubps:
    return vectorInstruction(Intrinsic::HSUBPS, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phaddw128:
    return vectorInstruction(Intrinsic::PHADDW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phaddd128:
    return vectorInstruction(Intrinsic::PHADDD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phaddsw128:
    return vectorInstruction(Intrinsic::PHADDSW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phsubw128:
    return vectorInstruction(Intrinsic::PHSUBW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phsubd128:
    return vectorInstruction(Intrinsic::PHSUBD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phsubsw128:
    return vectorInstruction(Intrinsic::PHSUBSW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_pmaddubsw128:
    return vectorInstruction(Intrinsic::PMADDUBSW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_pmulhrsw128:
    return vectorInstruction(Intrinsic::PMULHRSW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_pshufb128:
    return vectorInstruction(Intrinsic::PSHUFB, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psignb128:
    return vectorInstruction(Intrinsic::PSIGNB, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psignw128:
    return vectorInstruction(Intrinsic::PSIGNW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psignd128:
    return vectorInstruction(Intrinsic::PSIGND, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_packusdw128:
    return vectorInstruction(Intrinsic::PACKUSDW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_phminposuw128:
    return vectorInstruction(Intrinsic::PHMINPOSUW, {wholeVector(0)});
  case Builtin::__builtin_ia32_pblendvb128:
    return vectorInstruction(Intrinsic::PBLENDVB, {wholeVector(0), wholeVector(1), wholeVector(2)});
  case Builtin::__builtin_ia32_blendvps:
    return vectorInstruction(Intrinsic::BLENDVPS, {wholeVector(0), wholeVector(1), wholeVector(2)});
  case Builtin::__builtin_ia32_blendvpd:
    return vectorInstruction(Intrinsic::BLENDVPD, {wholeVector(0), wholeVector(1), wholeVector(2)});
  case Builtin::__builtin_ia32_aesenc128:
    return vectorInstruction(Intrinsic::AESENC, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_aesenclast128:
    return vectorInstruction(Intrinsic::AESENCLAST, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_aesdec128:
    return vectorInstruction(Intrinsic::AESDEC, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_aesdeclast128:
    return vectorInstruction(Intrinsic::AESDECLAST, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_sha1nexte:
    return vectorInstruction(Intrinsic::SHA1NEXTE, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_sha1msg1:
    return vectorInstruction(Intrinsic::SHA1MSG1, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_sha1msg2:
    return vectorInstruction(Intrinsic::SHA1MSG2, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_sha256msg1:
    return vectorInstruction(Intrinsic::SHA256MSG1, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_sha256msg2:
    return vectorInstruction(Intrinsic::SHA256MSG2, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_sha1rnds4:
    return vectorInstruction(Intrinsic::SHA1RNDS4, {wholeVector(0), wholeVector(1), immediate(l.i8)});
  case Builtin::__builtin_ia32_sha256rnds2:
    return vectorInstruction(Intrinsic::SHA256RNDS2, {wholeVector(0), wholeVector(1), wholeVector(2)});
  case Builtin::__builtin_ia32_aesimc128:
    return vectorInstruction(Intrinsic::AESIMC, {wholeVector(0)});
  case Builtin::__builtin_ia32_aeskeygenassist128:
    return vectorInstruction(Intrinsic::AESKEYGENASSIST, {wholeVector(0), immediate(l.i8)});
  case Builtin::__builtin_ia32_pclmulqdq128:
    return vectorInstruction(Intrinsic::PCLMULQDQ, {wholeVector(0), wholeVector(1), immediate(l.i8)});
  case Builtin::__builtin_ia32_dpps:
    return vectorInstruction(Intrinsic::DPPS, {wholeVector(0), wholeVector(1), immediate(l.i8)});
  case Builtin::__builtin_ia32_dppd:
    return vectorInstruction(Intrinsic::DPPD, {wholeVector(0), wholeVector(1), immediate(l.i8)});
  case Builtin::__builtin_ia32_mpsadbw128:
    return vectorInstruction(Intrinsic::MPSADBW, {wholeVector(0), wholeVector(1), immediate(l.i8)});
  case Builtin::__builtin_ia32_insertps128:
    return vectorInstruction(Intrinsic::INSERTPS, {wholeVector(0), wholeVector(1), immediate(l.i8)});
  case Builtin::__builtin_ia32_roundss:
    return vectorInstruction(Intrinsic::ROUNDSS, {wholeVector(0), wholeVector(1), immediate(l.i32)});
  case Builtin::__builtin_ia32_roundsd:
    return vectorInstruction(Intrinsic::ROUNDSD, {wholeVector(0), wholeVector(1), immediate(l.i32)});
  case Builtin::__builtin_ia32_roundps:
    return vectorInstruction(Intrinsic::ROUNDPS, {wholeVector(0), immediate(l.i32)});
  case Builtin::__builtin_ia32_roundpd:
    return vectorInstruction(Intrinsic::ROUNDPD, {wholeVector(0), immediate(l.i32)});
  case Builtin::__builtin_ia32_blendpd:
  case Builtin::__builtin_ia32_blendps:
  case Builtin::__builtin_ia32_pblendw128: {
    // Element i is that of `b` if bit i of the immediate is set.
    const uint64_t which = body[args[2]].int_value, count = n.type->count;
    const OpId a = arg(0), b = arg(1);
    return shuffle(a, b, n.type, n.type, [&](uint64_t i) { return i + (which >> i & 1) * count; });
  }
  case Builtin::__builtin_ia32_ptestz128:
    return x86Instruction(Intrinsic::PTESTZ, l.i32, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_ptestc128:
    return x86Instruction(Intrinsic::PTESTC, l.i32, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_ptestnzc128:
    return x86Instruction(Intrinsic::PTESTNZC, l.i32, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_crc32qi:
    return x86Instruction(Intrinsic::CRC32B, l.i32, {arg(0), arg(1)});
  case Builtin::__builtin_ia32_crc32hi:
    return x86Instruction(Intrinsic::CRC32W, l.i32, {arg(0), arg(1)});
  case Builtin::__builtin_ia32_crc32si:
    return x86Instruction(Intrinsic::CRC32L, l.i32, {arg(0), arg(1)});
  case Builtin::__builtin_ia32_crc32di:
    return x86Instruction(Intrinsic::CRC32Q, l.i64, {arg(0), arg(1)});
  case Builtin::__builtin_ia32_lddqu: {
    const TypeId type = l.vectorType(l.valueType(n.type.element()), n.type->count);
    const OpId r = loadValue(type, arg(0), 1);
    return makeVectorOfParts(n.type, [&](uint64_t) { return r; });
  }
  case Builtin::__builtin_ia32_palignr128: {
    // The 16 bytes of `b`, then `a`, from byte `by` on, and zeros after them.
    const uint64_t by = body[args[2]].int_value;
    const OpId a = arg(0), b = arg(1);
    const OpId zero = makeVector(n.type, [&](uint64_t) { return constant(0, n.type.element()); });
    if (by >= 32)
      return zero;
    if (by > 16)
      return shuffle(a, zero, n.type, n.type, [&](uint64_t i) { return by - 16 + i; });
    return shuffle(b, a, n.type, n.type, [&](uint64_t i) { return by + i; });
  }
  case Builtin::__builtin_ia32_pslldqi128_byteshift:
  case Builtin::__builtin_ia32_psrldqi128_byteshift: {
    const uint64_t by = std::min<uint64_t>(body[args[1]].int_value & 0xff, 16);
    const OpId v = arg(0), zero = makeVector(n.type, [&](uint64_t) { return constant(0, n.type.element()); });
    if (id == Builtin::__builtin_ia32_pslldqi128_byteshift)
      return shuffle(zero, v, n.type, n.type, [&](uint64_t i) { return 16 - by + i; });
    return shuffle(v, zero, n.type, n.type, [&](uint64_t i) { return by + i; });
  }
  case Builtin::__builtin_ia32_psllwi128:
  case Builtin::__builtin_ia32_pslldi128:
  case Builtin::__builtin_ia32_psllqi128:
  case Builtin::__builtin_ia32_psrlwi128:
  case Builtin::__builtin_ia32_psrldi128:
  case Builtin::__builtin_ia32_psrlqi128:
  case Builtin::__builtin_ia32_psrawi128:
  case Builtin::__builtin_ia32_psradi128: {
    const std::string_view name = builtinInfo(n.extra).name;
    const OpId v = arg(0);
    return shiftElements(name.find("psll") != name.npos   ? Opcode::Shl
                         : name.find("psrl") != name.npos ? Opcode::LShr
                                                          : Opcode::AShr,
                         v, n.type, arg(1));
  }
  case Builtin::__builtin_ia32_cmpeqps:
  case Builtin::__builtin_ia32_cmpeqpd:
  case Builtin::__builtin_ia32_cmpltps:
  case Builtin::__builtin_ia32_cmpltpd:
  case Builtin::__builtin_ia32_cmpleps:
  case Builtin::__builtin_ia32_cmplepd:
  case Builtin::__builtin_ia32_cmpunordps:
  case Builtin::__builtin_ia32_cmpunordpd:
  case Builtin::__builtin_ia32_cmpneqps:
  case Builtin::__builtin_ia32_cmpneqpd:
  case Builtin::__builtin_ia32_cmpnltps:
  case Builtin::__builtin_ia32_cmpnltpd:
  case Builtin::__builtin_ia32_cmpnleps:
  case Builtin::__builtin_ia32_cmpnlepd:
  case Builtin::__builtin_ia32_cmpordps:
  case Builtin::__builtin_ia32_cmpordpd:
    return compareFloatVectors(floatPredicateOf(id), arg(0), arg(1), type_of(0));
  case Builtin::__builtin_ia32_cmpeqss:
  case Builtin::__builtin_ia32_cmpeqsd:
  case Builtin::__builtin_ia32_cmpltss:
  case Builtin::__builtin_ia32_cmpltsd:
  case Builtin::__builtin_ia32_cmpless:
  case Builtin::__builtin_ia32_cmplesd:
  case Builtin::__builtin_ia32_cmpunordss:
  case Builtin::__builtin_ia32_cmpunordsd:
  case Builtin::__builtin_ia32_cmpneqss:
  case Builtin::__builtin_ia32_cmpneqsd:
  case Builtin::__builtin_ia32_cmpnltss:
  case Builtin::__builtin_ia32_cmpnltsd:
  case Builtin::__builtin_ia32_cmpnless:
  case Builtin::__builtin_ia32_cmpnlesd:
  case Builtin::__builtin_ia32_cmpordss:
  case Builtin::__builtin_ia32_cmpordsd: {
    // CMPSS and CMPSD take the predicate as an immediate.
    static constexpr std::pair<unsigned, uint8_t> predicates[] = {{OEQ, 0}, {OLT, 1}, {OLE, 2}, {UNO, 3},
                                                                 {UNE, 4}, {UGE, 5}, {UGT, 6}, {ORD, 7}};
    const unsigned predicate = floatPredicateOf(id);
    const uint8_t code = std::ranges::find(predicates, predicate, &std::pair<unsigned, uint8_t>::first)->second;
    return vectorInstruction(n.type.element()->kind == HK::Float ? Intrinsic::CmpSS : Intrinsic::CmpSD,
                             {wholeVector(0), wholeVector(1), integer(l.i8, code)});
  }
  case Builtin::__builtin_ia32_comieq:
  case Builtin::__builtin_ia32_comilt:
  case Builtin::__builtin_ia32_comile:
  case Builtin::__builtin_ia32_comigt:
  case Builtin::__builtin_ia32_comige:
  case Builtin::__builtin_ia32_comineq:
  case Builtin::__builtin_ia32_comisdeq:
  case Builtin::__builtin_ia32_comisdlt:
  case Builtin::__builtin_ia32_comisdle:
  case Builtin::__builtin_ia32_comisdgt:
  case Builtin::__builtin_ia32_comisdge:
  case Builtin::__builtin_ia32_comisdneq:
  case Builtin::__builtin_ia32_ucomieq:
  case Builtin::__builtin_ia32_ucomilt:
  case Builtin::__builtin_ia32_ucomile:
  case Builtin::__builtin_ia32_ucomigt:
  case Builtin::__builtin_ia32_ucomige:
  case Builtin::__builtin_ia32_ucomineq:
  case Builtin::__builtin_ia32_ucomisdeq:
  case Builtin::__builtin_ia32_ucomisdlt:
  case Builtin::__builtin_ia32_ucomisdle:
  case Builtin::__builtin_ia32_ucomisdgt:
  case Builtin::__builtin_ia32_ucomisdge:
  case Builtin::__builtin_ia32_ucomisdneq: {
    const QualType type = type_of(0);
    // COMISS signals for a quiet NaN, UCOMISS does not.
    const bool is_signaling = !std::string_view(builtinInfo(n.extra).name).starts_with("__builtin_ia32_u");
    const OpId holds = compareFloat(floatPredicateOf(id), vectorElement(arg(0), type, 0),
                                    vectorElement(arg(1), type, 0), is_signaling);
    return append(Opcode::ZExt, l.i32, 0, {holds});
  }
  case Builtin::__builtin_ia32_pavgb128:
    return vectorInstruction(Intrinsic::PAVGB, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_pavgw128:
    return vectorInstruction(Intrinsic::PAVGW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psllw128:
    return vectorInstruction(Intrinsic::PSLLW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_pslld128:
    return vectorInstruction(Intrinsic::PSLLD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psllq128:
    return vectorInstruction(Intrinsic::PSLLQ, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psrlw128:
    return vectorInstruction(Intrinsic::PSRLW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psrld128:
    return vectorInstruction(Intrinsic::PSRLD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psrlq128:
    return vectorInstruction(Intrinsic::PSRLQ, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psraw128:
    return vectorInstruction(Intrinsic::PSRAW, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_psrad128:
    return vectorInstruction(Intrinsic::PSRAD, {wholeVector(0), wholeVector(1)});
  case Builtin::__builtin_ia32_maskmovdqu: {
    // Stores the bytes whose byte of the mask is negative, and does not touch the others.
    const QualType type = type_of(0);
    const OpId bytes = arg(0), mask = arg(1), to = arg(2);
    for (uint64_t i = 0; i != type->count; ++i) {
      const LabelId stores = newLabel(), next = newLabel();
      branch(compare(Pred::SLT, vectorElement(mask, type, i), integer(l.i8, 0)), stores, next);
      place(stores);
      storeValue(vectorElement(bytes, type, i), pointerOffset(to, i), 1);
      branch(next);
      place(next);
    }
    return OpId::None;
  }
  case Builtin::__builtin_ia32_minps:
  case Builtin::__builtin_ia32_minpd:
  case Builtin::__builtin_ia32_maxps:
  case Builtin::__builtin_ia32_maxpd: {
    const bool is_min = id == Builtin::__builtin_ia32_minps || id == Builtin::__builtin_ia32_minpd;
    const OpId a = arg(0), b = arg(1);
    if (vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        const OpId x = vectorPart(a, n.type, 0), y = vectorPart(b, n.type, 0);
        const OpId c = append(Opcode::FCmp, l.maskType(n.type->count), (is_min ? OLT : OGT) << PredShift, {x, y});
        return select(c, x, y);
      });
    return makeVector(n.type, [&](uint64_t i) {
      return lesserOrGreater(is_min, vectorElement(a, n.type, i), vectorElement(b, n.type, i));
    });
  }
  case Builtin::__builtin_ia32_minss:
  case Builtin::__builtin_ia32_minsd:
  case Builtin::__builtin_ia32_maxss:
  case Builtin::__builtin_ia32_maxsd: {
    const bool is_min = id == Builtin::__builtin_ia32_minss || id == Builtin::__builtin_ia32_minsd;
    const OpId a = arg(0), b = arg(1);
    const OpId first = lesserOrGreater(is_min, vectorElement(a, n.type, 0), vectorElement(b, n.type, 0));
    return replace_first(a, first);
  }
  case Builtin::__builtin_ia32_pmuldq128:
  case Builtin::__builtin_ia32_pmuludq128: {
    // The low halves of the elements of 64 bits, zero or sign extended, multiplied.
    const bool is_signed = id == Builtin::__builtin_ia32_pmuldq128;
    const OpId a = arg(0), b = arg(1);
    auto product = [&](OpId x, OpId y, const std::function<OpId(uint64_t)> &element) {
      auto low_half = [&](OpId v) {
        v = arithmetic(Opcode::And, v, element(0xffffffff));
        if (!is_signed)
          return v;
        return arithmetic(Opcode::Sub, arithmetic(Opcode::Xor, v, element(0x80000000)), element(0x80000000));
      };
      return arithmetic(Opcode::Mul, low_half(x), low_half(y));
    };
    if (const auto part = vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        return product(vectorPart(a, n.type, 0), vectorPart(b, n.type, 0),
                       [&](uint64_t c) { return splat(longInteger(c), *part); });
      });
    return makeVector(n.type, [&](uint64_t i) {
      return product(vectorElement(a, n.type, i), vectorElement(b, n.type, i),
                     [&](uint64_t c) { return longInteger(c); });
    });
  }
  case Builtin::__builtin_ia32_pmulhw128:
  case Builtin::__builtin_ia32_pmulhuw128: {
    const bool is_signed = id == Builtin::__builtin_ia32_pmulhw128;
    const OpId a = arg(0), b = arg(1);
    if (const auto part = vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        return intrinsic(is_signed ? Intrinsic::SMulH : Intrinsic::UMulH, *part,
                         {vectorPart(a, n.type, 0), vectorPart(b, n.type, 0)});
      });
    return makeVector(n.type, [&](uint64_t i) {
      auto extended = [&](OpId v) {
        return append(is_signed ? Opcode::SExt : Opcode::ZExt, l.i32, 0, {vectorElement(v, n.type, i)});
      };
      const OpId product = arithmetic(Opcode::Mul, extended(a), extended(b));
      return append(Opcode::Trunc, l.i16, 0, {arithmetic(Opcode::LShr, product, integer(l.i32, 16))});
    });
  }
  case Builtin::__builtin_ia32_pmaddwd128:
  case Builtin::__builtin_ia32_psadbw128: {
    const QualType from = type_of(0);
    const bool is_products = id == Builtin::__builtin_ia32_pmaddwd128;
    const OpId a = arg(0), b = arg(1);
    if (const auto part = vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        return intrinsic(is_products ? Intrinsic::PMADDWD : Intrinsic::PSADBW, *part,
                         {vectorPart(a, from, 0), vectorPart(b, from, 0)});
      });
    if (!is_products)
      return makeVector(n.type, [&](uint64_t i) {
        OpId sum = longInteger(0);
        for (uint64_t j = 8 * i; j != 8 * i + 8; ++j) {
          auto extended = [&](OpId v) { return append(Opcode::ZExt, l.i64, 0, {vectorElement(v, from, j)}); };
          const OpId x = arithmetic(Opcode::Sub, extended(a), extended(b));
          sum =
              arithmetic(Opcode::Add, sum,
                         select(compare(Pred::SLT, x, longInteger(0)), arithmetic(Opcode::Sub, longInteger(0), x), x));
        }
        return sum;
      });
    return makeVector(n.type, [&](uint64_t i) {
      auto product = [&](uint64_t j) {
        auto extended = [&](OpId v) { return append(Opcode::SExt, l.i32, 0, {vectorElement(v, from, j)}); };
        return arithmetic(Opcode::Mul, extended(a), extended(b));
      };
      return arithmetic(Opcode::Add, product(2 * i), product(2 * i + 1));
    });
  }
  case Builtin::__builtin_ia32_packsswb128:
  case Builtin::__builtin_ia32_packssdw128:
  case Builtin::__builtin_ia32_packuswb128: {
    const QualType from = type_of(0);
    const OpId a = arg(0), b = arg(1);
    if (const auto part = vectorPartType(n.type))
      return makeVectorOfParts(n.type, [&](uint64_t) {
        return intrinsic(id == Builtin::__builtin_ia32_packsswb128   ? Intrinsic::PACKSSWB
                         : id == Builtin::__builtin_ia32_packssdw128 ? Intrinsic::PACKSSDW
                                                                     : Intrinsic::PACKUSWB,
                         *part, {vectorPart(a, from, 0), vectorPart(b, from, 0)});
      });
    const TypeId wide = l.valueType(from.element());
    const int64_t range = int64_t(1) << 8 * sizeOf(n.type.element());
    const int64_t least = id == Builtin::__builtin_ia32_packuswb128 ? 0 : -range / 2;
    const OpId low = integer(wide, least), high = integer(wide, least + range - 1);
    return makeVector(n.type, [&](uint64_t i) {
      OpId x = vectorElement(i < from->count ? a : b, from, i % from->count);
      x = select(compare(Pred::SLT, x, low), low, x);
      x = select(compare(Pred::SGT, x, high), high, x);
      return append(Opcode::Trunc, l.valueType(n.type.element()), 0, {x});
    });
  }
  case Builtin::__builtin_ia32_pmovmskb128:
  case Builtin::__builtin_ia32_movmskps:
  case Builtin::__builtin_ia32_movmskpd: {
    const QualType type = type_of(0);
    const OpId v = arg(0);
    if (vectorPartType(type))
      return intrinsic(id == Builtin::__builtin_ia32_pmovmskb128 ? Intrinsic::PMovMskB
                       : id == Builtin::__builtin_ia32_movmskps  ? Intrinsic::MovMskPS
                                                                 : Intrinsic::MovMskPD,
                       l.i32, {vectorPart(v, type, 0)});
    OpId signs = integer(l.i32, 0);
    for (uint64_t i = 0, size = sizeOf(type.element()); i != type->count; ++i) {
      const TypeId bits = l.integerType(8 * size);
      const OpId x = loadValue(bits, pointerOffset(v, i * size), size);
      const OpId sign = append(Opcode::ZExt, l.i32, 0, {compare(Pred::SLT, x, integer(bits, 0))});
      signs = arithmetic(Opcode::Or, signs, arithmetic(Opcode::Shl, sign, integer(l.i32, i)));
    }
    return signs;
  }
  case Builtin::__builtin_ia32_rcpps:
  case Builtin::__builtin_ia32_rcpss:
  case Builtin::__builtin_ia32_rsqrtps:
  case Builtin::__builtin_ia32_rsqrtss: {
    const bool is_root = id == Builtin::__builtin_ia32_rsqrtps || id == Builtin::__builtin_ia32_rsqrtss;
    const OpId a = arg(0);
    const OpId r = instruction(is_root ? Intrinsic::RSqrtPS : Intrinsic::RcpPS, is_root ? "rsqrtps" : "rcpps", a);
    return id == Builtin::__builtin_ia32_rcpps || id == Builtin::__builtin_ia32_rsqrtps
               ? r
               : replace_first(a, vectorElement(r, n.type, 0));
  }
  case Builtin::__builtin_ia32_cvtps2dq:
    return instruction(Intrinsic::CvtPS2DQ, "cvtps2dq", arg(0));
  case Builtin::__builtin_ia32_cvttps2dq:
    return instruction(Intrinsic::CvttPS2DQ, "cvttps2dq", arg(0));
  case Builtin::__builtin_ia32_cvtpd2dq:
    return instruction(Intrinsic::CvtPD2DQ, "cvtpd2dq", arg(0));
  case Builtin::__builtin_ia32_cvttpd2dq:
    return instruction(Intrinsic::CvttPD2DQ, "cvttpd2dq", arg(0));
  case Builtin::__builtin_ia32_cvtpd2ps:
    return instruction(Intrinsic::CvtPD2PS, "cvtpd2ps", arg(0));
  case Builtin::__builtin_ia32_cvtss2si:
  case Builtin::__builtin_ia32_cvtss2si64:
    return instruction(Intrinsic::CvtSS2SI, "cvtss2si", arg(0));
  case Builtin::__builtin_ia32_cvttss2si:
  case Builtin::__builtin_ia32_cvttss2si64:
    return instruction(Intrinsic::CvttSS2SI, "cvttss2si", arg(0));
  case Builtin::__builtin_ia32_cvtsd2si:
  case Builtin::__builtin_ia32_cvtsd2si64:
    return instruction(Intrinsic::CvtSD2SI, "cvtsd2si", arg(0));
  case Builtin::__builtin_ia32_cvttsd2si:
  case Builtin::__builtin_ia32_cvttsd2si64:
    return instruction(Intrinsic::CvttSD2SI, "cvttsd2si", arg(0));
  case Builtin::__builtin_ia32_cvtsd2ss: {
    const QualType from = type_of(1);
    const OpId a = arg(0), b = arg(1);
    return replace_first(a, cast(vectorElement(b, from, 0), from.element(), n.type.element()));
  }
  case Builtin::__builtin_ia32_pause:
  case Builtin::_mm_pause:
    return intrinsic(Intrinsic::Pause, l.void_type, {}, true);
  case Builtin::_mm_getcsr: {
    const OpId slot = newSlot(l.i32, 4);
    assembly("stmxcsr %0", slot, 4);
    return loadValue(l.i32, slot, 4);
  }
  case Builtin::_mm_setcsr: {
    const OpId slot = newSlot(l.i32, 4);
    storeValue(arg(0), slot, 4);
    assembly("ldmxcsr %0", slot, 4);
    return OpId::None;
  }
  case Builtin::cpu_init:
    if (m.target.isAArch64())
      return fail("__builtin_cpu_init for AArch64", l.void_type);
    return libraryCall("__cpu_indicator_init", l.void_type, {});
  case Builtin::cpu_is: {
    const OpId field = symbolAddress(l.cpuModelSymbol("__cpu_model"), body[args[0]].int_value);
    return append(Opcode::ZExt, l.i32, 0, {compare(Pred::EQ, loadValue(l.i32, field, 4), arg(1))});
  }
  case Builtin::cpu_supports: {
    const uint32_t feature = body[args[0]].int_value, word = feature / 32;
    const OpId address = word ? symbolAddress(l.cpuModelSymbol("__cpu_features2"), 4 * (word - 1))
                              : symbolAddress(l.cpuModelSymbol("__cpu_model"), 12);
    const OpId bit = append(Opcode::LShr, l.i32, 0, {loadValue(l.i32, address, 4), integer(l.i32, feature % 32)});
    return append(Opcode::And, l.i32, 0, {bit, integer(l.i32, 1)});
  }
  case Builtin::flt_rounds: {
    // [C 5.2.4.2.2]: 1 is to nearest, 0 toward zero, 2 upward, 3 downward. The registers number the modes differently:
    // bits 13 and 14 of MXCSR: to nearest, downward, upward, toward zero => 1, 3, 2, 0: 0x2d, with two bits each
    // bits 22 and 23 of FPCR: to nearest, upward, downward, toward zero => 1, 2, 3, 0: 0x39
    const bool is_arm = m.target.isAArch64();
    const OpId slot = newSlot(l.i32, 4);
    if (is_arm)
      assembly("mrs x9, fpcr\nstr w9, %0", slot, 4, {"x9"});
    else
      assembly("stmxcsr %0", slot, 4);
    const OpId doubled =
        append(Opcode::LShr, l.i32, 0, {loadValue(l.i32, slot, 4), constant(is_arm ? 21 : 12, n.type)});
    const OpId shift = append(Opcode::And, l.i32, 0, {doubled, constant(6, n.type)});
    const OpId table = append(Opcode::LShr, l.i32, 0, {constant(is_arm ? 0x39 : 0x2d, n.type), shift});
    return append(Opcode::And, l.i32, 0, {table, constant(3, n.type)});
  }
  case Builtin::__builtin_thread_pointer:
    return intrinsic(Intrinsic::ThreadPointer, l.ptr, {}, false);
  case Builtin::return_address:
  case Builtin::frame_address:
    if (!body[args[0]].is(NodeKind::IntConst) || body[args[0]].int_value > 0xffff)
      return fail("the address of a distant frame", l.ptr);
    return intrinsic(id == Builtin::return_address ? Intrinsic::ReturnAddress : Intrinsic::FrameAddress, l.ptr,
                     {arg(0)}, /*has_effect=*/body[args[0]].int_value != 0);
  // A frame begins with the functions that resume and destroy the coroutine. The first is null at the last suspension.
  // The promise is behind them.
  case Builtin::coro_resume:
  case Builtin::coro_destroy: {
    const OpId frame = arg(0);
    const OpId function = loadValue(l.ptr, pointerOffset(frame, id == Builtin::coro_destroy ? 8 : 0), 8);
    return simpleCall(function, l.void_type, {frame}, /*may_unwind=*/true);
  }
  case Builtin::coro_done:
    return compare(Pred::EQ, loadValue(l.ptr, arg(0), 8), f.getConst(Opcode::ConstNull, l.ptr, 0));
  case Builtin::coro_promise: {
    if (!body[args[1]].is(NodeKind::IntConst) || !body[args[2]].is(NodeKind::IntConst))
      return fail("'__builtin_coro_promise' with arguments that are not constant", l.ptr);
    const int64_t align = std::max<int64_t>(int64_t(body[args[1]].int_value), 1), offset = (15 + align) / align * align;
    return pointerOffset(arg(0), body[args[2]].int_value ? -offset : offset);
  }
  case Builtin::coro_noop:
    return symbolAddress(l.noopCoroutineSymbol(fn));
  case Builtin::clear_padding: {
    const QualType type = body[args[0]].type.element();
    const Place object{pointer(args[0]), type, alignOf(type), type.isVolatile()};
    std::vector<uint8_t> bits(sizeOf(type));
    markValueBits(type, 0, bits);
    for (size_t i = 0, end; i != bits.size(); i = end) {
      end = std::find_if(bits.begin() + i, bits.end(), [&](uint8_t b) { return b != bits[i]; }) - bits.begin();
      if (!bits[i]) {
        const Place padding = part(object, type, i);
        setMemory(materialize(padding.address), integer(l.i8, 0), longInteger(end - i), padding.align,
                  object.is_volatile);
      } else if (bits[i] != 0xff) {
        for (size_t j = i; j != end; ++j) {
          const OpId address = materialize(part(object, type, j).address);
          const OpId v =
              arithmetic(Opcode::And, loadValue(l.i8, address, 1, object.is_volatile), integer(l.i8, bits[j]));
          storeValue(v, address, 1, object.is_volatile);
        }
      }
    }
    return OpId::None;
  }
  case Builtin::__atomic_thread_fence:
  case Builtin::__c11_atomic_thread_fence:
    withOrder(Intrinsic::Fence, {}, scalar(args[0]));
    return OpId::None;
  case Builtin::__atomic_signal_fence:
  case Builtin::__c11_atomic_signal_fence:
    return intrinsic(Intrinsic::Fence, l.void_type, {}, true);
  case Builtin::__sync_synchronize:
    return intrinsic(Intrinsic::Fence, l.void_type, {}, true, orderOf(5));
  default:
    return fail(n.extra < unsigned(Builtin::AddWithOverflow) ? "'" + std::string(builtinInfo(n.extra).name) + "'"
                                                             : "kind of builtin",
                n.type->isAggregate() || n.type->isComplex() ? l.ptr : l.valueType(n.type));
  }
}
