//===- IR.h - Functions as arrays indexed by 32-bit ids ---------*- C++ -*-===//
#pragma once

#include "IR/Definitions.h"
#include "Support/CallConv.h"
#include "Support/Triple.h"
#include "Support/Vec.h"
#include <algorithm>
#include <bit>
#include <functional>
#include <iterator>
#include <memory>
#include <mutex>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace lamvil {
// Arguments, constants and instructions of one function. The id of an op is
// also the id of its result.
enum class OpId : uint32_t { None = ~0u };
enum class BlockId : uint32_t { None = ~0u };
enum class TypeId : uint32_t {};
// The first entry of ModuleInfo::types.
constexpr TypeId void_type{};

enum class Opcode : uint8_t {
#define OP(Name, Text) Name,
#include "IR/Ops.def"
};

// A mask of `n` bits, 0 to 64.
inline uint64_t lowBits(unsigned n) { return n ? ~0ull >> (64 - n) : 0; }
inline int64_t signExtend(uint64_t v, unsigned bits) { return int64_t(v << (64 - bits)) >> (64 - bits); }

const char *getName(Opcode opc);
inline bool isConstant(Opcode opc) { return opc >= Opcode::ConstInt && opc <= Opcode::ConstOpaque; }
inline bool isBinary(Opcode opc) { return opc >= Opcode::Add && opc <= Opcode::FRem; }
inline bool isCast(Opcode opc) { return opc >= Opcode::Trunc && opc <= Opcode::AddrSpaceCast; }
inline bool isTerminator(Opcode opc) { return opc >= Opcode::Ret; }
// The result depends only on the operands and the fields of the op.
inline bool isArithmetic(Opcode opc) { return opc >= Opcode::Add && opc < Opcode::Phi; }
// Integers, or vectors of them.
inline bool isMinMax(Opcode opc) { return opc >= Opcode::SMin && opc <= Opcode::UMax; }
inline bool isCall(Opcode opc) { return opc == Opcode::Call || opc == Opcode::Invoke; }
inline bool hasWords(Opcode opc) {
  return opc == Opcode::ExtractValue || opc == Opcode::InsertValue || opc == Opcode::ShuffleVector;
}

// Op::flags.
enum : unsigned {
  // Integer operators, Trunc, and GEP (NSW: nusw).
  NUW = 1 << 0,
  NSW = 1 << 1,
  Exact = 1 << 2,
  InBounds = 1 << 3,
  // ICmp
  SameSign = 1 << 0,
  // Floating-point operators: seven fast-math flags.
  Contract = 1 << 5,
  FMFMask = (1 << 7) - 1,
  // ZExt, UIToFP
  NNeg = 1 << 7,
  // ICmp, FCmp: predicate in LLVM's order.
  PredShift = 8,
  // Alloca, Load, Store, Arg: log2 of the alignment.
  AlignMask = (1 << 6) - 1,
  Volatile = 1 << 6,
  // LandingPad
  Cleanup = 1 << 0,
  // Arg: points to an object that nothing else accesses in this function.
  NoAlias = 1 << 6,
  // Arg: points to a copy that the call makes of the object.
  ByVal = 1 << 7,
  // Alloca: is or contains an array. Known if there is a stack protector.
  HasArray = 1 << 6,
  // Alloca: what accesses it may overflow. Set by the stack protector.
  MayOverflow = 1 << 7,
  // Alloca: above all others. The guard of the stack protector.
  AtTop = 1 << 8,
  // Call: does not access the slots of this function. Known after the last pass.
  Tail = 1 << 0,
  // The inliner may look at the callee: it is finished before the caller.
  CalleeIsFinal = 1 << 1,
};

class Op {
  friend class Func;

public:
  Opcode opc = Opcode::Dead;
  TypeId type : 24 = TypeId(0);
  uint32_t flags : 12 = 0;
  // Limit for the words of ExtractValue, InsertValue and ShuffleVector, whose
  // number is in flags.
  static constexpr uint32_t max_words = (1 << 12) - 1;

private:
  uint32_t operand_count : 20 = 0;
  // Index of the first operand in the pool. Constants: low half of the bits.
  // Arg: number of bytes that can be loaded from it.
  uint32_t operands = 0;

public:
  // Constants: high half of the bits. Alloca: allocated type. Load, Store:
  // TBAA tag. GEP: scale of the index. Call, Invoke: call info. Arg: number.
  // CondBr: probability of the first successor, or 0 if it is not known.
  // ExtractValue, InsertValue, ShuffleVector: first of flags words.
  uint32_t extra = 0;
  BlockId block = BlockId::None;

private:
  OpId prev = OpId::None, next = OpId::None;
  // Slot in the operand pool; constants keep no list.
  uint32_t first_use = 0;

public:
  uint32_t numOperands() const { return operand_count; }
};
static_assert(sizeof(Op) == 32);

// Branch probabilities are in units of 2^-31. A known one is in [1, certain - 1]; 0 means not known.
constexpr uint32_t certain = 1u << 31;
constexpr uint32_t toProbability(uint32_t weight, uint32_t other_weight) {
  const uint64_t sum = uint64_t(weight) + other_weight;
  return sum ? std::clamp<uint64_t>((uint64_t(weight) << 31) / sum, 1, certain - 1) : 0;
}
constexpr uint32_t invertProbability(uint32_t p) { return p ? certain - p : 0; }

// The passes do not look into Other and those after it.
enum class TypeKind : uint8_t { Void, Int, Float, Ptr, Vector, Struct, Bytes, Other, WideInt, X87, Array };

struct TypeInfo {
  TypeKind kind;
  // Int (at most 64), Float (float and double only), Ptr and Vector: width of a
  // value. 0 for all others, which the passes do not split.
  uint32_t bits;
  // Size in memory including the tail padding; 0 if there is none.
  uint64_t size;
  // Struct: its slice of ModuleInfo::fields. Array: num_fields elements.
  // WideInt: num_fields is the width.
  uint32_t first_field = 0, num_fields = 0;
  // Vector: the type of its elements, which have no padding. Array. A vector of i1
  // that a pass created is Other and has the number of elements in bits.
  TypeId element{};

  // Returns an upper bound of the bytes that a load or store of the type accesses. It is 6 for an i48, whose size is 8,
  // but also 16 for an x86_fp80 or a <3 x float>, which access 10 and 12. So it does not show that a store overwrites
  // all of an object.
  uint64_t accessSize() const { return kind == TypeKind::Int ? (bits + 7) / 8 : size; }
};

struct Field {
  TypeId type;
  uint32_t offset;
};

// The callees that passes or the code generators know.
enum class Intrinsic : uint8_t {
  None,
#define INTRINSIC(Name, LLVMName) Name,
#include "IR/Intrinsics.def"
  // An intrinsic that is not in the list.
  Unknown,
  // An instruction of AArch64 whose result and operands are vectors of 64 or 128 bits. The first argument is the
  // constant word without registers, with bit 32 set if the first vector is in the register of the result, and bit 33
  // if it sets FPSR.QC. Bits 34 and 35: one less than the number of vectors of the table, for TBL and TBX.
  NeonInstruction,
  // LD3 and LD4 of whole vectors. Arguments: the word, with the number of the vector that the call returns from bit 32
  // on, and the pointer. The instruction selector makes one instruction of calls that differ only in this number.
  NeonLoad,
  // ST3 and ST4 of whole vectors. Arguments: the word, the pointer, the vectors.
  NeonStore,
  // Memory operations of these kinds have no callee; see AtomicInfo.
  AtomicLoad,
  AtomicStore,
  AtomicRMW,
  CmpXchg,
  Fence,
  // The first argument is the block of InlineAsm, or null if no operand is in it.
  InlineAsm,
  // Functions of the C library; pow is the one with double.
  Pow,
  Memcmp,
  Strcmp,
  Strcpy,
  Strlen,
  Strncmp,
  Strnlen,
};
inline bool isLifetimeMarker(Intrinsic k) { return k == Intrinsic::LifetimeStart || k == Intrinsic::LifetimeEnd; }
inline bool isMemIntrinsic(Intrinsic k) { return k >= Intrinsic::Memcpy && k <= Intrinsic::Memset; }
inline bool isNeon(Intrinsic k) { return k >= Intrinsic::NeonInstruction && k <= Intrinsic::NeonStore; }
// Of LD3, LD4, ST3 or ST4.
inline unsigned numNeonVectors(uint64_t word) { return word & 0x4000 ? 3 : 4; }
inline bool isLibraryFunction(Intrinsic k) { return k >= Intrinsic::Pow; }
inline bool isStringFunction(Intrinsic k) { return k > Intrinsic::Pow; }

// In LLVM's order.
enum class AtomicOp : uint8_t { Xchg, Add, Sub, And, Nand, Or, Xor, Max, Min, UMax, UMin, Other };
struct AtomicInfo {
  AtomicOp op = AtomicOp::Other;
  bool is_seq_cst = false;
  // The object may be at an address that is not a multiple of its size.
  bool is_unaligned = false;
  bool operator==(const AtomicInfo &) const = default;
};

enum class Extension : uint8_t { None, Sign, Zero };
// How a function takes one parameter, as far as its type does not say it.
struct ParamInfo {
  Extension extension;
  bool is_sret, is_byval;
  // byval: log2 of the alignment and size of the object.
  uint8_t align;
  uint32_t size;
  // AArch64: how many from this on are all in registers or all on the stack, if it is the first of several.
  uint8_t num_grouped;
};
// How a function is called.
struct ABIInfo {
  // Slice of ModuleInfo::params. Further arguments have no ParamInfo.
  uint32_t first_param = 0, num_params = 0;
  Extension result = Extension::None;
  bool is_vararg = false;
  CallConv convention = CallConv::Default;
  // What the code generators cannot do, or null.
  const char *unsupported = nullptr;
};

struct CallInfo {
  Intrinsic kind = Intrinsic::None;
  // Accesses to memory that loads and stores can reach.
  bool reads = true, writes = true;
  // Writes to memory that loads cannot reach.
  bool writes_hidden = true;
  // Only memory that its pointer arguments point into.
  bool arg_mem_only = false;
  // Writes at most errno, among the memory that loads can reach.
  bool writes_only_errno = false;
  // May not come back other than by unwinding.
  bool may_not_return = true;
  bool may_unwind = true;
  // An object that exists before the call may not exist after it.
  bool may_free = true;
  // Has no effect other than its result, whatever the arguments are.
  bool speculatable = false;
  // The result points to a new object.
  bool returns_no_alias = false;
  // A second copy of the call would mean something else.
  bool no_duplicate = false;
  // Becomes instructions, not a call.
  bool is_intrinsic = false;
  bool no_inline = false, always_inline = false;
  // Must not become a tail call.
  bool no_tail = false;
  // Must become one: a Ret of its result, or of nothing, follows.
  bool must_tail = false;
  // Must stay in its function, whose frame it accesses, or have no copy.
  bool is_pinned = false;
  // The callee may have FunctionInfo::no_cf_check: an indirect call needs the prefix notrack.
  bool no_cf_check = false;
  // Like setjmp: what lives after the call lives until the function returns.
  bool returns_twice = false;
  // The type and the convention; ~0 for what is not a call.
  uint32_t signature = ~0u;
  // The symbol of the callee, or ~0.
  uint32_t callee = ~0u;
  // Bit n: the callee does not keep argument n. Set for the first 32 only.
  uint32_t no_capture = 0;
  bool mayCapture(uint32_t n) const { return n >= 32 || !(no_capture >> n & 1); }
  // Bit n: the callee does not write through argument n. Set for the first 32 only.
  uint32_t no_write = 0;
  bool mayWriteThrough(uint32_t n) const { return writes && (n >= 32 || !(no_write >> n & 1)); }
  // A pass made this entry; LLVM's attributes for it do not exist yet.
  bool created = false;
  // Memory intrinsics: log2 of the alignments.
  uint8_t dst_align = 0, src_align = 0;
  AtomicInfo atomic{};
  // Index in ModuleInfo::assembly, or ~0.
  uint32_t assembly = ~0u;
  // Index in ModuleInfo::abis; 0 is one without attributes.
  uint32_t abi = 0;
  bool mayStop(bool is_invoke) const { return may_not_return || (may_unwind && !is_invoke); }
  // Without a result that is used, the call can be deleted.
  bool isRemovable() const { return !writes && !writes_hidden && !may_not_return && !may_unwind; }
  // Equal arguments and memory give equal results.
  bool isPure() const { return !writes && !writes_hidden && !returns_no_alias; }
  bool operator==(const CallInfo &) const = default;
};

enum class TLSModel : uint8_t { None, LocalExec, InitialExec, GeneralDynamic };

// The address of a symbol in the bytes of a constant.
struct DataReloc {
  uint32_t offset, symbol;
  int64_t addend;
};

// A global value or an opaque constant.
struct SymbolInfo {
  // Differs from the address of every other object.
  bool is_object;
  bool is_non_null;
  // Memory that never changes.
  bool is_constant;
  // An internal variable that only the functions in ModuleInfo::functions use,
  // and only to access it.
  bool is_uncaptured;
  // Set by CallGraph::removeUnreadStores() for an uncaptured variable that no live function reads. The stores to it are
  // erased. Also set for the variables that findDeadGlobals() returns.
  bool is_dead = false;
  // Set by the front end: only this module refers to it, and without a reference it can go.
  bool is_discardable = false;
  // Log2 of the alignment.
  uint8_t align;
  // alloc_size: the operands of a call with the size of the new object and with the count, + 1; 0 for none.
  uint8_t alloc_size = 0, alloc_count = 0;
  // Number of bytes that can be loaded.
  uint64_t size;
  // Their contents if they are constant and numbers, or null. ConstOpaque: the
  // value in memory, or null if it is not known.
  const uint8_t *data = nullptr;
  // A pass made this variable. It has no name.
  bool created = false;
  // The linker knows the distance to variables that passes make: it is dso_local, and not thread-local, extern_weak, or
  // a local symbol in a comdat.
  bool is_near = false;
  // If a pass made a table of addresses: its slice of ModuleInfo::relative_addresses. Then `data` is null.
  uint32_t first_address = 0, num_addresses = 0;
  // Index in ModuleInfo::functions, or ~0.
  uint32_t function = ~0u;
  // ConstOpaque: slice of ModuleInfo::data_relocs, by offset.
  uint32_t first_reloc = 0, num_relocs = 0;
  // In the same executable or shared object, so no GOT is needed.
  bool is_dso_local = false;
  // Calls go through the GOT rather than the PLT.
  bool no_plt = false;
  TLSModel tls = TLSModel::None;
  Linkage linkage = Linkage::Undefined;
  Visibility visibility = Visibility::Default;
  // References from code go to the definition in this module, although the
  // dynamic linker may bind the symbol to another one.
  bool is_bound_locally = false;
  // Set by the front end: a function that has the name of one of the C library, but is another one because of
  // -fno-builtin or its type.
  bool is_not_library = false;
  // In the object file. Empty for constants.
  std::string_view name{};
};

// The functions whose returns check that a guard value on the stack is still there: none, those with a slot that may
// overflow, or all.
enum class StackProtector : uint8_t { None, Strong, All };

// -fzero-call-used-regs=: which registers that a function uses, and that it need not preserve, are zero when it
// returns, except for those of the result: none, used-gpr or used.
enum class ZeroedRegisters : uint8_t { None, General, All };

// On x86, what a memory operand is relative to: fs is the thread pointer, and the Linux kernel finds the data of a CPU
// with gs.
enum class Segment : uint8_t { None, FS, GS };

// The functions that keep a frame pointer although they do not need it. On arm64, all that make calls do anyway.
enum class FramePointer : uint8_t { None, NonLeaf, All };

// A function whose body is a Func.
struct FunctionInfo {
  uint32_t signature;
  // Functions of different features cannot be inlined into each other.
  uint32_t features;
  // Symbol + 1 of the personality function; 0 if there is none.
  uint32_t personality;
  bool no_inline, always_inline, inline_hint, is_cold;
  // Other modules have no copy, or are unlikely to have one.
  bool is_local;
  // Can be deleted once no function calls it.
  bool is_discardable;
  // The function that runs is this body, not a copy that was optimized otherwise.
  bool is_exact;
  // Calls in the functions of the module before inlining, and how often it is an argument of one.
  uint32_t num_calls = 0;
  // Index in ModuleInfo::abis.
  uint32_t abi = 0;
  TypeId result{};
  bool no_red_zone = false, no_tail_calls = false, no_jump_tables = false;
  // It has variable arguments, or no_tail_calls.
  bool no_tail_recursion = false;
  // It must not use vector registers, or must stay small.
  bool no_vectorize = false;
  // optsize or minsize: passes that copy code have lower limits.
  bool optimizes_size = false;
  bool has_unwind_table = true;
  StackProtector stack_protector = StackProtector::None;
  FramePointer frame_pointer = FramePointer::None;
  // The extensions it may use, as bits of X86Features.h. printLLVM() names them in target-features.
  uint32_t x86_features = 0;
  // What the code generators cannot do for it or a function inlined into it.
  const char *unsupported = nullptr;
  // Index in ModuleInfo::subprograms, or ~0.
  uint32_t subprogram = ~0u;
  // No pointer leads to it, so that it needs no endbr64 for ModuleInfo::tracksBranches().
  bool is_only_called = false;
  // -pg -mfentry, without the attribute no_instrument_function.
  bool calls_fentry = false;
  // The attribute nocf_check, with ModuleInfo::tracksBranches(): it has no endbr64 at its entry.
  bool no_cf_check = false;
};

// Whether vectors of 128 bits have registers. The arguments are LLVM's triple
// and target-features; an empty triple stands for x86-64.
bool hasVectorRegisters(std::string_view triple, std::string_view features);

// Location `loc` of the callee in the copy that a call made.
struct InlinedLoc {
  uint32_t loc;
  // Index in Func::inlined_calls, or ~0 for the function itself.
  uint32_t call;
  // Set by Func::mergeLoc() for code that replaces code at `loc` and at this location; ~0 stands for more than one.
  // The writer emits line 0 unless both have the same line. 0: not merged.
  uint32_t other_loc = 0;
};

// Struct-path TBAA. A type is the list of its fields; the only field of a
// scalar type is its parent. A tag is an access to a field of a base type.
struct TBAAType {
  uint32_t fields, num_fields;
  // The last type on the way over the parents.
  uint32_t root;
};
struct TBAAField {
  uint32_t type;
  uint64_t offset;
};
struct TBAATag {
  // ~0: LLVM's node is not understood.
  uint32_t base, access;
  uint64_t offset;
};

// What the functions of a module share, and threads that run passes. The bridge
// fills the tables and creates LLVM's object for each entry that a pass appends.
// Operand `i` is an argument, a result or both of the call. An operand that is neither has 16 bytes at offset 16 * i of
// a block, which hold its value, or the address of a Memory operand, before and after the text.
struct InlineAsm {
  struct Operand {
    enum KindTy : uint8_t {
      General,
      // x86: rax, rcx, rdx or rbx.
      HighByte,
      Vector,
      // The register `name`.
      Fixed,
      Memory,
      Immediate,
      // A constant after inlining.
      Constant,
      // In the register of operand `value`.
      Tied,
      // The condition `name` after the text.
      Flag,
      // rsp. The text may call functions, but leaves it unchanged.
      StackPointer,
    } kind;
    bool is_read = false, is_written = false;
    // In bytes.
    uint32_t size = 0;
    int64_t value = 0;
    std::string name{};
    // Index of the argument of the call, which is the address of a Memory operand. 0: none.
    uint32_t argument = 0;
    // Number of the result of the call, from 1 on. 0: none.
    uint32_t result = 0;
    // The constants from first_immediate to last_immediate can be immediates instead of in the register. Empty if the
    // constraint allows none.
    int64_t first_immediate = 0, last_immediate = -1;
  };
  // Operands are % and their number. Empty for what only hides values from the passes.
  std::string text;
  bool has_operands;
  std::vector<Operand> operands;
  // Names of registers and flags.
  std::vector<std::string> clobbers;
  // asm goto: the number of labels, which are the local labels first_label + 1 and so on in the text. From `labels_at`
  // on, the text defines them, and sets the last operand to the number of the label that it jumped to, or 0.
  uint32_t num_labels = 0, labels_at = 0;
  static constexpr unsigned first_label = 900000;
  uint32_t blockSize() const { return 16 * operands.size(); }
  // The size of the value in the register of operand `i`: an operand that is tied to it can be wider.
  uint32_t registerSize(size_t i) const {
    uint32_t size = operands[i].size;
    for (const Operand &o : operands)
      if (o.kind == Operand::Tied && size_t(o.value) == i)
        size = std::max(size, o.size);
    return size;
  }
};

class ModuleInfo {
public:
  Triple target;
  // Operators of the source became operations on whole vectors.
  bool has_vector_operators = false;
  // There are calls of Intrinsic::ObjectSize.
  bool has_object_sizes = false;
  // An entry of a table of addresses, 32 bits: the address of `symbol` + `offset` - the address of the table. 0 is
  // null, whose `symbol` is ~0.
  struct RelativeAddress {
    uint32_t symbol;
    int32_t offset;
    bool operator==(const RelativeAddress &) const = default;
  };
  SharedArray<RelativeAddress> relative_addresses;
  // Addresses have 64 bits, and the symbols with is_near are less than 2 GiB apart.
  bool has_relative_tables = false;
  SharedArray<TypeInfo, TypeId> types;
  OwnedVec<Field> fields;
  // Those that passes created are the last.
  SharedArray<CallInfo> calls;
  // Those that passes created are the last.
  SharedArray<SymbolInfo> symbols;
  OwnedVec<DataReloc> data_relocs;
  OwnedVec<FunctionInfo> functions;
  OwnedVec<ABIInfo> abis;
  // Whether an element of `abis` has CallConv::PreserveNone.
  bool uses_preserve_none = false;
  // -fcf-protection, as in __CET__ and GNU_PROPERTY_X86_FEATURE_1_AND: 1 for indirect branches, 2 for returns.
  uint8_t cf_protection = 0;
  // Indirect calls and jumps without the prefix notrack have to lead to an endbr64.
  bool tracksBranches() const { return cf_protection & 1; }
  // -fstack-clash-protection: the stack pointer does not move over a page of the stack that was not touched.
  bool probes_stack = false;
  ZeroedRegisters zeroed_registers = ZeroedRegisters::None;
  // -mno-sse and -mno-80387: nothing may use those registers.
  bool no_sse = false, no_x87 = false;
  // -mstack-alignment=8: the alignment of the stack pointer before the call of a function.
  uint8_t stack_align = 16;
  // Not with -falign-loops=1.
  bool aligns_loops = true;
  OwnedVec<ParamInfo> params;
  std::vector<InlineAsm> assembly;
  OwnedVec<TBAAType> tbaa_types;
  OwnedVec<TBAAField> tbaa_fields;
  // Tag 0 is none.
  OwnedVec<TBAATag> tbaa_tags;
  uint32_t errno_tag = 0;
  // Symbols of the stack protector: the function that reports, and the guard value or ~0 if it is at offset 40.
  uint32_t stack_check_fail = ~0u, stack_guard = ~0u;
  // What the address of the guard value is relative to.
  Segment guard_segment = Segment::FS;
  // By register, the function that calls and jumps go to instead of the address in this register, or empty.
  OwnedVec<uint32_t> indirect_thunks;
  // -mretpoline: the function that calls and jumps go to with the address in r11, or ~0. Modules that need it define
  // it.
  uint32_t retpoline_thunk = ~0u;
  // The function that is jumped to instead of returning, or ~0.
  uint32_t return_thunk = ~0u;
  // -g without FunctionInfo::has_unwind_table: .debug_frame has the unwind information of all functions instead of
  // .eh_frame.
  bool has_debug_frame = false;
  // -mharden-sls=return and -mharden-sls=indirect-jmp: int3 is behind each of them, which a processor may execute
  // speculatively.
  bool hardens_returns = false, hardens_jumps = false;
  // __fentry__, or ~0. Functions with FunctionInfo::calls_fentry call it before they set up the frame.
  uint32_t fentry = ~0u;
  // Calls and jumps to thunks have the prefix cs, which does nothing: the Linux kernel replaces them by instructions
  // that are one byte longer.
  bool pads_thunks = false;
  // -fpatchable-function-entry=N,N: how many nops of one byte are in front of each function. Their addresses are in
  // the section __patchable_function_entries.
  uint16_t num_entry_nops = 0;
  // Set by the front end or the bridge if the module calls llvm.expect or llvm.expect.with.probability.
  bool has_expect = false;
  // What the metadata of the branches back says about their loops, by
  // Attachment::meta.
  struct LoopFacts {
    // It must stay scalar.
    bool is_scalar = false;
    // It ends, or has an effect.
    bool is_finite = false;
  };
  OwnedVec<LoopFacts> loop_facts;
  LoopFacts loopFacts(uint32_t meta) const { return meta < loop_facts.size() ? loop_facts[meta] : LoopFacts(); }
  // Maps Attachment::meta to the same metadata without alias scopes. Has no
  // entries after the last one with scopes.
  OwnedVec<uint32_t> meta_without_scopes;
  void addScopedMeta(uint32_t meta, uint32_t without_scopes) {
    while (meta_without_scopes.size() <= meta)
      meta_without_scopes.push(meta_without_scopes.size());
    meta_without_scopes[meta] = without_scopes;
  }

  // For the object writer. Definitions are in the order of the object.
  OwnedVec<Definition> definitions;
  OwnedVec<Comdat> comdats;
  OwnedVec<Structor> structors;
  // Undefined symbols without a reference, which the linker must find anyway.
  OwnedVec<uint32_t> required_symbols;
  // Assembler outside of functions, without what only requires a symbol.
  OwnedVec<std::string_view> assembler;
  std::string_view source_name, ident;
  CompileUnit unit;
  OwnedVec<SourceFile> files;
  OwnedVec<SourceLocation> locations;
  OwnedVec<Subprogram> subprograms;
  // Empty, or begins with the unit.
  OwnedVec<DebugEntry> debug_entries;

  ModuleInfo() { abis.push({}); }
  TypeId getIntType(uint32_t bits);
  // The type of addresses, which each module has.
  TypeId getPtrType() const;
  TypeId getVectorType(TypeId element, uint32_t count);
  // The type of `size` bytes of memory.
  TypeId getBytesType(uint64_t size);
  uint32_t getMemIntrinsic(Intrinsic kind, unsigned dst_align, unsigned src_align);
  // For a call of an intrinsic that a pass makes.
  uint32_t getCreatedCall(CallInfo info);
  // For the front end, which has one thread. The reference is valid until the next symbol is added.
  SymbolInfo &editSymbol(uint32_t i) { return const_cast<SymbolInfo &>(symbols[i]); }
  // Returns the symbol of a private constant variable with the contents `data` and type getBytesType(data.size()).
  uint32_t getConstantData(std::span<const uint8_t> data, unsigned log_align);
  // Returns the symbol of a private constant table.
  uint32_t getRelativeTable(std::span<const RelativeAddress> entries);

private:
  std::mutex constant_data_mutex;
  std::vector<std::unique_ptr<uint8_t[]>> constant_data;
};

// Fields that passes only copy. meta: metadata other than the TBAA tag.
struct Attachment {
  uint32_t loc = 0, meta = 0;
};

// Operand `n` of `user`.
struct UseRef {
  OpId user;
  uint32_t n;
};

using OperandRange = std::span<const OpId>;
using BlockRange = std::span<const BlockId>;

// A DILocalVariable or DILabel of the function or of one inlined call. Two inlined calls of a function have separate
// instances of its variables.
struct VariableInstance {
  // Index in ModuleInfo::debug_entries, or of a metadata node that only the bridge interprets.
  uint32_t variable;
  // Location as in Attachment. Only its inlinedAt counts: the line is that of the first record.
  uint32_t loc;
  // The instance is a DILabel. Its records have no value and mark a position in the code.
  bool is_label = false;
  // Upper bound of the number of its records that are not erased.
  uint32_t num_records = 0;
};

// What a variable of the source is from its place on. A record is no op and no
// use, so the code does not depend on it.
struct DebugRecord {
  // None or an erased op: not known.
  OpId value;
  // Index in Func::instances.
  uint32_t instance;
  // Bits of the variable; size 0: all of them, whose number is not known.
  uint32_t fragment_begin, fragment_size;
  // If is_address and is_indirect: added to the pointer that is in memory at `value`.
  uint32_t pointee_offset;
  // The fragment is in memory at `value` for the whole function.
  bool is_address;
  // `value` is the address of the fragment or, with is_address, the address of a pointer to the fragment.
  bool is_indirect;
  // Only with is_indirect: every store to this memory changes the fragment. False if the address was loaded from a
  // pointer variable, which may have held several addresses.
  bool is_home;
  bool is_erased;
  // Added to `value`.
  uint64_t offset;

  // Restricts the record to bytes [begin, end) of the memory that `offset` counts from. Returns false if no byte of the
  // fragment is there, or only a part of the pointer to it.
  bool limitTo(uint64_t begin, uint64_t end);
  bool overlaps(const DebugRecord &r) const {
    return instance == r.instance &&
           (!fragment_size || !r.fragment_size ||
            (fragment_begin < r.fragment_begin + r.fragment_size && r.fragment_begin < fragment_begin + fragment_size));
  }
  bool isSameFragment(const DebugRecord &r) const {
    return instance == r.instance && fragment_begin == r.fragment_begin && fragment_size == r.fragment_size;
  }
};

// Successor `index` of `block`. Several edges may join the same two blocks.
struct Edge {
  BlockId block;
  uint32_t index;
};

// The links between ops, uses and blocks are private: a pass names an op, a
// block, or an operand by its number, so that their layout can change here.
class Func {
  struct Block {
    OpId first = OpId::None, last = OpId::None;
    uint32_t preds = 0, num_preds = 0;
    uint32_t succs = 0, num_succs = 0;
  };
  // Links the operands with the same value; parallel to the operand pool. Slot
  // 0 is no operand: it ends the lists, and may be written to save a branch. An
  // operand that is a constant is in no list; its links are 0.
  struct Use {
    OpId user;
    uint32_t prev, next;
  };

  // The arena of the thread that works on the function.
  Arena *arena = nullptr;
  Vec<Op, OpId> op_pool;
  Vec<OpId> operand_pool;
  Vec<Use> use_pool;
  Vec<Block, BlockId> blocks;
  uint32_t num_erased_blocks = 0, live_allocas = 0;
  Vec<BlockId> block_pool;
  // The place of the same edge in the other list; parallel to the block pool.
  Vec<uint32_t> edge_pool;
  Vec<uint32_t> word_pool;
  // Open-addressing table of the constants; its size is a power of two.
  Vec<OpId> const_table;
  uint32_t num_consts = 0;
  // The ops that lost their last use since the last removeDead(). Those from
  // num_checked on are new since then.
  Vec<OpId> unused;
  uint32_t num_checked = 0;

  // Calls `fn` for all arrays, including the public ones.
  template <class Self, class Fn> static void forEachPool(Self &f, Fn fn) {
    fn(f.op_pool);
    fn(f.operand_pool);
    fn(f.use_pool);
    fn(f.blocks);
    fn(f.block_pool);
    fn(f.edge_pool);
    fn(f.word_pool);
    fn(f.const_table);
    fn(f.unused);
    fn(f.instances);
    fn(f.records);
    fn(f.record_links);
    fn(f.records_of_value);
    fn(f.records_after_op);
    fn(f.records_at_start);
    fn(f.attachments);
    fn(f.inlined_locs);
    fn(f.inlined_calls);
    fn(f.imported_callees);
    fn(f.imported_arguments);
  }
  OpId *findConst(const Op &c);
  void unlink(OpId op);
  // A list of predecessors, and the operands of a phi, may grow in place up to
  // the next power of two.
  static uint32_t capacity(uint32_t n) { return n ? std::bit_ceil(n) : 0; }
  uint32_t extendOperands(uint32_t n) {
    use_pool.extend(*arena, n);
    return operand_pool.extend(*arena, n);
  }
  uint32_t extendBlocks(uint32_t n) {
    edge_pool.extend(*arena, n);
    return block_pool.extend(*arena, n);
  }
  void addUse(uint32_t slot, OpId op, OpId v) {
    operand_pool[slot] = v;
    Op &def = op_pool[v];
    use_pool[slot] = {op, 0, def.first_use};
    use_pool[def.first_use].prev = slot;
    def.first_use = isConstant(def.opc) ? 0 : slot;
  }
  void removeUse(uint32_t slot) {
    Op &def = op_pool[operand_pool[slot]];
    Use u = use_pool[slot];
    (u.prev ? use_pool[u.prev].next : def.first_use) = u.next;
    use_pool[u.next].prev = u.prev;
    if (!(u.prev | u.next) && !isConstant(def.opc))
      unused.push(*arena, operand_pool[slot]);
  }
  void moveUse(uint32_t from, uint32_t to);

  struct RecordLinks {
    uint32_t next_in_place, next_of_value;
  };
  struct RecordList {
    uint32_t first = ~0u, last = ~0u;
  };
  // Without debug info all of these are empty. A record keeps the value that
  // was erased, whose uses may still be repaired.
  Vec<VariableInstance> instances;
  Vec<DebugRecord> records;
  Vec<RecordLinks> record_links;
  Vec<uint32_t, OpId> records_of_value;
  Vec<RecordList, OpId> records_after_op;
  Vec<RecordList, BlockId> records_at_start;
  void appendRecords(RecordList list, OpId after, BlockId b);
  // Returns the number of a copy of `r` that has no place yet.
  uint32_t createRecord(DebugRecord r);
  void moveRecordsUp(OpId op);
  void eraseRecords(RecordList &list);
  void linkToValue(uint32_t record);
  void salvageRecords(OpId op);
  void remove(OpId op);
  BlockId splitPreds(BlockId b, const Vec<bool> &is_moved);

  // Reads the next element before the loop body runs, which may erase or move
  // the current one.
  class OpRange {
    const Func &f;
    OpId i, next;
    bool only_phis;

    void settle() {
      if (i != OpId::None && only_phis && f[i].opc != Opcode::Phi)
        i = OpId::None;
      if (i != OpId::None)
        next = f[i].next;
    }

  public:
    OpRange(const Func &f, OpId first, bool only_phis) : f(f), i(first), next(OpId::None), only_phis(only_phis) {
      settle();
    }
    OpRange begin() const { return *this; }
    std::default_sentinel_t end() const { return {}; }
    bool operator==(std::default_sentinel_t) const { return i == OpId::None; }
    OpId operator*() const { return i; }
    void operator++() {
      i = next;
      settle();
    }
  };

  // The same for uses: the loop body may set the current operand.
  class UseRange {
    const Func &f;
    uint32_t slot, next;

  public:
    UseRange(const Func &f, uint32_t slot) : f(f), slot(slot), next(f.use_pool[slot].next) {}
    UseRange begin() const { return *this; }
    std::default_sentinel_t end() const { return {}; }
    bool operator==(std::default_sentinel_t) const { return !slot; }
    UseRef operator*() const {
      OpId user = f.use_pool[slot].user;
      return {user, slot - f[user].operands};
    }
    void operator++() {
      slot = next;
      next = f.use_pool[slot].next;
    }
  };

public:
  Vec<Attachment, OpId> attachments;
  // Attachment::loc of these is their index + first_inlined_loc.
  Vec<InlinedLoc> inlined_locs;
  // Locations of the calls that were inlined.
  Vec<uint32_t> inlined_calls;
  static constexpr uint32_t first_inlined_loc = 1u << 31;
  // The functions that it called before any pass; see calleeOf().
  Vec<uint32_t> imported_callees;
  void addImportedCallee(uint32_t callee) { imported_callees.push(*arena, callee); }
  // The functions that it passed to calls before any pass.
  Vec<uint32_t> imported_arguments;
  void addImportedArgument(uint32_t function) { imported_arguments.push(*arena, function); }
  uint32_t addInlinedCall(uint32_t loc) { return inlined_calls.push(*arena, loc); }
  uint32_t addInlinedLoc(InlinedLoc l) { return first_inlined_loc + inlined_locs.push(*arena, l); }
  InlinedLoc getInlinedLoc(uint32_t loc) const {
    return loc < first_inlined_loc ? InlinedLoc{loc, ~0u} : inlined_locs[loc - first_inlined_loc];
  }
  // Returns the location of code that replaces code at `a` and at `b`: in the innermost call that both were inlined
  // with, or in the function itself. Returns 0 if `a` or `b` is 0.
  uint32_t mergeLocs(uint32_t a, uint32_t b);
  // Returns the same location without adding it to inlined_locs. Neither `a` nor `b` may be 0.
  InlinedLoc mergeLoc(InlinedLoc a, uint32_t b) const;
  uint32_t num_args = 0;
  // The type of an op without a result.
  static constexpr TypeId void_type = lamvil::void_type;
  // In ModuleInfo::functions.
  uint32_t index = ~0u;
  // Memory may be at address 0.
  bool is_null_valid = false;

  Func() = default;
  Func(Func &&) = default;
  ~Func() { release(); }
  // Frees the memory.
  void release() {
    if (arena)
      forEachPool(*this, [&](auto &pool) { pool.release(*arena); });
  }
  // For what the function allocates from now on; it needs one. The caller works
  // on it alone.
  void setArena(Arena &new_arena) {
    arena = &new_arena;
    if (operand_pool.empty())
      extendOperands(1);
  }
  // Not for a const function: that may belong to another thread.
  Temp &temp() { return arena->temp; }
  void clear();
  size_t bytes() const;

  uint32_t numOps() const { return op_pool.size(); }
  uint32_t numAllocas() const { return live_allocas; }
  Op &operator[](OpId op) { return op_pool[op]; }
  const Op &operator[](OpId op) const { return op_pool[op]; }
  // Also of an op that was erased.
  OperandRange operands(OpId op) const { return operand_pool.slice(op_pool[op].operands, op_pool[op].operand_count); }
  OpId operand(OpId op, uint32_t i) const { return operands(op)[i]; }
  // Constants keep no list.
  UseRange uses(OpId v) const { return {*this, op_pool[v].first_use}; }
  bool hasUses(OpId v) const { return op_pool[v].first_use; }
  bool hasOneUse(OpId v) const { return hasUses(v) && !use_pool[op_pool[v].first_use].next; }
  UseRef firstUse(OpId v) const { return *uses(v).begin(); }
  // Whether the list of uses is intact and has `count` elements.
  bool checkUses(OpId v, uint32_t count) const;

  uint32_t numBlocks() const { return blocks.size(); }
  // Without the erased ones.
  uint32_t numLiveBlocks() const { return blocks.size() - num_erased_blocks; }
  BlockId addBlock() { return blocks.push(*arena, {}); }
  // None in an erased block.
  OpId first(BlockId b) const { return blocks[b].first; }
  OpId last(BlockId b) const { return blocks[b].last; }
  OpId next(OpId op) const { return op_pool[op].next; }
  OpId prev(OpId op) const { return op_pool[op].prev; }
  OpRange ops(BlockId b) const { return {*this, blocks[b].first, false}; }
  OpRange phis(BlockId b) const { return {*this, blocks[b].first, true}; }
  uint32_t numPreds(BlockId b) const { return blocks[b].num_preds; }
  uint32_t numSuccs(BlockId b) const { return blocks[b].num_succs; }
  // Operand n of a phi is the value from predecessor n. A block that reaches
  // this one by several edges is there once for each.
  BlockRange preds(BlockId b) const { return block_pool.slice(blocks[b].preds, blocks[b].num_preds); }
  // CondBr: true, false. Switch: default, then the cases, which are operands
  // 1 and up. Invoke: normal, unwind.
  BlockRange succs(BlockId b) const { return block_pool.slice(blocks[b].succs, blocks[b].num_succs); }
  // Which predecessor of successor `i` of `b` this edge is.
  uint32_t predIndex(BlockId b, uint32_t i) const {
    assert(i < blocks[b].num_succs);
    return edge_pool[blocks[b].succs + i];
  }
  Edge predEdge(BlockId b, uint32_t i) const { return {preds(b)[i], edge_pool[blocks[b].preds + i]}; }

  // Creates an op outside of any block.
  OpId create(Opcode opc, TypeId type, unsigned flags, std::span<const OpId> operands, uint32_t extra = 0);
  // Its operands must be set by initOperand.
  OpId createPhi(TypeId type, unsigned flags, uint32_t num_preds);
  // The same, before the op `before`.
  OpId insertPhi(OpId before, TypeId type, unsigned flags, uint32_t num_preds, uint32_t loc = 0) {
    OpId phi = createPhi(type, flags, num_preds);
    attachments[phi].loc = loc;
    insertBefore(before, phi);
    return phi;
  }
  void initOperand(OpId op, uint32_t i, OpId v) { addUse(op_pool[op].operands + i, op, v); }
  void setOperand(OpId op, uint32_t i, OpId v) {
    removeUse(op_pool[op].operands + i);
    addUse(op_pool[op].operands + i, op, v);
  }
  void replaceAllUses(OpId old, OpId new_op);
  // Turns `op` into another op with the same type, place and users.
  void change(OpId op, Opcode opc, unsigned flags, std::span<const OpId> operands, uint32_t extra);
  void append(BlockId b, OpId op);
  void insertBefore(OpId pos, OpId op);
  // Inserts a new op, which gets the location of `before`.
  OpId insert(OpId before, Opcode opc, TypeId type, unsigned flags, std::initializer_list<OpId> operands,
              uint32_t extra = 0);
  // `b` has no terminator. Returns the Br, which has no successor yet.
  OpId appendBr(BlockId b, uint32_t loc);
  // The same with the successor `to`.
  OpId appendBr(BlockId b, uint32_t loc, BlockId to) {
    setSuccs(b, {to});
    return appendBr(b, loc);
  }
  void moveBefore(OpId pos, OpId op) {
    unlink(op);
    insertBefore(pos, op);
  }
  // Removes an op that has no uses, or only uses that will be erased too.
  void erase(OpId op);
  // Erases the removable ops without uses.
  void removeDead(const ModuleInfo &m);

  // The successors get to know of these edges by linkPreds() or the functions
  // below.
  void setSuccs(BlockId b, std::span<const BlockId> succs);
  void setSuccs(BlockId b, std::initializer_list<BlockId> succs) {
    setSuccs(b, std::span(succs.begin(), succs.size()));
  }
  // Sets the predecessors of all blocks, in the order of their numbers.
  void linkPreds();
  // Reorders what linkPreds() made. Returns false if `order` has other blocks.
  bool orderPreds(BlockId b, BlockRange order);

  // These lead the edges to `b`. The block where one went before still has it,
  // until the caller calls removePred() there or erases that block.
  // Before `b` has phis. An edge from None is one that setPred() sets later.
  void setPreds(BlockId b, std::span<const Edge> preds);
  void setPreds(BlockId b, std::initializer_list<Edge> preds) { setPreds(b, std::span(preds.begin(), preds.size())); }
  void setPred(BlockId b, uint32_t i, Edge e) {
    uint32_t to = blocks[b].preds + i;
    block_pool[to] = e.block;
    edge_pool[to] = e.index;
    if (e.block == BlockId::None)
      return;
    uint32_t from = blocks[e.block].succs + e.index;
    block_pool[from] = b;
    edge_pool[from] = i;
  }
  // Adds predecessor `e` with the phi operands of entry `like`.
  void addPred(BlockId b, Edge e, uint32_t like);
  // The same, but `e` has `get_value` of them.
  template <class Fn> void addPred(BlockId b, Edge e, uint32_t like, Fn get_value) {
    addPred(b, e, like);
    for (OpId op : phis(b))
      setOperand(op, numPreds(b) - 1, get_value(operand(op, like)));
  }
  bool isPhiOf(OpId v, BlockId b) const { return op_pool[v].opc == Opcode::Phi && op_pool[v].block == b; }
  // What `v` is on the edge from predecessor `i` of `b`, if `b` computes it only
  // by a phi.
  OpId valueFrom(OpId v, BlockId b, uint32_t i) const { return isPhiOf(v, b) ? operand(v, i) : v; }

  // Removes predecessor `i` and the operand of each phi. The last one takes its
  // place. The caller removes the successor or leads it elsewhere.
  void removePred(BlockId b, uint32_t i);
  // Replaces entry `i` of the predecessors of `b` by those of the empty
  // block that it names, which may have phis.
  void bypassPred(BlockId b, uint32_t i);

  // Makes successors `kept`, at most two, the only ones, in this order.
  void keepSuccs(BlockId b, std::span<const uint32_t> kept);
  // Removes case `i` of the switch that ends `b`.
  void removeCase(BlockId b, uint32_t i);
  // Gives the predecessors i of `b` with is_moved(i) to a new block that
  // branches to `b`.
  template <class Fn> BlockId splitPreds(BlockId b, Fn is_moved) {
    Vec<bool> moved;
    for (uint32_t i = 0; i != numPreds(b); ++i)
      moved.push(temp(), is_moved(i));
    return splitPreds(b, moved);
  }
  // Moves the debug records before `op`, `op` and all that follows it to a new
  // block, which gets the successors but no predecessor.
  BlockId splitBlock(OpId op);
  // Replaces the branch at the end of `b` by its successor, which has no other
  // predecessor and no phis.
  void mergeSuccessor(BlockId b);
  // Erases the ops of `b` and forgets its edges.
  void eraseBlock(BlockId b);

  // `bits`: the value; ConstSplat: that of each element; ConstSymbol: symbol << 32 | offset; ConstOpaque:
  // symbol << 32.
  OpId getConst(Opcode opc, TypeId type, uint64_t bits, unsigned flags = 0);
  uint64_t constBits(OpId op) const {
    assert(isConstant(op_pool[op].opc));
    return uint64_t(op_pool[op].extra) << 32 | op_pool[op].operands;
  }
  int32_t symbolOffset(OpId op) const {
    assert(op_pool[op].opc == Opcode::ConstSymbol);
    return op_pool[op].operands;
  }
  // The bytes that can be loaded from an Arg.
  uint32_t dereferenceable(OpId op) const {
    assert(op_pool[op].opc == Opcode::Arg);
    return op_pool[op].operands;
  }
  void setDereferenceable(OpId op, uint32_t size) {
    assert(op_pool[op].opc == Opcode::Arg);
    op_pool[op].operands = size;
  }
  // Places of debug records: after an op, or at the start of a block if the op
  // is None or a phi.
  bool hasRecords() const { return !records.empty(); }
  std::span<const DebugRecord> allRecords() const { return {records.begin(), records.size()}; }
  // Adds an instance and returns its index.
  uint32_t addInstance(VariableInstance i) { return instances.push(*arena, i); }
  const VariableInstance &instance(uint32_t i) const { return instances[i]; }
  uint32_t numInstances() const { return instances.size(); }
  // Adds `r` as the last record of a place and returns its number.
  uint32_t addRecord(const DebugRecord &r, OpId after, BlockId b);
  // Adds `r` as the first record of a place.
  void prependRecord(const DebugRecord &r, OpId after, BlockId b);
  // Returns the number of the last record before the end of `b` that overlaps the fragment of `r`. The search follows
  // single predecessors; ~0u if it finds none, for example because a block with several predecessors comes first.
  uint32_t findRecordAtEnd(const DebugRecord &r, BlockId b) const;
  // Returns whether `r` holds at the end of each predecessor of `b`. If r.value is a phi of `b`, each predecessor needs
  // the incoming value.
  bool holdsBefore(const DebugRecord &r, BlockId b) const;
  // To be called before edges to `from` are redirected to `to`. Each variable that has a record in `from`, but none at
  // the start of `to`, gets one there. Its value is None unless the same constant, argument, alloca or phi of `to`
  // holds on all incoming edges. `is_erased`: `from` is about to be erased.
  void forgetRecords(BlockId from, BlockId to, bool is_erased = true);
  // Erases the records of each variable that has no record with a value, or that is of an inlined call without code.
  void eraseUnknownVariables(Temp &temp);
  // Moves the records at the start of a block behind `op`, its first op that is not a phi, as they may refer to `op`.
  void moveRecordsBehind(OpId op);
  // Adds `r` directly behind record `i`.
  void insertRecord(const DebugRecord &r, uint32_t i);
  // A list for forEachRecord and copyRecords; it stays valid if the op is moved
  // or erased.
  uint32_t recordsAfter(OpId op) const {
    return uint32_t(op) < records_after_op.size() ? records_after_op[op].first : ~0u;
  }
  uint32_t recordsAt(BlockId b) const {
    return uint32_t(b) < records_at_start.size() ? records_at_start[b].first : ~0u;
  }
  template <class Fn> void forEachRecord(uint32_t list, Fn fn) const {
    for (uint32_t r = list; r != ~0u; r = record_links[r].next_in_place)
      if (!records[r].is_erased)
        fn(records[r]);
  }
  // `get_copy` returns the copy of a value.
  template <class Fn, class InstanceFn = std::identity>
  void copyRecords(const Func &from, uint32_t list, OpId after, BlockId b, Fn get_copy, InstanceFn get_instance = {}) {
    RecordList copies;
    for (uint32_t i = list; i != ~0u; i = from.record_links[i].next_in_place) {
      DebugRecord r = from.records[i];
      if (r.is_erased)
        continue;
      if (r.value != OpId::None)
        r.value = get_copy(r.value);
      r.instance = get_instance(r.instance);
      const uint32_t copy = createRecord(r);
      (copies.first == ~0u ? copies.first : record_links[copies.last].next_in_place) = copy;
      copies.last = copy;
    }
    if (copies.first != ~0u)
      appendRecords(copies, after, b);
  }
  // Sets the entry of each record to its block.
  void findRecordBlocks(Temp &temp, Vec<BlockId> &block_of) const;
  DebugRecord &record(uint32_t i) { return records[i]; }
  // Calls `fn` with the number of each record of `v`, also of erased ones. `fn` may add records.
  template <class Fn> void forEachRecordOf(OpId v, Fn fn) const {
    if (uint32_t(v) < records_of_value.size())
      for (uint32_t r = records_of_value[v]; r != ~0u; r = record_links[r].next_of_value)
        fn(r);
  }
  // Gives the records of `v` the value that `get_value` returns for their
  // number.
  template <class Fn> void changeRecordsOf(OpId v, Fn get_value) {
    if (uint32_t(v) >= records_of_value.size())
      return;
    uint32_t next, first = std::exchange(records_of_value[v], ~0u);
    for (uint32_t r = first; r != ~0u; r = next) {
      next = record_links[r].next_of_value;
      records[r].value = get_value(r);
      linkToValue(r);
    }
  }
  // `to` has the value of `from` in its low bits.
  void moveRecords(OpId from, OpId to);
  // Removes the records of the slot `v` that say where a variable is, and
  // appends them to `taken`.
  void takeAddressRecords(OpId v, Vec<DebugRecord> &taken);

  // Calls `fn` with each member that a copy in a file needs.
  template <class Fn> void forEachMember(Fn &fn) {
    forEachPool(*this, [&](auto &pool) { fn(pool); });
    fn(num_erased_blocks), fn(live_allocas), fn(num_consts), fn(num_checked), fn(num_args), fn(index),
        fn(is_null_valid);
  }

  // The words of an ExtractValue, InsertValue or ShuffleVector: extra is what
  // addWords() returned, flags their number.
  std::span<const uint32_t> words(OpId op) const { return word_pool.slice(op_pool[op].extra, op_pool[op].flags); }
  uint32_t addWords(std::span<const uint32_t> w);
};

struct WalkFrame {
  BlockId b;
  uint32_t next_succ;
};
// enter(b, parent) returns whether b is new; leave(b) follows its successors.
// `stack` has as many elements as `f` has blocks.
template <class EnterFn, class LeaveFn>
void walkDepthFirst(const Func &f, WalkFrame *stack, EnterFn enter, LeaveFn leave) {
  uint32_t depth = 0;
  enter(BlockId(0), BlockId(0));
  stack[depth++] = {BlockId(0), 0};
  while (depth) {
    WalkFrame &top = stack[depth - 1];
    std::span<const BlockId> succs = f.succs(top.b);
    if (top.next_succ == succs.size()) {
      leave(top.b);
      --depth;
      continue;
    }
    BlockId s = succs[top.next_succ++];
    if (enter(s, top.b))
      stack[depth++] = {s, 0};
  }
}

// The blocks that the entry reaches.
void computeRPO(const Func &f, Temp &temp, Vec<BlockId> &rpo);

// Empties the blocks that the entry does not reach.
void removeUnreachable(Func &f, const Vec<BlockId> &rpo);

OpId firstNonPhi(const Func &f, BlockId b);
inline bool isAccess(const Op &def) { return def.opc == Opcode::Load || def.opc == Opcode::Store; }
// `op` is a load or store.
inline OpId pointerOf(const Func &f, OpId op) { return f.operand(op, f[op].opc == Opcode::Store); }
inline TypeId accessedType(const Func &f, OpId op) {
  return f[op].opc == Opcode::Store ? f[f.operand(op, 0)].type : f[op].type;
}
// Whether the op after `def` may not run although `def` does.
inline bool mayStop(const ModuleInfo &m, const Op &def) {
  if (isCall(def.opc))
    return m.calls[def.extra].mayStop(def.opc == Opcode::Invoke);
  return isAccess(def) && (def.flags & Volatile);
}
// The block that must provide the value: for a phi, the predecessor.
inline BlockId blockOfUse(const Func &f, UseRef u) {
  BlockId b = f[u.user].block;
  return f[u.user].opc == Opcode::Phi ? f.preds(b)[u.n] : b;
}

// Predicates of ICmp in LLVM's order.
enum class Pred : uint8_t { EQ, NE, UGT, UGE, ULT, ULE, SGT, SGE, SLT, SLE };
// Predicates of FCmp in LLVM's order.
enum FPred : unsigned { FFalse, OEQ, OGT, OGE, OLT, OLE, ONE, ORD, UNO, UEQ, UGT, UGE, ULT, ULE, UNE, FTrue };

inline Pred getPred(const Op &def) { return Pred(def.flags >> PredShift); }
inline unsigned predFlags(Pred p) { return unsigned(p) << PredShift; }
constexpr bool isSigned(Pred p) { return p >= Pred::SGT; }
constexpr bool isEquality(Pred p) { return p <= Pred::NE; }
constexpr Pred toUnsigned(Pred p) { return isSigned(p) ? Pred(int(p) - int(Pred::SGT) + int(Pred::UGT)) : p; }
// The orders come in fours, >, >=, <, <=, from UGT = 2 and from SGT = 6 on.
constexpr Pred invertPred(Pred p) { return isEquality(p) ? Pred(int(p) ^ 1) : Pred((int(p) - 2 ^ 3) + 2); }
// The predicate for exchanged operands.
constexpr Pred swapPred(Pred p) { return isEquality(p) ? p : Pred((int(p) - 2 ^ 2) + 2); }
// > for >=, < for <=, and the reverse.
constexpr Pred flipStrictness(Pred p) { return Pred((int(p) - 2 ^ 1) + 2); }
static_assert(invertPred(Pred::UGT) == Pred::ULE && invertPred(Pred::SGE) == Pred::SLT);
static_assert(swapPred(Pred::UGE) == Pred::ULE && swapPred(Pred::SLT) == Pred::SGT);
static_assert(flipStrictness(Pred::ULE) == Pred::ULT && flipStrictness(Pred::SGT) == Pred::SGE);

// A minimum or maximum of x and y is x if x `pred` y.
constexpr Pred predOf(Opcode min_max) {
  constexpr Pred preds[] = {Pred::SLT, Pred::SGT, Pred::ULT, Pred::UGT};
  return preds[int(min_max) - int(Opcode::SMin)];
}

// Slots with a larger one are at higher addresses. As overflows go up, arrays are above others that may overflow.
inline uint8_t rankOfSlot(const Op &alloca) {
  if (alloca.flags & AtTop)
    return 3;
  return !(alloca.flags & MayOverflow) ? 0 : alloca.flags & HasArray ? 2 : 1;
}

// Lets the uses of `v` that `is_moved` accepts read it through a phi in `b`, which
// has one predecessor.
template <class Fn> void readThroughPhi(Func &f, OpId v, BlockId b, Fn is_moved) {
  OpId phi = OpId::None;
  for (UseRef u : f.uses(v)) {
    if (!is_moved(u))
      continue;
    if (phi == OpId::None)
      phi = f.insertPhi(f.first(b), f[v].type, f[v].opc == Opcode::Phi ? f[v].flags : 0, 1, f.attachments[v].loc);
    f.setOperand(u.user, u.n, phi);
  }
  if (phi != OpId::None)
    f.initOperand(phi, 0, v);
}

// The number of the function that `call`, a Call or Invoke, runs, or ~0u if that
// is not known.
uint32_t calleeOf(const Func &f, const ModuleInfo &m, OpId call);
// Replaces SMin, SMax, UMin and UMax by a comparison and a select, as LLVM has no such instructions.
// `only_vectors`: leaves integers, for a code generator that lowers vectors first.
void expandMinMax(Func &f, ModuleInfo &m, bool only_vectors = false);

// Whether `i` can be deleted if its result has no uses.
bool isRemovable(const ModuleInfo &m, const Op &def);

// Whether `op` accesses no memory and may run where it did not before.
bool isSpeculatable(const Func &f, const ModuleInfo &m, OpId op);

// The successor that `t`, a CondBr or Switch, takes if its condition is the
// constant `cond`.
uint32_t takenSucc(const Func &f, OpId t, OpId cond);

// Erases `op`, and its operands that this leaves without uses.
void eraseWithOperands(Func &f, const ModuleInfo &m, OpId op);

std::string print(const Func &f);
// Describes the first problem; empty if there is none.
std::string verify(const Func &f, const ModuleInfo &m);
} // namespace lamvil
