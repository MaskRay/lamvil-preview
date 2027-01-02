//===- PrintLLVM.cpp - A module as text of LLVM IR ------------------------===//
#include "IR/PrintLLVM.h"
#include "Support/TreeMap.h"
#include "Support/X86Features.h"
#include <algorithm>
#include <bit>
#include <cstring>

namespace lamvil {
static const char *getLLVMName(CallConv convention) {
  return convention == CallConv::PreserveNone ? "preserve_nonecc " : convention == CallConv::MS ? "win64cc " : "";
}

static const char *getLLVMName(Intrinsic k) {
  switch (k) {
#define INTRINSIC(Name, LLVMName)                                                                                      \
  case Intrinsic::Name:                                                                                                \
    return #LLVMName;
#include "IR/Intrinsics.def"
  default:
    return "";
  }
}

namespace {
class Printer {
  const ModuleInfo &m;
  std::string s;
  // Of intrinsics and undefined functions, by name.
  TreeMap<std::string, std::string> declarations;
  // `is_repeated`: an earlier symbol has the same name, as with two static variables of one function.
  std::vector<bool> is_defined, is_repeated;

  std::string str(TypeId t) const;
  std::string symbolName(uint32_t n) const;
  std::string address(uint32_t symbol, int64_t offset) const;
  std::string data(const uint8_t *bytes, uint64_t size, uint32_t first_reloc, uint32_t num_relocs,
                   std::string &type) const;
  std::string number(uint64_t v, TypeId t) const;
  std::string value(const Func &f, OpId op) const;
  std::string typed(const Func &f, OpId op) const { return str(f[op].type) + " " + value(f, op); }
  std::string attributes(const ABIInfo &abi, uint32_t i) const;
  std::string linkage(const SymbolInfo &sym, bool is_definition) const;
  void printTable(uint32_t symbol);
  void printVariable(const Definition &d);
  void printFunction(const Definition &d, const Func &f);
  void printOp(const Func &f, OpId op);
  void printCall(const Func &f, OpId op);
  void printAtomic(const Func &f, OpId op, const CallInfo &info);
  std::string intrinsicName(const Func &f, OpId op, Intrinsic k) const;

public:
  Printer(const ModuleInfo &m) : m(m), is_defined(m.symbols.size()), is_repeated(m.symbols.size()) {
    TreeMap<std::string_view, uint32_t> first;
    for (uint32_t i = 0; i != m.symbols.size(); ++i)
      is_repeated[i] = !m.symbols[i].name.empty() && !first.try_emplace(m.symbols[i].name, i).second;
  }
  std::string run(const std::vector<Func> &functions, const OwnedVec<bool> &is_dead);
};
} // namespace

std::string Printer::str(TypeId id) const {
  const TypeInfo &t = m.types[id];
  switch (t.kind) {
  case TypeKind::Void:
    return "void";
  case TypeKind::Int:
    return "i" + std::to_string(t.bits);
  case TypeKind::Float:
    return t.bits == 32 ? "float" : "double";
  case TypeKind::Ptr:
    return "ptr";
  case TypeKind::Vector:
    return "<" + std::to_string(t.size / m.types[t.element].size) + " x " + str(t.element) + ">";
  case TypeKind::Struct: {
    std::string r = "{ ";
    for (uint32_t i = 0; i != t.num_fields; ++i)
      r += (i ? ", " : "") + str(m.fields[t.first_field + i].type);
    return r + " }";
  }
  case TypeKind::Bytes:
    return "[" + std::to_string(t.size) + " x i8]";
  case TypeKind::WideInt:
    return "i" + std::to_string(t.num_fields);
  case TypeKind::X87:
    return "x86_fp80";
  case TypeKind::Array:
    return "[" + std::to_string(t.num_fields) + " x " + str(t.element) + "]";
  case TypeKind::Other:
    if (t.bits)
      return "<" + std::to_string(t.bits) + " x i1>";
    return "opaque";
  }
}

static std::string hex(uint64_t v, unsigned digits) {
  char buffer[24];
  snprintf(buffer, sizeof(buffer), "%0*llX", int(digits), static_cast<unsigned long long>(v));
  return buffer;
}

static std::string quote(std::string_view name) {
  std::string r = "\"";
  for (char ch : name)
    if (ch < ' ' || ch == '"' || ch == '\\' || ch > '~')
      r += '\\' + hex(uint8_t(ch), 2);
    else
      r += ch;
  return r + '"';
}

std::string Printer::symbolName(uint32_t n) const {
  std::string name(m.symbols[n].name);
  if (name.empty())
    return "@.constant." + std::to_string(n);
  if (is_repeated[n])
    name += "." + std::to_string(n);
  bool is_plain = !(name[0] >= '0' && name[0] <= '9') && std::all_of(name.begin(), name.end(), [](char ch) {
    return (ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch == '_' || ch == '.' ||
           ch == '$' || ch == '-';
  });
  return is_plain ? "@" + name : "@" + quote(name);
}

std::string Printer::address(uint32_t symbol, int64_t offset) const {
  if (!offset)
    return symbolName(symbol);
  return "getelementptr (i8, ptr " + symbolName(symbol) + ", i64 " + std::to_string(offset) + ")";
}

// Sets `type` and returns the value.
std::string Printer::data(const uint8_t *bytes, uint64_t size, uint32_t first_reloc, uint32_t num_relocs,
                          std::string &type) const {
  std::string v;
  auto add = [&](const std::string &t, const std::string &x) {
    type += (type.empty() ? "" : ", ") + t;
    v += (v.empty() ? "" : ", ") + t + " " + x;
  };
  auto add_bytes = [&](uint64_t begin, uint64_t end) {
    if (begin == end)
      return;
    std::string text = "c\"";
    for (uint64_t i = begin; i != end; ++i)
      text += '\\' + hex(bytes[i], 2);
    add("[" + std::to_string(end - begin) + " x i8]", text + '"');
  };
  uint64_t at = 0;
  for (const DataReloc &r : m.data_relocs.slice(first_reloc, num_relocs)) {
    add_bytes(at, r.offset);
    add("ptr", address(r.symbol, r.addend));
    at = r.offset + 8;
  }
  add_bytes(at, size);
  type = "<{ " + type + " }>";
  return "<{ " + v + " }>";
}

// An integer or floating-point number.
std::string Printer::number(uint64_t v, TypeId t) const {
  const TypeInfo &type = m.types[t];
  if (type.kind == TypeKind::Int)
    return std::to_string(type.bits == 1 ? int64_t(v) : signExtend(v, type.bits));
  if (type.kind == TypeKind::Ptr)
    return "inttoptr (i64 " + std::to_string(int64_t(v)) + " to ptr)";
  if (type.bits == 32)
    v = std::bit_cast<uint64_t>(double(std::bit_cast<float>(uint32_t(v))));
  return "0x" + hex(v, 16);
}

std::string Printer::value(const Func &f, OpId op) const {
  const Op &def = f[op];
  switch (def.opc) {
  case Opcode::ConstInt:
  case Opcode::ConstFP:
    return number(f.constBits(op), def.type);
  case Opcode::ConstNull:
    return m.types[def.type].kind == TypeKind::Ptr ? "null" : "zeroinitializer";
  case Opcode::ConstSplat:
    return "splat (" + str(m.types[def.type].element) + " " + number(f.constBits(op), m.types[def.type].element) + ")";
  case Opcode::ConstPoison:
    return "poison";
  case Opcode::ConstSymbol:
    return address(f.constBits(op) >> 32, f.symbolOffset(op));
  case Opcode::ConstOpaque: {
    const SymbolInfo &s = m.symbols[f.constBits(op) >> 32];
    const uint8_t *bytes = s.data;
    if (m.types[def.type].kind == TypeKind::Array) {
      std::string r;
      for (const DataReloc &reloc : m.data_relocs.slice(s.first_reloc, s.num_relocs))
        r += (r.empty() ? "ptr " : ", ptr ") + address(reloc.symbol, reloc.addend);
      return r.empty() ? "zeroinitializer" : "[" + r + "]";
    }
    assert(bytes && "an opaque constant without a value");
    uint64_t low, high = 0;
    bool is_x87 = m.types[def.type].kind == TypeKind::X87;
    memcpy(&low, bytes, 8);
    memcpy(&high, bytes + 8, is_x87 ? 2 : 8);
    return is_x87 ? "0xK" + hex(high, 4) + hex(low, 16) : "u0x" + hex(high, 16) + hex(low, 16);
  }
  default:
    return "%v" + std::to_string(uint32_t(op));
  }
}

// Of parameter `i`, with a space before.
std::string Printer::attributes(const ABIInfo &abi, uint32_t i) const {
  if (i >= abi.num_params)
    return "";
  const ParamInfo &p = m.params[abi.first_param + i];
  std::string r = p.extension == Extension::Sign ? " signext" : p.extension == Extension::Zero ? " zeroext" : "";
  if (p.is_sret)
    r += " sret(i8)";
  if (p.is_byval)
    r += " byval([" + std::to_string(p.size) + " x i8]) align " + std::to_string(1 << p.align);
  return r;
}

// What the body of a function knows about an argument.
static std::string argumentFlags(const Func &f, OpId arg) {
  const unsigned flags = f[arg].flags;
  std::string r = flags & NoAlias ? " noalias" : "";
  if (const uint32_t size = flags & ByVal ? 0 : f.dereferenceable(arg))
    r += " align " + std::to_string(1ull << (flags & AlignMask)) + " dereferenceable(" + std::to_string(size) + ")";
  return r;
}

std::string Printer::linkage(const SymbolInfo &sym, bool is_definition) const {
  std::string r;
  switch (sym.linkage) {
  case Linkage::UndefinedWeak:
    r = "extern_weak ";
    break;
  case Linkage::Weak:
    r = "weak ";
    break;
  case Linkage::Common:
    r = "common ";
    break;
  case Linkage::Internal:
    r = "internal ";
    break;
  case Linkage::Private:
    r = "private ";
    break;
  default:
    r = is_definition ? "" : "external ";
  }
  if (sym.is_dso_local && sym.linkage < Linkage::Internal)
    r += "dso_local ";
  if (sym.visibility != Visibility::Default)
    r += sym.visibility == Visibility::Hidden ? "hidden " : "protected ";
  return r;
}

static std::string threadLocal(TLSModel t) {
  return t == TLSModel::None          ? ""
         : t == TLSModel::LocalExec   ? "thread_local(localexec) "
         : t == TLSModel::InitialExec ? "thread_local(initialexec) "
                                      : "thread_local ";
}

void Printer::printTable(uint32_t symbol) {
  const SymbolInfo &sym = m.symbols[symbol];
  const std::string name = symbolName(symbol);
  s += name + " = private unnamed_addr constant [" + std::to_string(sym.num_addresses) + " x i32] [";
  for (uint32_t i = 0; i != sym.num_addresses; ++i) {
    const auto &a = m.relative_addresses[sym.first_address + i];
    s += i ? ", i32 " : "i32 ";
    s += a.symbol == ~0u ? "0"
                         : "trunc (i64 sub (i64 ptrtoint (ptr " + address(a.symbol, a.offset) +
                               " to i64), i64 ptrtoint (ptr " + name + " to i64)) to i32)";
  }
  s += "], align 4\n";
}

void Printer::printVariable(const Definition &d) {
  const SymbolInfo &sym = m.symbols[d.symbol];
  s += symbolName(d.symbol) + " = " + linkage(sym, true) + threadLocal(sym.tls);
  if (d.kind == Definition::Alias) {
    const DataReloc &r = m.data_relocs[d.first_reloc];
    s += "alias i8, ptr " + address(r.symbol, r.addend) + '\n';
    return;
  }
  s += d.is_mergeable ? "unnamed_addr " : "";
  s += d.is_constant ? "constant " : "global ";
  if (d.data || d.num_relocs) {
    std::string type, v = data(d.data, d.size, d.first_reloc, d.num_relocs, type);
    s += type + " " + v;
  } else {
    s += "[" + std::to_string(d.size) + " x i8] zeroinitializer";
  }
  if (!d.section.empty())
    s += ", section " + quote(d.section);
  s += ", align " + std::to_string(1ull << d.align) + '\n';
}

std::string Printer::intrinsicName(const Func &f, OpId op, Intrinsic k) const {
  std::string name = getLLVMName(k);
  if (k == Intrinsic::VaStart || k == Intrinsic::VaCopy || k == Intrinsic::VaEnd)
    name.insert(2, "_");
  for (char &ch : name)
    if (ch == '_' && !name.starts_with("va_"))
      ch = '.';
  auto suffix = [&](TypeId t) {
    std::string count;
    if (const TypeInfo &type = m.types[t]; type.kind == TypeKind::Vector)
      count = "v" + std::to_string(type.size / m.types[type.element].size), t = type.element;
    const TypeInfo &type = m.types[t];
    return count + (type.kind == TypeKind::Ptr     ? "p0"
                    : type.kind == TypeKind::X87   ? "f80"
                    : type.kind == TypeKind::Float ? "f" + std::to_string(type.bits)
                                                   : str(t));
  };
  TypeId first = f[f.operand(op, 0)].type;
  switch (k) {
  case Intrinsic::Memcpy:
  case Intrinsic::Memmove:
    name += ".p0.p0.i64";
    break;
  case Intrinsic::Memset:
    name += ".p0.i64";
    break;
  case Intrinsic::Trap:
  case Intrinsic::DebugTrap:
  case Intrinsic::Pause:
  case Intrinsic::PMovMskB:
  case Intrinsic::MovMskPS:
  case Intrinsic::RcpPS:
  case Intrinsic::RSqrtPS:
  case Intrinsic::CvtPS2DQ:
  case Intrinsic::CvttPS2DQ:
  case Intrinsic::CvtPD2DQ:
  case Intrinsic::CvttPD2DQ:
  case Intrinsic::CvtPD2PS:
  case Intrinsic::MovMskPD:
#define INTRINSIC(Name, LLVMName)
#define X86_PACKED(Name, LLVMName, Commutes) case Intrinsic::Name:
#define X86_REGISTERS(Name, LLVMName) case Intrinsic::Name:
#define X86_VECTOR(Name, LLVMName, Inst, Opcode) case Intrinsic::Name:
#define X86_SCALAR(Name, LLVMName, Opcode) case Intrinsic::Name:
#define X86_TEST(Name, LLVMName, Condition) case Intrinsic::Name:
#include "IR/Intrinsics.def"
  case Intrinsic::ReturnAddress:
  case Intrinsic::Assume:
    break;
  case Intrinsic::CvtSS2SI:
  case Intrinsic::CvttSS2SI:
  case Intrinsic::CvtSD2SI:
  case Intrinsic::CvttSD2SI:
    if (m.types[f[op].type].bits == 64)
      name += "64";
    break;
  case Intrinsic::StackSave:
  case Intrinsic::ThreadPointer:
  case Intrinsic::StackGuard:
    name += ".p0";
    break;
  case Intrinsic::ObjectSize:
    name += ".i64.p0";
    break;
  case Intrinsic::VaStart:
  case Intrinsic::VaCopy:
  case Intrinsic::VaEnd:
  case Intrinsic::Prefetch:
  case Intrinsic::StackRestore:
  case Intrinsic::ThreadLocalAddress:
  case Intrinsic::IsFPClass:
  case Intrinsic::IsConstant:
  case Intrinsic::SAddOverflow:
  case Intrinsic::UAddOverflow:
  case Intrinsic::SSubOverflow:
  case Intrinsic::USubOverflow:
  case Intrinsic::SMulOverflow:
  case Intrinsic::UMulOverflow:
    name += "." + suffix(first);
    break;
  case Intrinsic::LRint:
  case Intrinsic::LLRint:
  case Intrinsic::LRound:
  case Intrinsic::LLRound:
    name += "." + suffix(f[op].type) + "." + suffix(first);
    break;
  default:
    name += "." + suffix(f[op].type);
  }
  return "llvm." + name;
}

static const char *getOrdering(const AtomicInfo &a) { return a.is_seq_cst ? "seq_cst" : "acq_rel"; }

void Printer::printAtomic(const Func &f, OpId op, const CallInfo &info) {
  const char *order = getOrdering(info.atomic);
  auto align = [&](TypeId t) { return ", align " + std::to_string(info.atomic.is_unaligned ? 1 : m.types[t].size); };
  switch (info.kind) {
  case Intrinsic::Fence:
    s += std::string("fence ") + order;
    return;
  case Intrinsic::AtomicLoad:
    s += "load atomic " + str(f[op].type) + ", " + typed(f, f.operand(op, 0)) +
         (info.atomic.is_seq_cst ? " seq_cst" : " acquire") + align(f[op].type);
    return;
  case Intrinsic::AtomicStore:
    s += "store atomic " + typed(f, f.operand(op, 0)) + ", " + typed(f, f.operand(op, 1)) +
         (info.atomic.is_seq_cst ? " seq_cst" : " release") + align(f[f.operand(op, 0)].type);
    return;
  case Intrinsic::AtomicRMW: {
    static constexpr const char *names[] = {"xchg", "add", "sub", "and",  "nand", "or",
                                            "xor",  "max", "min", "umax", "umin", "?"};
    s += std::string("atomicrmw ") + names[unsigned(info.atomic.op)] + " " + typed(f, f.operand(op, 0)) + ", " +
         typed(f, f.operand(op, 1)) + " " + order + align(f[op].type);
    return;
  }
  default:
    s += "cmpxchg " + typed(f, f.operand(op, 0)) + ", " + typed(f, f.operand(op, 1)) + ", " +
         typed(f, f.operand(op, 2)) + " seq_cst seq_cst" + align(f[f.operand(op, 1)].type);
  }
}

void Printer::printCall(const Func &f, OpId op) {
  const CallInfo &info = m.calls[f[op].extra];
  if (info.kind >= Intrinsic::AtomicLoad && info.kind <= Intrinsic::Fence)
    return printAtomic(f, op, info);
  OperandRange operands = f.operands(op);
  OpId callee = operands.back();
  operands = operands.first(operands.size() - 1);
  if (info.kind == Intrinsic::InlineAsm && info.assembly != ~0u) {
    // Right only without a text, as an operand of the text can have another number.
    const InlineAsm &a = m.assembly[info.assembly];
    std::vector<std::string> inputs(operands.size(), "r");
    std::string constraints, args;
    for (const InlineAsm::Operand &o : a.operands) {
      const bool is_float = o.kind == InlineAsm::Operand::Vector;
      const std::string in_register = o.kind == InlineAsm::Operand::Fixed ? "{" + o.name + "}" : is_float ? "x" : "r";
      if (o.result)
        constraints += "=" + in_register + ",";
      if (o.argument)
        inputs[o.argument] = o.kind == InlineAsm::Operand::Constant ? "i"
                             : o.result                             ? std::to_string(o.result - 1)
                                                                    : in_register;
    }
    for (size_t i = 0; i != operands.size(); ++i)
      if (i || f[operands[i]].opc != Opcode::ConstNull)
        constraints += inputs[i] + ",", args += (args.empty() ? "" : ", ") + typed(f, operands[i]);
    if (info.reads || info.writes)
      constraints += "~{memory}";
    else if (!constraints.empty())
      constraints.pop_back();
    s += "call " + str(f[op].type) + " asm " + (info.writes_hidden ? "sideeffect " : "") + "\"" + a.text + "\", \"" +
         constraints + "\"(" + args + ")";
    return;
  }
  const ABIInfo &abi = m.abis[info.abi];
  s += f[op].opc == Opcode::Invoke ? "invoke " : info.must_tail ? "musttail call " : "call ";
  s += getLLVMName(abi.convention);
  if (abi.result != Extension::None)
    s += abi.result == Extension::Sign ? "signext " : "zeroext ";
  s += str(f[op].type) + " ";
  std::string name = info.is_intrinsic ? "@" + intrinsicName(f, op, info.kind) : value(f, callee);
  if (abi.is_vararg)
    s += "(...) ";
  s += name + "(";
  std::string types;
  for (uint32_t i = 0; i != operands.size(); ++i) {
    s += (i ? ", " : "") + str(f[operands[i]].type) + attributes(abi, i) + " " + value(f, operands[i]);
    types += (i ? ", " : "") + str(f[operands[i]].type);
  }
  s += info.returns_twice ? ") returns_twice" : ")";
  s += info.no_cf_check ? " nocf_check" : "";
  if (info.is_intrinsic)
    declarations["@" + intrinsicName(f, op, info.kind)] = "declare " + str(f[op].type) + " " + name + "(" + types + ")";
}

void Printer::printOp(const Func &f, OpId op) {
  const Op &def = f[op];
  s += "  ";
  if (m.types[def.type].kind != TypeKind::Void)
    s += "%v" + std::to_string(uint32_t(op)) + " = ";
  auto operand = [&](uint32_t i) { return value(f, f.operand(op, i)); };
  auto typed_operand = [&](uint32_t i) { return typed(f, f.operand(op, i)); };
  auto label = [&](uint32_t i) { return "label %b" + std::to_string(uint32_t(f.succs(def.block)[i])); };
  auto align = [&] { return ", align " + std::to_string(1ull << (def.flags & AlignMask)); };
  std::string name = getName(def.opc);
  if (isBinary(def.opc)) {
    s += name + " ";
    if (def.opc >= Opcode::FAdd)
      s += (def.flags & FMFMask) == FMFMask ? "fast " : def.flags & Contract ? "contract " : "";
    else
      s += std::string(def.flags & NUW ? "nuw " : "") + (def.flags & NSW ? "nsw " : "") +
           (def.flags & Exact ? "exact " : "");
    s += typed_operand(0) + ", " + operand(1);
  } else if (isCast(def.opc)) {
    s += name + (def.opc == Opcode::Trunc && def.flags & NUW ? " nuw" : "") +
         (def.opc == Opcode::Trunc && def.flags & NSW ? " nsw" : "") + " " + typed_operand(0) + " to " + str(def.type);
  } else {
    switch (def.opc) {
    case Opcode::FNeg:
    case Opcode::Freeze:
      s += name + " " + typed_operand(0);
      break;
    case Opcode::ICmp: {
      static constexpr const char *preds[] = {"eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"};
      s += std::string("icmp ") + preds[def.flags >> PredShift] + " " + typed_operand(0) + ", " + operand(1);
      break;
    }
    case Opcode::FCmp: {
      static constexpr const char *preds[] = {"false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord",
                                              "uno",   "ueq", "ugt", "uge", "ult", "ule", "une", "true"};
      s += std::string("fcmp ") + preds[def.flags >> PredShift] + " " + typed_operand(0) + ", " + operand(1);
      break;
    }
    case Opcode::Select:
      s += "select " + typed_operand(0) + ", " + typed_operand(1) + ", " + typed_operand(2);
      break;
    case Opcode::GEP:
      s += std::string("getelementptr ") + (def.flags & InBounds ? "inbounds " : "") + "[" + std::to_string(def.extra) +
           " x i8], " + typed_operand(0) + ", " + typed_operand(1);
      break;
    case Opcode::ExtractValue:
    case Opcode::InsertValue:
      s += name + " " + typed_operand(0) + (def.opc == Opcode::InsertValue ? ", " + typed_operand(1) : "");
      for (uint32_t n : f.words(op))
        s += ", " + std::to_string(n);
      break;
    case Opcode::ShuffleVector: {
      std::string mask;
      for (uint32_t i : f.words(op))
        mask += (mask.empty() ? "" : ", ") + (i == ~0u ? "i32 poison" : "i32 " + std::to_string(i));
      // An unspecified element is poison in LLVM, and "and 0" would not make it 0.
      const std::string result = "%v" + std::to_string(uint32_t(op));
      const bool is_partial = std::ranges::find(f.words(op), ~0u) != f.words(op).end();
      if (is_partial)
        s.resize(s.size() - strlen(" = ")), s += ".lanes = ";
      s += name + " " + typed_operand(0) + ", " + typed_operand(1) + ", <" + std::to_string(f.words(op).size()) +
           " x i32> <" + mask + ">";
      if (is_partial)
        s += "\n  " + result + " = freeze " + str(def.type) + " " + result + ".lanes";
      break;
    }
    case Opcode::ExtractElement:
    case Opcode::InsertElement:
      s += name + " " + typed_operand(0) + ", " + typed_operand(1) +
           (def.opc == Opcode::InsertElement ? ", " + typed_operand(2) : "");
      break;
    case Opcode::Phi:
      s += "phi " + str(def.type);
      for (uint32_t i = 0; i != def.numOperands(); ++i)
        s += (i ? ", [ " : " [ ") + operand(i) + ", %b" + std::to_string(uint32_t(f.preds(def.block)[i])) + " ]";
      break;
    case Opcode::Alloca:
      s += "alloca " + str(TypeId(def.extra)) + (def.numOperands() ? ", " + typed_operand(0) : "") + align();
      break;
    case Opcode::Load:
      s += std::string("load ") + (def.flags & Volatile ? "volatile " : "") + str(def.type) + ", " + typed_operand(0) +
           align();
      break;
    case Opcode::Store:
      s += std::string("store ") + (def.flags & Volatile ? "volatile " : "") + typed_operand(0) + ", " +
           typed_operand(1) + align();
      break;
    case Opcode::Call:
      printCall(f, op);
      break;
    case Opcode::Invoke:
      printCall(f, op);
      s += " to " + label(0) + " unwind " + label(1);
      break;
    case Opcode::LandingPad:
      s += "landingpad " + str(def.type) + (def.flags & Cleanup ? " cleanup" : "");
      for (uint32_t i = 0; i != def.numOperands(); ++i)
        s += (m.types[f[f.operand(op, i)].type].kind == TypeKind::Array ? " filter " : " catch ") + typed_operand(i);
      break;
    case Opcode::Resume:
      s += "resume " + typed_operand(0);
      break;
    case Opcode::Ret:
      s += "ret " + (def.numOperands() ? typed_operand(0) : "void");
      break;
    case Opcode::Br:
      s += "br " + label(0);
      break;
    case Opcode::CondBr:
      s += "br " + typed_operand(0) + ", " + label(0) + ", " + label(1);
      break;
    case Opcode::Switch:
      // That of a computed goto has a pointer, which LLVM does not allow.
      if (const OpId v = f.operand(op, 0); m.types[f[v].type].kind == TypeKind::Ptr) {
        const std::string number = "%v" + std::to_string(uint32_t(op)) + ".label";
        s += number + " = ptrtoint " + typed_operand(0) + " to i64\n  switch i64 " + number + ", " + label(0) + " [";
        for (uint32_t i = 1; i != def.numOperands(); ++i)
          s += " i64 " + std::to_string(f.constBits(f.operand(op, i))) + ", " + label(i);
      } else {
        s += "switch " + typed_operand(0) + ", " + label(0) + " [";
        for (uint32_t i = 1; i != def.numOperands(); ++i)
          s += " " + typed_operand(i) + ", " + label(i);
      }
      s += " ]";
      break;
    default:
      s += name;
    }
  }
  s += '\n';
}

void Printer::printFunction(const Definition &d, const Func &f) {
  const SymbolInfo &sym = m.symbols[d.symbol];
  const FunctionInfo &info = m.functions[d.function];
  const ABIInfo &abi = m.abis[info.abi];
  s += "\ndefine " + linkage(sym, true) + getLLVMName(abi.convention);
  if (abi.result != Extension::None)
    s += abi.result == Extension::Sign ? "signext " : "zeroext ";
  s += str(info.result) + " " + symbolName(d.symbol) + "(";
  for (uint32_t i = 0; i != f.num_args; ++i)
    s += (i ? ", " : "") + str(f[OpId(i)].type) + attributes(abi, i) + argumentFlags(f, OpId(i)) + " %v" +
         std::to_string(i);
  s += abi.is_vararg ? f.num_args ? ", ..." : "..." : "";
  s += ")";
  s += info.no_inline ? " noinline" : info.always_inline ? " alwaysinline" : "";
  s += info.has_unwind_table ? " uwtable" : "";
  std::string features;
  for (const X86Extension &e : x86_extensions)
    if ((info.x86_features & e.bits) == e.bits)
      features += (features.empty() ? "+" : ",+") + std::string(e.name);
  if (!features.empty())
    s += " \"target-features\"=\"" + features + "\"";
  s += info.no_cf_check ? " nocf_check" : "";
  s += d.section.empty() ? "" : " section " + quote(d.section);
  s += info.personality ? " personality ptr " + symbolName(info.personality - 1) : "";
  s += " {\n";
  for (uint32_t b = 0; b != f.numBlocks(); ++b) {
    if (f.first(BlockId(b)) == OpId::None)
      continue;
    s += "b" + std::to_string(b) + ":\n";
    for (OpId op : f.ops(BlockId(b)))
      printOp(f, op);
  }
  s += "}\n";
}

std::string Printer::run(const std::vector<Func> &functions, const OwnedVec<bool> &is_dead) {
  s = "source_filename = " + quote(m.source_name) + "\ntarget triple = \"" +
      (m.target.isMacOS() ? "arm64-apple-macosx" : "x86_64-unknown-linux-gnu") + "\"\n\n";
  for (std::string_view text : m.assembler)
    s += "module asm " + quote(text) + "\n";
  for (const Definition &d : m.definitions)
    is_defined[d.symbol] = true;
  for (const Definition &d : m.definitions)
    if (d.kind != Definition::Function)
      printVariable(d);
    else if (is_dead.empty() || !is_dead[d.function])
      printFunction(d, functions[d.function]);
  s += '\n';
  for (uint32_t i = 0; i != m.symbols.size(); ++i) {
    const SymbolInfo &sym = m.symbols[i];
    if (is_defined[i] || sym.is_dead)
      continue;
    if (sym.name.empty()) {
      if (sym.num_addresses)
        printTable(i);
      if (!sym.data)
        continue;
      std::string type, v = data(sym.data, sym.size, sym.first_reloc, sym.num_relocs, type);
      s += symbolName(i) + " = private unnamed_addr constant " + type + " " + v + ", align " +
           std::to_string(1ull << sym.align) + '\n';
    } else {
      s += symbolName(i) + " = " + linkage(sym, false) + threadLocal(sym.tls) + "global i8\n";
    }
  }
  if (!m.structors.empty())
    for (bool is_destructor : {false, true}) {
      std::string list;
      uint32_t count = 0;
      for (const Structor &x : m.structors)
        if (x.is_destructor == is_destructor)
          list += (count++ ? ", " : "") + ("{ i32, ptr, ptr } { i32 " + std::to_string(x.priority)) + ", ptr " +
                  symbolName(x.symbol) + ", ptr null }";
      if (count)
        s += std::string(is_destructor ? "@llvm.global_dtors" : "@llvm.global_ctors") + " = appending global [" +
             std::to_string(count) + " x { i32, ptr, ptr }] [" + list + "]\n";
    }
  for (auto &[name, text] : declarations)
    s += text + '\n';
  return std::move(s);
}

std::string printLLVM(const ModuleInfo &m, const std::vector<Func> &functions, const OwnedVec<bool> &is_dead) {
  return Printer(m).run(functions, is_dead);
}
} // namespace lamvil
