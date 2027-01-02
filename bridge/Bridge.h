//===- Bridge.h - Between LLVM IR and lamvil -----------------*- C++ -*-===//
#pragma once

#include "IR/IR.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/Instructions.h"
#include "llvm/Support/Allocator.h"
#include "llvm/Support/StringSaver.h"
#include <map>
#include <unordered_map>
#include <vector>

namespace llvm {
class TargetMachine;
}

namespace lamvil {
// Converts the functions of one module. The tables map the ids that the core
// only copies to LLVM's objects; id 0 of locations, tags and metadata is none.
class Bridge {
public:
  // `tm`: null if lamvil generates no code.
  Bridge(llvm::Module &m, const llvm::TargetMachine *tm);

  // Why import() cannot take `f`; null if it can.
  const char *unsupportedReason(const llvm::Function &f) const;
  // Fills info.functions with `functions`, which are all that will be
  // imported, before their import.
  void declare(llvm::ArrayRef<llvm::Function *> functions);
  // Fills the tables for an object writer after the import of `functions`, which
  // are all that have a body. Returns what they have no form for, or null.
  const char *addDefinitions(llvm::ArrayRef<llvm::Function *> functions);
  // Fills the empty `out` and deletes the blocks of `f`.
  void import(llvm::Function &f, Func &out);
  // Changes the attributes of `caller`, which has a copy of `callee`.
  static void mergeAttributes(llvm::Function &caller, const llvm::Function &callee);
  // Creates the blocks of `f`, which has none.
  void exportTo(const Func &in, llvm::Function &f);

  // The object of a symbol: for a constant, a new private variable. Symbols that
  // a code generator added are names, and `m` gets declarations for them.
  llvm::GlobalValue *symbolValue(uint32_t id);

  // The entries of its tables and of ours have the same indices.
  ModuleInfo info;
  // Whether `v` is a variable that the passes left without a use.
  bool isDead(const llvm::Value &v) const {
    const auto it = symbol_ids.find(&v);
    return it != symbol_ids.end() && info.symbols[it->second].is_dead;
  }

private:
  struct CallInfo {
    llvm::FunctionType *type;
    llvm::AttributeList attrs;
    // Its attributes hold for the call as well.
    llvm::Function *callee;
    unsigned calling_conv, tail_kind, fmf;
    bool is_freestanding, is_invoke;
    // The op is this instruction, not a call.
    const llvm::Instruction *atomic = nullptr;
    bool operator==(const CallInfo &) const = default;
  };
  struct CallInfoHash {
    size_t operator()(const CallInfo &c) const {
      return llvm::hash_combine(c.type, c.attrs.getRawPointer(), c.callee, c.calling_conv, c.tail_kind, c.fmf,
                                c.is_freestanding, c.is_invoke, c.atomic);
    }
  };
  llvm::Type *type(TypeId id);
  using MetadataList = std::vector<std::pair<unsigned, llvm::MDNode *>>;

  llvm::Module &m;
  const llvm::DataLayout &dl;
  const llvm::TargetMachine *tm;
  // Why lamvil generates no code for any function, or null.
  const char *unsupported_module = nullptr;
  llvm::BumpPtrAllocator constant_bytes;
  llvm::StringSaver saver{constant_bytes};
  std::vector<llvm::Type *> types;
  llvm::DenseMap<llvm::Type *, uint32_t> type_ids;
  llvm::DenseSet<const llvm::Function *> imported;
  std::vector<llvm::Value *> symbols;
  llvm::DenseMap<llvm::Value *, uint32_t> symbol_ids;
  // By symbol, the constant arrays that passes made.
  llvm::DenseMap<uint32_t, llvm::GlobalVariable *> created_variables;
  llvm::DenseMap<const llvm::Comdat *, uint32_t> comdat_ids;
  llvm::DenseMap<const llvm::DIFile *, uint32_t> file_ids;
  std::vector<llvm::MDNode *> nodes{nullptr};
  llvm::DenseMap<llvm::MDNode *, uint32_t> node_ids;
  std::vector<llvm::MDNode *> tags{nullptr};
  llvm::DenseMap<llvm::MDNode *, uint32_t> tag_ids;
  llvm::DenseMap<const llvm::MDNode *, uint32_t> tbaa_type_ids;
  std::vector<MetadataList> metadata{{}};
  std::map<MetadataList, uint32_t> metadata_ids;
  std::vector<const CallInfo *> call_infos;
  // callInfos points to the keys.
  std::unordered_map<CallInfo, uint32_t, CallInfoHash> call_info_ids;
  std::map<std::pair<llvm::FunctionType *, unsigned>, uint32_t> signature_ids;
  // Copies without operands of the atomic instructions.
  std::vector<llvm::unique_value> atomics;

  TypeId typeId(llvm::Type *t);
  // Not after a code generator, which adds symbols to `info` only.
  uint32_t symbolId(llvm::Value *v);
  void setLinkage(lamvil::SymbolInfo &s, const llvm::GlobalValue &gv);
  // Index of the group that `go` is in, or ~0.
  uint32_t comdatId(const llvm::GlobalObject &go);
  const char *addVariable(llvm::GlobalVariable &gv, bool is_retained);
  const char *addIndirectSymbol(llvm::GlobalValue &gv, const llvm::Constant *target);
  void addStructors(llvm::StringRef list, bool is_destructor);
  const char *addDebugInfo(llvm::ArrayRef<llvm::Function *> functions);
  uint32_t fileId(const llvm::DIFile *file);
  bool addModuleAsm(llvm::StringRef text);
  uint32_t namedSymbol(llvm::StringRef name);
  uint32_t nodeId(llvm::MDNode *n);
  uint32_t tagId(llvm::MDNode *n);
  uint32_t tbaaType(const llvm::MDNode *n);
  uint32_t signatureId(llvm::FunctionType *t, unsigned calling_conv);
  uint32_t callInfoId(const llvm::CallBase &cb);
  uint32_t atomicId(const llvm::Instruction &i);
  uint32_t abiId(const llvm::CallBase &cb);
  uint32_t abiId(const llvm::Function &f);
  uint32_t addABI(lamvil::ABIInfo abi, llvm::ArrayRef<lamvil::ParamInfo> params);
  bool writeConstant(const llvm::Constant *c, uint64_t offset, llvm::MutableArrayRef<uint8_t> bytes,
                     llvm::SmallVectorImpl<lamvil::DataReloc> &relocs);

  friend class Importer;
  friend class LocationMap;
  friend class Exporter;
};

// The locations of a function, whose inlined ones LLVM creates on demand.
class LocationMap {
public:
  LocationMap(const Bridge &b, const lamvil::Func &f)
      : b(b), f(f), inlined_locs(f.inlined_locs.size()), inlined_calls(f.inlined_calls.size()) {}
  // The object for `id`, an Attachment::loc.
  llvm::DILocation *get(uint32_t id);

private:
  const Bridge &b;
  const lamvil::Func &f;
  std::vector<llvm::DILocation *> inlined_locs, inlined_calls;
};

// What the passes know about a call.
CallInfo getCallInfo(const llvm::CallBase &cb);

// Whether `gv` is internal, and only `functions` use it, only to access it.
bool isUncaptured(const llvm::GlobalVariable &gv, const llvm::DenseSet<const llvm::Function *> &functions);
} // namespace lamvil
