//===- Backend.cpp - From lamvil's IR to an object file -------------------===//
#include "Backend.h"
#include "IR/ModuleFile.h"
#include "IR/PrintLLVM.h"
#include "Target/CodeGenerator.h"
#include "Target/X86/X86ABI.h"
#include <cerrno>
#include <cstdio>

namespace lamvil {
static bool readFile(const std::string &path, std::vector<uint8_t> &out) {
  FILE *f = fopen(path.c_str(), "rb");
  if (!f)
    return false;
  fseek(f, 0, SEEK_END);
  out.resize(std::max(ftell(f), 0L));
  rewind(f);
  bool ok = fread(out.data(), 1, out.size(), f) == out.size();
  fclose(f);
  return ok;
}

static bool writeFile(const std::string &path, std::string_view content) {
  bool is_stdout = path == "-";
  FILE *f = is_stdout ? stdout : fopen(path.c_str(), "wb");
  if (!f)
    return false;
  bool ok = fwrite(content.data(), 1, content.size(), f) == content.size();
  return !(is_stdout ? fflush(f) : fclose(f)) && ok;
}

std::string readModuleFile(const std::string &path, std::vector<uint8_t> &bytes, Arena &arena, ModuleInfo &m,
                           std::vector<Func> &functions) {
  if (!readFile(path, bytes))
    return path + ": " + strerror(errno);
  return readModule(bytes, arena, m, functions) ? "" : "lamvil and lamvil-bridge are of different builds";
}

// Sets FunctionInfo::is_only_called of the local functions that nothing uses but direct calls.
static void findOnlyCalled(ModuleInfo &m, const std::vector<Func> &functions, const OwnedVec<bool> &is_dead) {
  // The text can use any function.
  if (!m.assembler.empty())
    return;
  for (uint32_t i = 0; i != m.symbols.size(); ++i)
    if (const SymbolInfo &s = m.symbols[i]; s.function != ~0u)
      m.functions[s.function].is_only_called = s.linkage == Linkage::Internal;
  auto use = [&](uint32_t symbol) {
    if (const uint32_t function = m.symbols[symbol].function; function != ~0u)
      m.functions[function].is_only_called = false;
  };
  for (const DataReloc &x : m.data_relocs)
    use(x.symbol);
  for (const Structor &x : m.structors)
    use(x.symbol);
  for (uint32_t i = 0; i != m.relative_addresses.size(); ++i)
    if (const uint32_t symbol = m.relative_addresses[i].symbol; symbol != ~0u)
      use(symbol);
  for (const Func &f : functions) {
    if (is_dead[f.index])
      continue;
    for (uint32_t b = 0; b != f.numBlocks(); ++b)
      for (OpId op : f.ops(BlockId(b))) {
        const OperandRange operands = f.operands(op);
        // At -O0, a tail call is an indirect jump.
        const bool is_call = isCall(f[op].opc) && !m.calls[f[op].extra].must_tail;
        for (uint32_t i = 0; i != operands.size(); ++i)
          if (f[operands[i]].opc == Opcode::ConstSymbol && !(is_call && i + 1 == operands.size()))
            use(f[operands[i]].extra);
      }
  }
}

// Lets passes make tables of addresses. Mach-O has no relocation for a distance from the table.
static void allowRelativeTables(ModuleInfo &m) {
  if (m.target.isMacOS())
    return;
  m.has_relative_tables = true;
  for (uint32_t i = 0; i != m.symbols.size(); ++i) {
    SymbolInfo &s = m.editSymbol(i);
    s.is_near = s.is_object && s.is_non_null && s.is_dso_local && s.tls == TLSModel::None;
  }
  for (const Definition &d : m.definitions)
    if (d.comdat != ~0u && m.symbols[d.symbol].linkage >= Linkage::Internal)
      m.editSymbol(d.symbol).is_near = false;
}

BackendResult compileModule(Arena &arena, ModuleInfo &m, std::vector<Func> &functions, const std::string &output,
                            const BackendOptions &options, Report *times) {
  double last_time = cpuTimeMs();
  auto end_phase = [&](std::string_view name) {
    double now = cpuTimeMs();
    if (times)
      times->addTime(name, now - last_time);
    last_time = now;
  };
  BackendResult result;
  std::vector<std::string_view> names(functions.size());
  for (const Definition &d : m.definitions)
    if (d.kind == Definition::Function)
      names[d.function] = m.symbols[d.symbol].name;
  PipelineOptions pipeline = options.pipeline;
  if (!options.has_passes)
    pipeline.passes = getDefaultPasses(options.opt_level);
  allowRelativeTables(m);
  PipelineResult passes = runPasses(arena, m, functions, names, pipeline);
  if (!passes.error.empty()) {
    result.error = passes.error;
    return result;
  }
  uint32_t num_definitions = 0;
  for (const Definition &d : m.definitions)
    if (d.kind == Definition::Function || !m.symbols[d.symbol].is_dead)
      m.definitions[num_definitions++] = d;
  m.definitions.shrink(num_definitions);
  end_phase("passes");

  if (options.emits_ir) {
    for (uint32_t i = 0; i != m.calls.size(); ++i)
      if (isNeon(m.calls[i].kind)) {
        result.error = "LLVM IR for the instructions behind arm_neon.h is not supported";
        return result;
      }
    if (!writeFile(output, printLLVM(m, functions, passes.is_dead)))
      result.error = output + ": " + strerror(errno);
    return result;
  }
  if (m.tracksBranches())
    findOnlyCalled(m, functions, passes.is_dead);
  const std::unique_ptr<CodeGenerator> generator = CodeGenerator::create(m);
  const std::unique_ptr<ObjectWriter> object = ObjectWriter::create(m, options.object);
  FunctionCode code;
  bool needs_retpoline = false;
  for (const Definition &d : m.definitions) {
    if (d.kind != Definition::Function || passes.is_dead[d.function])
      continue;
    std::string reason =
        options.opt_level < 2 ? "" : generator->optimize(functions[d.function], d.function, pipeline.verify, code);
    if (reason.starts_with("encode: verifier")) {
      result.error = std::string(names[d.function]) + ": " + reason;
      return result;
    }
    if (!reason.empty())
      ++result.not_optimized[reason];
    if (options.opt_level < 2 || !reason.empty())
      result.unsupported = generator->compile(functions[d.function], d.function, code);
    if (!result.unsupported.empty()) {
      result.has_vectors = passes.num_vectorized_loops || m.has_vector_operators;
      return result;
    }
    object->addFunction(d, functions[d.function], code);
    ++result.num_functions;
    for (const Fixup &x : code.fixups)
      needs_retpoline |= x.symbol == m.retpoline_thunk;
  }
  if (needs_retpoline) {
    FunctionInfo info{};
    info.has_unwind_table = false;
    code.clear();
    code.bytes.append(retpoline_code);
    code.align = 16;
    object->addFunction({.kind = Definition::Function,
                         .symbol = m.retpoline_thunk,
                         .function = m.functions.push(info),
                         .comdat = m.comdats.push({m.retpoline_thunk, false})},
                        Func(), code);
  }
  end_phase("code generation");
  ByteWriter bytes = object->finish(result.unsupported);
  if (!result.unsupported.empty())
    return result;
  if (!writeFile(output, {reinterpret_cast<const char *>(bytes.bytes.begin()), bytes.size()}))
    result.error = output + ": " + strerror(errno);
  end_phase("object");
  return result;
}
} // namespace lamvil
