//===- Pipeline.cpp - Run passes on the functions of a module -------------===//
#include "Passes/Pipeline.h"
#include "Passes/OwnPasses.h"
#include <algorithm>
#include <memory>

namespace lamvil {
std::vector<std::string> getDefaultPasses(unsigned level) {
  // At -O0 the front end lets only always_inline functions be inlined.
  if (!level)
    return {"inline"};
  std::vector<std::string> passes = {
      "lower-expect",  "inline",         "sroa",        "simplifycfg",   "tail-recursion",
      "loop-rotate",   "loop-unroll",    "sroa",        "instcombine",   "narrow-floats",
      "expand-strcmp", "jump-threading", "gvn",         "licm",          "register-promotion",
      "indvar-widen",  "simplifycfg",    "dead-stores", "loop-deletion", "strength-reduction"};
  // Loops have no checks of sizes then that are not known.
  passes.insert(std::ranges::find(passes, "simplifycfg"), "object-sizes");
  passes.insert(passes.end() - 1, "switch-to-lookup");
  // Only the code generator of -O2 has vectors.
  if (level >= 2) {
    passes.insert(passes.end() - 1, {"lower-vectors", "loop-vectorize"});
    passes.insert(std::ranges::find(passes, "indvar-widen"), "jump-threading");
    passes.push_back("reassociate");
    // The code generator of -O1 keeps the order of stores and other ops.
    passes.push_back("argument-records");
  }
  return passes;
}

namespace {
class Pipeline {
  PassContext context;
  std::span<Func> funcs;
  std::span<const std::string_view> names;
  const PipelineOptions &options;
  uint32_t num_runs = 0;

  bool runPass(std::string_view pass, Func &f);
  std::string check(Func &f) const;
  std::string check(uint32_t function, std::string_view pass) const;
  bool startRun(std::string_view pass, uint32_t function);
  std::string runOn(uint32_t function, std::span<const std::string> passes);
  std::string lowerCalls(uint32_t function);
  std::string findConstants(uint32_t function);

public:
  Pipeline(Arena &arena, ModuleInfo &m, std::span<Func> funcs, std::span<const std::string_view> names,
           const PipelineOptions &options)
      : context{m, arena, nullptr, {}, {}, {}}, funcs(funcs), names(names), options(options) {}
  PipelineResult run();
};
} // namespace

template <class T> static void run(PassContext &c, Func &f) { T(c).run(f); }
// The second jump threading removes preheaders, which the pass needs.
static void widenInductions(PassContext &c, Func &f) {
  c.li.require(f, c.dt);
  insertPreheaders(f, c.dt, c.li);
  IndVarWiden(c).run(f);
}

namespace {
struct NamedPass {
  std::string_view name;
  void (*run)(PassContext &c, Func &f);
};
} // namespace
constexpr NamedPass all_passes[] = {
    {"inline", run<Inliner>},
    {"lower-expect", run<LowerExpect>},
    {"expand-strcmp", run<ExpandStrcmp>},
    {"sroa", run<SROA>},
    {"simplifycfg", run<SimplifyCFG>},
    {"instcombine", run<InstCombine>},
    {"narrow-floats", run<NarrowFloats>},
    {"tail-recursion", run<TailRecursion>},
    {"loop-rotate", run<LoopRotate>},
    {"loop-unroll", run<LoopUnroll>},
    {"jump-threading", run<JumpThreading>},
    {"gvn", run<GVN>},
    {"dead-stores", run<DeadStores>},
    {"licm", run<LICM>},
    {"register-promotion",
     [](PassContext &c, Func &f) {
       // A branch around a store that is gone can become a select.
       if (RegisterPromotion(c).run(f))
         SimplifyCFG(c).run(f);
     }},
    {"indvar-widen", widenInductions},
    {"loop-deletion", run<LoopDeletion>},
    {"switch-to-lookup",
     [](PassContext &c, Func &f) {
       if (SwitchToLookup(c).run(f))
         SimplifyCFG(c).run(f);
     }},
    {"lower-vectors",
     [](PassContext &c, Func &f) {
       if (c.m.has_vector_operators)
         LowerVectors(c).runOnSource(f);
     }},
    {"loop-vectorize",
     [](PassContext &c, Func &f) {
       const uint32_t first_op = f.numOps();
       // Functions with an x87 value go to the direct generator, which has no vectors.
       for (uint32_t i = 0; i != first_op; ++i)
         if (c.m.types[f[OpId(i)].type].kind == TypeKind::X87)
           return;
       if (LoopVectorize(c).run(f)) {
         expandMinMax(f, c.m, /*only_vectors=*/true);
         LowerVectors(c).run(f, first_op);
       }
     }},
    {"strength-reduction",
     [](PassContext &c, Func &f) {
       // Some new preheaders stay empty.
       if (StrengthReduction(c).run(f))
         SimplifyCFG(c).run(f);
     }},
    {"reassociate", run<Reassociate>},
    {"argument-records", [](PassContext &c, Func &f) { recordArguments(f, c.m); }},
    {"comparisons-to-switch", run<ComparisonsToSwitch>},
    {"split-copies", run<SplitCopies>},
    {"memory-records", run<MemoryRecords>},
    {"merge-accesses", run<MergeAccesses>},
    {"merge-blocks",
     [](PassContext &c, Func &f) {
       if (MergeBlocks(c).run(f))
         SimplifyCFG(c).run(f);
     }},
    {"convert-selects", run<ConvertSelects>},
};

// Returns false if there is no such pass.
bool Pipeline::runPass(std::string_view name, Func &f) {
  const auto pass = std::ranges::find(all_passes, name, &NamedPass::name);
  if (pass == std::end(all_passes))
    return false;
  pass->run(context, f);
  context.arena.temp.reset();
  return true;
}

// Whether `li` has the loops of `f`.
static bool isCurrent(const LoopInfo &li, const DomTree &dt, Func &f) {
  DomTree new_tree;
  LoopInfo new_loops;
  new_tree.compute(f);
  new_loops.require(f, new_tree);
  auto header_of = [](const LoopInfo &li, const DomTree &dt, uint32_t n) {
    uint32_t loop = li.loop_of[n];
    return loop == LoopInfo::none ? BlockId::None : dt.rpo[li.loops[loop].header];
  };
  for (uint32_t i = 0; i != dt.rpo.size(); ++i)
    if (header_of(li, dt, i) != header_of(new_loops, new_tree, new_tree.number[dt.rpo[i]]))
      return false;
  return true;
}

std::string Pipeline::check(Func &f) const {
  const DomTree &dt = context.dt;
  if (std::string error = verify(f, context.m); !error.empty())
    return error + '\n' + print(f);
  if (dt.of == &f && !dt.isCurrent(f))
    return "the dominator tree is out of date";
  if (dt.of == &f && dt.has_loops && !isCurrent(context.li, dt, f))
    return "the loops are out of date";
  return "";
}

// With -verify, what is wrong with `function` after `pass`.
std::string Pipeline::check(uint32_t function, std::string_view pass) const {
  std::string error = options.verify ? check(funcs[function]) : "";
  return error.empty() ? error : std::string(names[function]) + " after " + std::string(pass) + ": " + error;
}

// Counts a run of `pass`. Returns false if bisection leaves it out.
bool Pipeline::startRun(std::string_view pass, uint32_t function) {
  if (num_runs == options.bisect_limit)
    return false;
  ++num_runs;
  if (options.print_bisect)
    fprintf(stderr, "bisect %u: %.*s on %.*s\n", num_runs, int(pass.size()), pass.data(), int(names[function].size()),
            names[function].data());
  return true;
}

std::string Pipeline::runOn(uint32_t function, std::span<const std::string> passes) {
  Func &f = funcs[function];
  const FunctionInfo &info = context.m.functions[function];
  for (const std::string &pass : passes) {
    if ((pass == "loop-vectorize" && !options.vectorize) || (pass == "lower-vectors" && !options.has_vectors))
      continue;
    const bool resolves_sizes = pass == "object-sizes";
    if (resolves_sizes && !context.m.has_object_sizes)
      continue;
    if (!startRun(pass, function))
      break;
    if (resolves_sizes)
      resolveObjectSizes(f, context.m, /*is_early=*/true, info.num_calls && !info.no_inline);
    else if (!runPass(pass, f))
      return "unknown pass " + pass;
    if (std::string error = check(function, pass); !error.empty())
      return error;
  }
  return "";
}

static uint32_t countConstantQueries(const Func &f, const ModuleInfo &m) {
  uint32_t n = 0;
  for (uint32_t b = 0; b != f.numBlocks(); ++b)
    for (OpId op = f.first(BlockId(b)); op != OpId::None; op = f.next(op))
      n += f[op].opc == Opcode::Call && m.calls[f[op].extra].kind == Intrinsic::IsConstant;
  return n;
}

// The branch that __builtin_constant_p() takes can decide what the next one returns:
//   b[0] = 0; if (!(__builtin_constant_p(b[0]) ? b[0] & 1 : g(b))) b[0] |= 2; __builtin_constant_p(b[0])
// Repeats passes as long as that is so.
std::string Pipeline::findConstants(uint32_t function) {
  const std::string passes[] = {"gvn", "simplifycfg", "sroa", "instcombine"};
  for (uint32_t last = ~0u;;) {
    const uint32_t n = countConstantQueries(funcs[function], context.m);
    if (!n || n >= last)
      return "";
    last = n;
    if (std::string error = runOn(function, passes); !error.empty())
      return error;
  }
}

std::string Pipeline::lowerCalls(uint32_t function) {
  for (const std::string_view pass : {"split-copies", "merge-accesses"}) {
    if (startRun(pass, function))
      runPass(pass, funcs[function]);
    if (std::string error = check(function, pass); !error.empty())
      return error;
  }
  bool changed =
      LowerCalls(context).run(funcs[function], context.m.functions[function], startRun("lower-calls", function));
  context.arena.temp.reset();
  context.dt.of = nullptr;
  if (changed)
    runPass("simplifycfg", funcs[function]);
  if (std::string error = check(function, "lower-calls"); !error.empty())
    return error;
  for (const std::string_view pass : {"merge-blocks", "convert-selects", "memory-records"}) {
    if (startRun(pass, function))
      runPass(pass, funcs[function]);
    if (std::string error = check(function, pass); !error.empty())
      return error;
  }
  return "";
}

PipelineResult Pipeline::run() {
  PipelineResult result;
  ModuleInfo &m = context.m;
  // Null if functions are not inlined.
  std::unique_ptr<CallGraph> graph;
  result.is_dead.assign(funcs.size(), false);
  if (contains(options.passes, "inline"))
    graph = std::make_unique<CallGraph>(m, funcs);
  context.graph = graph.get();
  // The passes from the first of these on make code for the processor that is bad
  // to inline. They wait until all functions are done.
  const std::span<const std::string> passes = options.passes;
  const size_t num_early =
      std::find_if(passes.begin(), passes.end(),
                   [](const std::string &pass) {
                     return pass == "switch-to-lookup" || pass == "lower-vectors" || pass == "strength-reduction";
                   }) -
      passes.begin();
  // At -O0 only functions with always_inline are inlined.
  const bool only_inlines = passes.size() == 1 && graph;
  auto is_inlined = [&](uint32_t callee) { return !m.functions[callee].no_inline; };
  for (uint32_t i = 0; i != funcs.size() && result.error.empty(); ++i) {
    const uint32_t function = graph ? graph->order[i] : i;
    result.error = check(function, "the import");
    if (result.error.empty() && (!only_inlines || std::ranges::any_of(funcs[function].imported_callees, is_inlined)))
      result.error = runOn(function, passes.first(num_early));
    if (graph && result.error.empty()) {
      Inliner(context).summarize(funcs[function]);
      if (!only_inlines)
        CallEffects(context).run(funcs[function]);
      context.arena.temp.reset();
      graph->recordReferences(funcs[function]);
    }
  }
  if (graph && result.error.empty()) {
    graph->findDead(result.is_dead);
    // At -O0 debuggers show the variables.
    if (!only_inlines) {
      const OwnedVec<uint32_t> dead = findDeadGlobals(m, funcs, result.is_dead);
      graph->removeUnreadStores(funcs, result.is_dead);
      for (const uint32_t symbol : dead)
        m.editSymbol(symbol).is_dead = true;
    }
    result.inlined.assign(context.inlined.begin(), context.inlined.end());
    for (auto [caller, callee] : result.inlined)
      if (!m.functions[caller].unsupported)
        m.functions[caller].unsupported = m.functions[callee].unsupported;
  }
  // Without simplifycfg, this is -O0 or a test of one pass.
  const bool lowers_calls = contains(passes, "simplifycfg");
  bool has_constant_queries = false;
  for (uint32_t i = 0; lowers_calls && i != m.calls.size(); ++i)
    has_constant_queries |= m.calls[i].kind == Intrinsic::IsConstant;
  for (uint32_t i = 0; i != funcs.size() && result.error.empty(); ++i) {
    if (result.is_dead[i])
      continue;
    if (lowers_calls && m.has_object_sizes &&
        resolveObjectSizes(funcs[i], m, /*is_early=*/false, /*keeps_arguments=*/false))
      runPass("simplifycfg", funcs[i]);
    if (has_constant_queries)
      result.error = findConstants(i);
    if (result.error.empty())
      result.error = runOn(i, passes.subspan(num_early));
    // The code generators know a comparison and a select.
    expandMinMax(funcs[i], m);
    if (m.functions[i].stack_protector != StackProtector::None && result.error.empty()) {
      ProtectStack(context).run(funcs[i], m.functions[i].stack_protector);
      context.arena.temp.reset();
      context.dt.of = nullptr;
      result.error = check(i, "protect-stack");
    }
    if (result.error.empty() && lowers_calls)
      result.error = lowerCalls(i);
  }
  result.num_vectorized_loops = context.stats.vectorized;
  return result;
}

PipelineResult runPasses(Arena &arena, ModuleInfo &m, std::span<Func> funcs, std::span<const std::string_view> names,
                         const PipelineOptions &options) {
  return Pipeline(arena, m, funcs, names, options).run();
}
} // namespace lamvil
