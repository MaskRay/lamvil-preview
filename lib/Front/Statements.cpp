//===- Statements.cpp - Blocks, loops, local declarations -----------------===//
#include "Front/References.h"
#include "Front/Unit.h"

namespace lamvil::front {
namespace {
// A scope of the body. What protects the code behind a declaration ends with it.
class BlockScope {
  BodyState &s;
  const uint32_t outer, region;
  const size_t num_bounds, num_variables;

public:
  const uint32_t number;
  explicit BlockScope(BodyState &s)
      : s(s), outer(s.scope), region(s.region), num_bounds(s.outside_bounds.size()),
        num_variables(s.open_variables.size()), number(s.body.scopes.push({outer, s.body.scopes[outer].depth + 1})) {
    s.scope = number;
  }
  BlockScope(const BlockScope &) = delete;
  ~BlockScope() {
    s.scope = outer, s.region = region;
    s.open_variables.shrink(num_variables);
    for (; s.outside_bounds.size() != num_bounds; s.outside_bounds.pop_back())
      s.outside_bounds.back().first->type = s.outside_bounds.back().second;
  }
};
} // namespace

// What has it depends on parameters that are open: nothing more is known.
static bool isOpen(const Cx &cx, NodeId e) { return Nodes::isOpen(cx, e); }

static std::string decimal(__int128 v) { return v > 0 ? std::to_string(uint64_t(v)) : std::to_string(int64_t(v)); }

// From here to the end of the scope no jump may lead in from outside.
void Statements::protect(BodyState &s, bool has_exit) {
  if (s.regions.empty())
    s.regions.push({0, false});
  s.regions.push({s.region, has_exit});
  s.region = s.regions.size() - 1;
}

// A jump from node number `from` to here passes the declarations in between whose scopes are open.
static void markBypassed(BodyState &s, uint32_t from) {
  for (size_t i = s.open_variables.size(); i-- && s.open_variables[i]->first_node >= from;)
    s.open_variables[i]->is_bypassed = true;
}

void Statements::addJump(const Cx &cx, Label &label, SourceLoc loc, bool is_asm) {
  BodyState &state = *cx.state;
  state.jumps.push({&label, state.region, loc, is_asm});
  const auto &scopes = state.body.scopes;
  if (!label.is_defined) {
    label.first_goto = std::min(label.first_goto, uint32_t(state.body.nodes.size()));
    return;
  }
  uint32_t s = state.scope;
  while (scopes[s].depth > scopes[label.scope].depth)
    s = scopes[s].parent;
  state.body.has_jump_into_block |= s != label.scope;
}

// A computed goto runs no destructors, as nobody knows where it leads.
static bool reachesLabels(const Cx &cx, const BodyState::Jump &j) {
  const auto &regions = cx.state->regions;
  return !cx.body().taken_labels.empty() && std::ranges::all_of(cx.body().taken_labels, [&](const Label *label) {
    uint32_t r = j.region;
    while (r > label->region && !regions[r].has_exit)
      r = regions[r].outer;
    return !label->is_defined || r == label->region;
  });
}

bool Statements::checkJumps(const Cx &cx, bool has_error) {
  bool is_valid = true;
  for (const BodyState::Jump &j : cx.state->jumps) {
    if (!j.label) {
      // What has an error may take the address of others.
      if (has_error || reachesLabels(cx, j))
        continue;
      cx.fail(j.loc, cx.body().taken_labels.empty()
                         ? "indirect goto in function with no address-of-label expressions"
                         : "cannot jump from this indirect goto statement to one of its possible targets");
      is_valid = false;
      if (!cx.errors->goOn())
        break;
      continue;
    }
    uint32_t r = j.region;
    while (r > j.label->region)
      r = cx.state->regions[r].outer;
    if (j.label->is_defined && r != j.label->region) {
      cx.fail(j.loc, j.is_asm ? "cannot jump from this asm goto statement to one of its possible targets"
                              : "cannot jump from this goto statement to its label");
      is_valid = false;
      if (!cx.errors->goOn())
        break;
    }
  }
  return is_valid;
}

// The label may be in a statement with an error, which was not looked at.
static bool isLabelIn(const Cx &cx, const StmtTree &body, const Identifier *name) {
  for (const Token *p = cx.base + body.extent.first, *const end = cx.base + body.extent.last; p < end; ++p)
    if (p->is(Tok::Identifier) && p->ident == name && p[1].is(Tok::Colon))
      return true;
  return false;
}

bool Statements::checkLabels(const Cx &cx, const StmtTree &body, bool has_error) {
  bool is_valid = true;
  for (const auto &[name, label] : cx.state->labels)
    if (!label->is_defined && !(has_error && isLabelIn(cx, body, label->name))) {
      cx.fail(label->loc, "use of undeclared label '" + std::string(label->name->name) + "'");
      is_valid = false;
      if (!cx.errors->goOn())
        return false;
    }
  return checkJumps(cx, has_error) && is_valid;
}

void Statements::flushSizes(const Cx &cx, SmallVector<NodeId> &out) {
  SmallVector<NodeId> &sizes = cx.state->pending_sizes;
  out.insert(out.end(), sizes.begin(), sizes.end());
  sizes.clear();
}

NodeId Statements::labelled(const Cx &cx, NodeId s, uint32_t first_label) {
  if (s != Bad && cx.state->num_labels != first_label)
    cx.node(s).flags |= Node::HasLabel;
  return s;
}

//===----------------------------------------------------------------------===//
// Functions and blocks
//===----------------------------------------------------------------------===//

// Adds the types in throw(X, Y).
bool Statements::addThrown(const Cx &cx, const FunctionTypeTree &type, std::vector<Thrown> &out) {
  for (const ArgTree &a : type.thrown) {
    auto add = [&](const Cx &c) {
      QualType t = u.type_trees.of(c, *a.type);
      if (!t)
        return false;
      t = u.type_trees.adjustParameter(t);
      const SourceLoc loc = cx.base[a.first].loc;
      if (t->kind == TypeKind::RValueReference)
        return cx.failTo(loc, "rvalue reference type '" + u.print(t) + "' is not allowed in exception specification");
      out.push_back({t, loc});
      return true;
    };
    if (!(a.is_expansion ? u.exprs.expand(cx, *a.type, add) : add(cx)))
      return false;
  }
  return true;
}

bool Statements::limitExceptions(const Cx &cx, const FunctionTypeTree &type) {
  Body &body = cx.body();
  std::vector<Thrown> thrown;
  if (!addThrown(cx, type, thrown))
    return false;
  for (const auto &[t, loc] : thrown) {
    const std::string to = t->isReference() ? "reference to " : t->isPointer() ? "pointer to " : "";
    const QualType object = to.empty() ? t : t.element();
    if (!u.nodes.tryComplete(object) && !(t->isPointer() && object->isVoid()))
      return cx.failTo(loc, to + "incomplete type '" + u.print(object) + "' is not allowed in exception specification");
    body.thrown.push((t->isReference() ? object : t).unqualified());
  }
  // Since C++17 throw() is noexcept.
  body.limits_exceptions = !type.thrown.empty() || (type.is_empty_throw && !u.since(LangOptions::CXX17));
  return true;
}

void Statements::nameParameters(const Cx &cx, const Fn &f, const FunctionTree &tree,
                                std::span<Variable *const> params) {
  size_t num_params = 0, num_packs = 0;
  for (const ParamTree *p : tree.params) {
    if (p->is_pack && num_packs < f.packs().size()) {
      PackDecl *pack = f.packs()[num_packs++];
      const size_t first = std::exchange(num_params, num_params + pack->elements.size());
      if (params.data() != f.params.data()) {
        pack = u.arena.create<PackDecl>(*pack);
        pack->elements = u.arena.array<Decl *>(num_params - first);
        std::ranges::copy(params.subspan(first, num_params - first), pack->elements.begin());
      }
      if (p->symbol)
        setEntity(cx, *p->symbol, pack);
    } else if (num_params < params.size()) {
      Variable *v = params[num_params++];
      if (p->symbol)
        setEntity(cx, *p->symbol, v);
    }
  }
}

NodeId Statements::functionBody(const Cx &cx, Fn &f, const FunctionTree &tree) {
  BodyState &state = *cx.state;
  const StmtTree &body = *tree.body;
  const SourceLoc loc = cx.loc(body.extent);
  u.classes.createThis(f);
  u.decls.makeParameters(f);
  bool is_valid = true;
  nameParameters(cx, f, tree, f.params);
  if (!limitExceptions(cx, *tree.type->function))
    return Bad;
  const bool check_literal =
      u.options.lang.isCXX() && !u.since(LangOptions::CXX23) && !cx.is_instance && !f.is_condition &&
      (f.is_consteval ||
       (f.is_constexpr && (!(f.parent && f.parent->is_lambda) || (tree.specifiers && tree.specifiers->is_constexpr))));
  auto is_non_literal = [&](QualType type) {
    if (type->isReference() || type->is_dependent || type->kind == TypeKind::Dependent)
      return false;
    if (type->isVoid())
      return !u.since(LangOptions::CXX14);
    const QualType element = elementOf(type);
    return element->isRecord() && element->record->is_complete && !element->record->is_literal;
  };
  const char *const kind_word = f.is_consteval ? "consteval" : "constexpr";
  for (size_t i = 0; i != f.params.size(); ++i) {
    Variable *const p = f.params[i];
    p->function = &f;
    if ((p->type->isRecord() || !u.options.lang.isCXX()) &&
        !u.nodes.requireComplete(cx, p->type, p->loc, "variable has incomplete type")) {
      is_valid = false;
      if (!cx.errors->goOn())
        return Bad;
    } else if (check_literal && is_non_literal(p->type)) {
      cx.fail(p->loc, std::string(kind_word) +
                          (f.function_kind == FunctionKind::Constructor ? " constructor's " : " function's ") +
                          ordinal(i) + " parameter type '" + u.print(p->type) + "' is not a literal type");
      is_valid = false;
      if (!cx.errors->goOn())
        return Bad;
    }
    if (p->type->isRecord() && !u.classes.checkConcrete(cx, p->type, p->loc, "parameter")) {
      is_valid = false;
      if (!cx.errors->goOn())
        return Bad;
    }
    if (p->type->isRecord() && p->type->record->isDestroyedByCallee())
      u.classes.useDestructor(cx, *p->type->record, p->loc);
  }
  if ((f.is_constexpr || f.is_consteval) && !cx.is_instance && !u.since(LangOptions::CXX26) &&
      (f.function_kind == FunctionKind::Constructor || f.function_kind == FunctionKind::Destructor) &&
      !f.parent->virtual_bases.empty()) {
    cx.fail(f.loc, std::string("constexpr ") +
                       (f.function_kind == FunctionKind::Constructor ? "constructor" : "destructor") +
                       " not allowed in a class with a virtual base class");
    is_valid = false;
    if (!cx.errors->goOn())
      return Bad;
  }
  const QualType result = f.type.element();
  const bool is_deduced = u.init.containsAuto(result);
  if (!result->isVoid() && !is_deduced && !result->isReference() &&
      (!u.nodes.requireComplete(cx, result, f.loc, "incomplete result type") ||
       !u.classes.checkConcrete(cx, result, f.loc, "return")))
    return Bad;
  if (!is_deduced && check_literal && f.function_kind != FunctionKind::Constructor &&
      f.function_kind != FunctionKind::Destructor && is_non_literal(result)) {
    cx.fail(f.loc, std::string(kind_word) + " function's return type '" + u.print(result) + "' is not a literal type");
    is_valid = false;
    if (!cx.errors->goOn())
      return Bad;
  }

  if (state.body.scopes.empty())
    state.body.scopes.push({0, 0});
  state.result_pattern = is_deduced ? result : u.types.voidType();
  SmallVector<NodeId> statements;
  flushSizes(cx, statements);
  // C++: the type of a parameter does not have the bound of its array.
  for (const ParamTree *p : tree.params) {
    const ExprTree *const bound = p->type->kind == TypeTreeKind::Array && !p->is_pack ? p->type->value : nullptr;
    if (!bound || !u.options.lang.isCXX() || Expressions::isDependent(cx, bound->mask))
      continue;
    const NodeId e = u.operators.contextualInteger(cx, u.exprs.check(cx, *bound));
    if (e == Bad)
      return Bad;
    if (__int128 size; !u.constants.constantInteger(cx, e, size))
      statements.push_back(u.init.fullExpression(cx, u.nodes.toVoid(cx, e)));
    if (cx.failed())
      return Bad;
  }
  const bool is_constructor = f.function_kind == FunctionKind::Constructor;
  const bool is_structor = is_constructor || f.function_kind == FunctionKind::Destructor;
  if (is_constructor ? !u.classes.initializeMembers(cx, f, tree.inits, statements)
                     : is_structor && !u.classes.destroyMembers(cx, f, statements)) {
    is_valid = false;
    if (!cx.errors->goOn())
      return Bad;
  }
  if (tree.coroutine_token) {
    std::vector<Variable *> copies;
    if (!u.coroutines.begin(cx, f, u.tokens[tree.coroutine_token].loc, copies)) {
      is_valid = false;
      if (!cx.errors->goOn())
        return Bad;
    }
    if (copies.size() == f.params.size())
      nameParameters(cx, f, tree, copies);
  }
  f.end_loc = cx.base[body.extent.last].loc;
  cx.body().is_strict_fp = tree.is_strict_fp;
  const bool is_try = body.kind == StmtKind::Try;
  state.is_function_tried = is_try;
  const uint32_t outer_region = state.region;
  if (is_try)
    protect(state, /*has_exit=*/true);
  NodeId root = blockItems(cx, is_try ? *body.body : body, 0, nullptr);
  state.is_function_tried = false;
  if (is_deduced && check_literal && !u.init.containsAuto(f.type.element()) && is_non_literal(f.type.element())) {
    cx.fail(f.loc,
            std::string(kind_word) + " function's return type '" + u.print(f.type.element()) + "' is not a literal type");
    is_valid = false;
  }
  if (root == Bad || !is_valid) {
    if (cx.errors->goOn())
      checkLabels(cx, body, /*has_error=*/true);
    return Bad;
  }
  if (!statements.empty()) {
    statements.push_back(root);
    root = u.classes.block(cx, statements, 0, loc);
  }
  if (is_try) {
    state.region = outer_region;
    root = handlers(cx, body, root, is_structor, loc);
  }
  if (root != Bad && state.body.coroutine)
    root = u.coroutines.finish(cx, f, root);
  if (root == Bad || !u.operators.captureConstants(cx))
    return Bad;
  if (!checkLabels(cx, body, /*has_error=*/false))
    return Bad;
  state.body.root = root;
  u.classes.finishFunction(cx, f);
  return root;
}

// Behind [[fallthrough]]; there has to be a label of the same switch. Not all ways out of a block are looked at.
static bool checkFallthrough(const Cx &cx, const StmtTree &s) {
  auto &switches = cx.state->switches;
  if (switches.empty())
    return cx.failTo(cx.loc(s.extent), "fallthrough annotation is outside switch statement");
  const Token *next = cx.base + s.extent.last + 1, *const end = switches.back().end;
  // Skip empty statements and declarations without code: [[fallthrough]];; static_assert(true); default:
  while (next->is(Tok::Semi) || next->is(Tok::StaticAssert)) {
    while (!next->is(Tok::Semi))
      ++next;
    ++next;
  }
  // Before the first label it is never reached. The end of a switch may be in front of a label of the one around it.
  if (switches.back().first_case == NodeId::None || (switches.size() > 1 && next == end))
    return true;
  auto fail = [&] {
    return cx.failTo(cx.loc(s.extent), "fallthrough annotation does not directly precede switch label");
  };
  // The body of a loop goes on with the loop.
  const Token *before = cx.base + s.extent.first - 1;
  for (int depth = 0; before->is(Tok::RParen) || depth; --before)
    if (depth += before->is(Tok::RParen) - before->is(Tok::LParen); !depth) {
      if (before[-1].is(Tok::While) || before[-1].is(Tok::For))
        return fail();
      break;
    }
  const Token *p = next;
  while (p->is(Tok::RBrace) && p != end)
    ++p;
  const bool is_label = p->is(Tok::Case) || p->is(Tok::Default) || p->is(Tok::Else) || p->is(Tok::Attribute) ||
                        p->is(Tok::LBracket) || p->is(Tok::PragmaBegin) ||
                        (p->is(Tok::Identifier) && p[1].is(Tok::Colon));
  return (p != next ? p != end : is_label) || fail();
}

static bool isLabel(StmtKind k) { return k == StmtKind::Case || k == StmtKind::Default || k == StmtKind::Label; }

bool Statements::item(const Cx &cx, const StmtTree &s, SmallVector<NodeId> &out) {
  if (s.kind == StmtKind::Declaration)
    return declarations(cx, s.decls, out);
  const NodeId n = check(cx, s);
  if (n == Bad)
    return false;
  flushSizes(cx, out);
  out.push_back(n);
  // case 1: int x;
  const StmtTree *inner = &s;
  while (isLabel(inner->kind) && inner->body)
    inner = inner->body;
  return inner == &s || inner->kind != StmtKind::Declaration || declarations(cx, inner->decls, out);
}

// Of the expression at the end of a statement expression.
NodeId Statements::lastValue(const Cx &cx, const ExprTree &tree) {
  const NodeId e = u.exprs.check(cx, tree);
  if (e == Bad || isOpen(cx, e))
    return e;
  if (!u.options.lang.isCXX())
    return e;
  const QualType type = cx.typeOf(e);
  return u.init.fullExpression(cx, type->isRecord() && cx.node(e).isLValue()
                                       ? u.init.convertCopy(cx, type.unqualified(), e, "copying", cx.locOf(e))
                                       : u.nodes.rvalue(cx, e));
}

// `value`: gets that of the last statement if it is an expression.
NodeId Statements::blockItems(const Cx &cx, const StmtTree &b, uint32_t scope, NodeId *value) {
  BodyState &state = *cx.state;
  const SourceLoc loc = cx.loc(b.extent);
  const size_t num_outer_labels = state.local_labels.size();
  const uint32_t first_label = state.num_labels;
  for (Identifier *name : b.labels)
    state.local_labels.push_back({name, u.create<Label>(DeclKind::Label, loc, name, {})});
  SmallVector<NodeId> statements;
  statements.reserve(b.list.size());
  bool is_valid = true;
  for (size_t i = 0; i != b.list.size(); ++i) {
    const StmtTree &s = *b.list[i];
    const bool is_last = i + 1 == b.list.size();
    if (value && is_last && isLabel(s.kind)) {
      const StmtTree *inner = &s;
      while (isLabel(inner->kind) && inner->body)
        inner = inner->body;
      state.last_value = inner->kind == StmtKind::Expression ? inner->value : nullptr;
    }
    bool is_good;
    if (value && is_last && s.kind == StmtKind::Expression) {
      *value = lastValue(cx, *s.value);
      flushSizes(cx, statements);
      is_good = *value != Bad;
    } else if ((is_good = item(cx, s, statements)) && value && is_last && s.kind != StmtKind::Declaration) {
      // The value can be behind a label; without one it is a statement like the others.
      const NodeId last = statements.back();
      if (isExpression(cx.node(last).kind)) {
        *value = last;
        statements.pop_back();
      } else if (std::exchange(state.last_value, nullptr)) {
        NodeId label = last;
        while (!isExpression(cx.node(cx.node(label).a).kind))
          label = cx.node(label).a;
        const NodeId null = u.classes.statement(cx, NodeKind::Null, cx.locOf(last));
        *value = std::exchange(cx.node(label).a, null);
      }
    }
    if (is_good)
      continue;
    is_valid = false;
    // The next statement can have an error of its own.
    if (!Classes::goOn(cx) || std::exchange(state.is_cut, false))
      break;
  }
  // They are not visible outside, but the function has to check them.
  for (size_t i = num_outer_labels; i != state.local_labels.size(); ++i)
    state.labels.push_back({nullptr, state.local_labels[i].second});
  state.local_labels.resize(num_outer_labels);
  if (!is_valid)
    return Bad;
  return labelled(cx, u.classes.block(cx, statements, scope, loc, cx.base[b.extent.last].loc), first_label);
}

template <class F> NodeId Statements::scoped(const Cx &cx, SourceLoc loc, F fn) {
  const uint32_t first_label = cx.state->num_labels;
  const BlockScope scope(*cx.state);
  SmallVector<NodeId> statements;
  if (!fn(statements))
    return Bad;
  if (statements.size() == 1 && !cx.node(statements[0]).is(NodeKind::Declare))
    return statements[0];
  return labelled(cx, u.classes.block(cx, statements, scope.number, loc), first_label);
}

NodeId Statements::controlled(const Cx &cx, const StmtTree &s) {
  if (s.kind == StmtKind::Block)
    return check(cx, s);
  return scoped(cx, cx.loc(s.extent), [&](SmallVector<NodeId> &out) { return item(cx, s, out); });
}

NodeId Statements::statementExpression(const Cx &cx, const StmtTree &block, SourceLoc loc) {
  BodyState &state = *cx.state;
  // In a class or the bound of an array: the body is only that of the expression.
  if (state.body.scopes.empty())
    state.body.scopes.push({0, 0});
  NodeId value = NodeId::None, statements;
  const size_t first_node = cx.body().nodes.size();
  // The full-expressions in it do not end the one around it.
  const unsigned outer_temporaries = std::exchange(state.num_temporaries, 0);
  // Its declarations do not evaluate the bounds of the one around it.
  SmallVector<NodeId> sizes = std::exchange(state.pending_sizes, {});
  {
    const BlockScope scope(state);
    protect(state);
    statements = blockItems(cx, block, scope.number, &value);
  }
  state.num_temporaries += outer_temporaries;
  flushSizes(cx, sizes);
  state.pending_sizes = std::move(sizes);
  if (statements == Bad)
    return Bad;
  if (value != NodeId::None) {
    const QualType type = cx.typeOf(value);
    value = type->isRecord() && u.options.lang.isCXX()
                ? u.init.convertCopy(cx, type.unqualified(), value, "copying", loc)
                : u.nodes.rvalue(cx, value);
    if (value == Bad)
      return Bad;
  } else {
    // Without a statement that has an error, it could have a value.
    for (size_t i = first_node; i != cx.body().nodes.size(); ++i)
      if (isOpen(cx, NodeId(i)))
        return u.nodes.open(cx, loc);
  }
  const QualType type = value == NodeId::None ? u.types.voidType() : cx.typeOf(value).unqualified();
  cx.body().has_statement_expression = true;
  return u.nodes.add(cx, NodeKind::StatementExpr, type, loc, statements, value);
}

NodeId Statements::check(const Cx &cx, const StmtTree &s) {
  BodyState &state = *cx.state;
  const SourceLoc loc = cx.loc(s.extent);
  switch (s.kind) {
  case StmtKind::Null: {
    // clang does not check the place of [[fallthrough]] in system headers. libc++ relies on that in <variant>.
    if (s.is_fallthrough && !u.diags.sources.isSystem(loc) && !checkFallthrough(cx, s))
      return Bad;
    if (s.body && check(cx, *s.body) == Bad)
      return Bad;
    // The operand of [[assume(x)]] is checked and captures variables, but is not evaluated.
    if (const NodeId e = s.value ? loopCondition(cx, *s.value) : NodeId::None; e == Bad || (s.value && isOpen(cx, e)))
      return e;
    const NodeId n = u.classes.statement(cx, NodeKind::Null, loc);
    cx.node(n).extra = s.is_fallthrough;
    return n;
  }
  case StmtKind::Expression: {
    if (s.value == state.last_value)
      return lastValue(cx, *s.value);
    const NodeId e = u.exprs.check(cx, *s.value);
    if (e != Bad && !u.options.lang.isCXX())
      return !cx.typeOf(e)->isRecord() || u.nodes.requireComplete(cx, cx.typeOf(e), cx.locOf(e)) ? e : Bad;
    return e == Bad || isOpen(cx, e) ? e : u.init.fullExpression(cx, u.nodes.toVoid(cx, e));
  }
  case StmtKind::Declaration: {
    SmallVector<NodeId> statements;
    return declarations(cx, s.decls, statements) ? u.classes.block(cx, statements, state.scope, loc) : Bad;
  }
  case StmtKind::Block: {
    const BlockScope scope(state);
    return blockItems(cx, s, scope.number, nullptr);
  }
  case StmtKind::If:
    return ifStatement(cx, s, loc);
  case StmtKind::Switch:
    return switchStatement(cx, s, loc);
  case StmtKind::While:
    return whileStatement(cx, s, loc);
  case StmtKind::Do: {
    const uint32_t first_label = state.num_labels;
    ++state.num_loops;
    const NodeId b = u.nodes.orOpen(cx, controlled(cx, *s.body), loc);
    --state.num_loops;
    const NodeId c = b == Bad ? Bad : loopCondition(cx, *s.value);
    return c == Bad ? Bad : labelled(cx, u.classes.statement(cx, NodeKind::Do, loc, b, c), first_label);
  }
  case StmtKind::For:
    return forStatement(cx, s, loc);
  case StmtKind::RangeFor:
    return rangeFor(cx, s, loc);
  case StmtKind::Expansion:
    return expansion(cx, s, loc);
  case StmtKind::Case:
  case StmtKind::Default:
    return caseStatement(cx, s, loc);
  case StmtKind::Label: {
    Label *label = labelNamed(cx, s.word, loc, /*is_use=*/false);
    if (state.expansion && std::none_of(state.local_labels.begin() + state.expansion->num_labels,
                                        state.local_labels.end(), [&](const auto &l) { return l.second == label; }))
      return cx.fail(loc, "labels are not allowed in expansion statements");
    if (label->is_defined)
      return cx.fail(loc, "redefinition of label '" + std::string(s.word->name) + "'");
    label->is_defined = true;
    label->loc = loc;
    label->scope = state.scope;
    label->region = state.region;
    markBypassed(state, label->first_goto);
    ++state.num_labels;
    const NodeId part = labelledPart(cx, s, loc);
    if (part == Bad)
      return Bad;
    const NodeId r = u.classes.statement(cx, NodeKind::LabelStatement, loc, part);
    cx.node(r).decl = label;
    cx.node(r).flags |= Node::HasLabel;
    return r;
  }
  case StmtKind::Goto:
  case StmtKind::IndirectGoto:
    return gotoStatement(cx, s, loc);
  case StmtKind::Break:
  case StmtKind::Continue: {
    const bool is_break = s.kind == StmtKind::Break;
    if (!state.num_loops && !(is_break && !state.switches.empty()))
      return cx.fail(loc, is_break ? "'break' statement not in loop or switch statement"
                                   : "'continue' statement not in loop statement");
    return u.classes.statement(cx, is_break ? NodeKind::Break : NodeKind::Continue, loc);
  }
  case StmtKind::CoReturn:
    return u.coroutines.coReturn(cx, s.value, loc);
  case StmtKind::Return: {
    if (cx.body().coroutine && !std::exchange(cx.state->has_wrong_return, true)) {
      cx.fail(loc, "return statement not allowed in coroutine; did you mean 'co_return'?");
      if (!cx.errors->goOn())
        return Bad;
    }
    const NodeId e = s.value ? u.exprs.check(cx, *s.value) : NodeId::None;
    const NodeId n = e == Bad ? Bad : returnValue(cx, e, loc);
    return s.is_must_tail && n != Bad ? tailCall(cx, s, e, n, loc) : n;
  }
  case StmtKind::Try:
    return tryStatement(cx, s, loc);
  case StmtKind::Asm:
    return asmStatement(cx, *s.assembly, loc);
  case StmtKind::LoopHint:
    return loopHints(cx, s), check(cx, *s.body);
  }
  return cx.unsupported(loc, "statement");
}

//===----------------------------------------------------------------------===//
// Conditions
//===----------------------------------------------------------------------===//

// What is in front of a condition or a range, with its semicolon.
bool Statements::initStatement(const Cx &cx, const StmtTree *s, SmallVector<NodeId> &out) {
  if (!s || s->kind == StmtKind::Null)
    return true;
  if (!u.options.lang.isCXX() && s->kind == StmtKind::Expression) {
    const NodeId e = u.nodes.toVoid(cx, u.exprs.check(cx, *s->value));
    if (e != Bad)
      out.push_back(e);
    return e != Bad;
  }
  return item(cx, *s, out);
}

NodeId Statements::conditionOf(const Cx &cx, NodeId e, bool is_switch) {
  if (e == Bad || isOpen(cx, e))
    return e;
  return u.init.fullExpression(cx, is_switch ? u.operators.contextualInteger(cx, e, /*is_switch=*/true)
                                             : u.init.contextualBool(cx, e));
}

// The value; a declaration goes to `out`.
NodeId Statements::condition(const Cx &cx, const StmtTree &s, bool is_switch, SmallVector<NodeId> &out) {
  if (!u.options.lang.isCXX() && !s.condition.variable) {
    if (!s.condition.value)
      return cx.fail(cx.loc(s.extent), "expected expression");
    return is_switch ? u.nodes.orOpen(cx, u.nodes.rvalue(cx, u.exprs.check(cx, *s.condition.value)), cx.loc(s.extent))
                     : loopCondition(cx, *s.condition.value);
  }
  NodeId e;
  if (DeclTree *d = s.condition.variable) {
    const SourceLoc loc = cx.loc(d->extent);
    if (d->kind == DeclTreeKind::Binding) {
      Decision decision{s, is_switch};
      return u.nodes.orOpen(
          cx, bind(cx, *as<BindingTree>(d), NodeId::None, &out, nullptr, &decision) ? decision.value : Bad, loc);
    }
    auto &t = *as<VariableTree>(d);
    if (t.style == InitStyle::None || t.style == InitStyle::Direct)
      return cx.fail(loc, t.style == InitStyle::Direct
                              ? "variable declaration in condition cannot have a parenthesized initializer"
                              : "variable declaration in condition must have an initializer");
    Var *v = declareVariable(cx, t);
    if (!v)
      return u.nodes.orOpen(cx, Bad, loc);
    if (v->type->isArray())
      return cx.fail(loc, "an array type is not allowed here");
    if (v->type->isFunction())
      return cx.fail(loc, "a function type is not allowed here");
    if (!initializeVariable(cx, *v, t, NodeId::None, out))
      return u.nodes.orOpen(cx, Bad, loc);
    e = u.operators.nameVariable(cx, *v, loc);
    if (!u.options.lang.isCXX() && e != Bad)
      return is_switch ? u.nodes.rvalue(cx, e) : u.nodes.condition(cx, e);
  } else {
    e = u.operators.resolveName(cx, u.exprs.check(cx, *s.condition.value));
  }
  return u.nodes.orOpen(cx, conditionOf(cx, e, is_switch), cx.loc(s.extent));
}

// That of "do".
NodeId Statements::loopCondition(const Cx &cx, const ExprTree &tree) {
  const NodeId e = u.exprs.check(cx, tree);
  if (!u.options.lang.isCXX() && e != Bad && !isOpen(cx, e))
    return u.nodes.orOpen(cx, u.exprs.withSizes(cx, u.nodes.condition(cx, e), 0), cx.loc(tree.extent));
  return e == Bad || isOpen(cx, e) ? u.nodes.orOpen(cx, e, cx.loc(tree.extent))
                                   : u.init.fullExpression(cx, u.init.contextualBool(cx, e));
}

NodeId Statements::ifStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  if (s.is_consteval) {
    auto part = [&](const StmtTree &b, bool is_known) {
      Cx inner = cx;
      inner.is_immediate |= is_known;
      const uint32_t outer_region = state.region;
      protect(state);
      const NodeId n = controlled(inner, b);
      state.region = outer_region;
      return n;
    };
    const uint32_t first_label = state.num_labels;
    const QualType type = u.types.get(TypeKind::Bool);
    NodeId c = u.builtins.builtinNode(cx, Builtin::is_constant_evaluated, type, {}, loc);
    if (s.is_negated)
      c = u.nodes.add(cx, NodeKind::LogicalNot, type, loc, c);
    const NodeId a = part(*s.body, !s.is_negated);
    const NodeId b = a != Bad && s.other ? part(*s.other, s.is_negated) : NodeId::None;
    return anyBad(a, b) ? Bad : labelled(cx, u.classes.statement(cx, NodeKind::If, loc, c, a, b), first_label);
  }
  return scoped(cx, loc, [&](SmallVector<NodeId> &out) {
    if (!initStatement(cx, s.init, out))
      return false;
    const uint32_t first_label = state.num_labels;
    const NodeId c = condition(cx, s, false, out);
    if (c == Bad)
      return false;
    if (s.is_constexpr && !isOpen(cx, c)) {
      __int128 value = 0;
      if (!u.constants.constantInteger(cx, c, value))
        return u.constants.failTo(cx, loc, "constexpr if condition is not a constant expression");
      protect(state);
      const StmtTree *taken = value ? s.body : s.other, *other = value ? s.other : s.body;
      if (!value && !discarded(cx, *other))
        return false;
      out.push_back(taken ? controlled(cx, *taken) : u.classes.statement(cx, NodeKind::Null, loc));
      return out.back() != Bad && (!value || !other || discarded(cx, *other));
    }
    // Behind an error in the condition nobody knows what an instance needs.
    Cx inner = cx;
    inner.is_discarded |= s.is_constexpr && cx.is_instance;
    const NodeId a = u.nodes.orOpen(cx, controlled(inner, *s.body), loc);
    const NodeId b = a != Bad && s.other ? controlled(inner, *s.other) : NodeId::None;
    if (anyBad(a, b))
      return false;
    const NodeId n = u.classes.statement(cx, NodeKind::If, loc, c, a, b);
    const Likelihood other = s.other ? opposite(s.other->likelihood) : Likelihood::Unknown;
    if (s.body->likelihood == Likelihood::Unknown || other == Likelihood::Unknown || s.body->likelihood == other)
      cx.node(n).extra = uint16_t(std::max(s.body->likelihood, other));
    out.push_back(labelled(cx, n, first_label));
    return true;
  });
}

// Reads code that is not used, for its errors.
template <class F> bool Statements::unused(const Cx &cx, SourceLoc loc, F read) {
  if (!u.options.reads_all || !cx.function() || cx.is_instance || Classes::isInTemplate(*cx.function()) ||
      u.diags.sources.isChecked(loc))
    return true;
  Cx inner = cx;
  inner.is_discarded = true;
  const uint32_t first_node = cx.body().nodes.size();
  const uint32_t num_returned = cx.state->returned.size();
  const bool is_valid = read(inner);
  u.operators.markUnevaluated(cx, first_node);
  cx.state->returned.shrink(std::min(cx.state->returned.size(), num_returned));
  return is_valid;
}

// The statement that "if constexpr" does not take is only looked at for its errors, and not at all in an instance.
bool Statements::discarded(const Cx &cx, const StmtTree &s) {
  cx.state->has_discarded = true;
  return unused(cx, cx.loc(s.extent), [&](const Cx &inner) { return controlled(inner, s) != Bad; });
}

//===----------------------------------------------------------------------===//
// Switches and labels
//===----------------------------------------------------------------------===//

NodeId Statements::switchStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  return scoped(cx, loc, [&](SmallVector<NodeId> &out) {
    if (!initStatement(cx, s.init, out))
      return false;
    const uint32_t first_label = state.num_labels;
    NodeId c = condition(cx, s, true, out);
    if (c == Bad)
      return false;
    const QualType type = isOpen(cx, c) ? u.types.intType() : cx.typeOf(c);
    if (!type->isInteger())
      return cx.failTo(loc, "statement requires expression of integer type ('" + u.print(type) + "' invalid)");
    // The labels of a scoped enumeration have its type.
    const bool is_scoped = type->isEnum() && type->enumeration->is_scoped;
    if (!isOpen(cx, c))
      c = is_scoped ? u.nodes.cast(cx, c, underlying(type)) : u.nodes.promote(cx, c);
    if (!u.options.lang.isCXX())
      c = u.exprs.withSizes(cx, c, 0);
    if (c == Bad)
      return false;
    const QualType promoted = isOpen(cx, c) ? type : cx.typeOf(c);
    state.switches.push({promoted,
                         isOpen(cx, c) ? cx.typeOf(c)
                         : is_scoped   ? type
                                       : promoted,
                         NodeId::None, NodeId::None, false, state.region, cx.base + s.body->extent.last,
                         cx.body().nodes.size()});
    const NodeId b = controlled(cx, *s.body);
    const bool cases_ok = isOpen(cx, c) || ((b != Bad || cx.errors->goOn()) && checkCases(cx));
    const bool is_valid = b != Bad && cases_ok;
    const NodeId first = state.switches.back().first_case;
    state.switches.pop();
    if (!is_valid)
      return false;
    out.push_back(labelled(cx, u.classes.statement(cx, NodeKind::Switch, loc, c, b, first), first_label));
    return true;
  });
}

// Reports values of the innermost switch that come twice.
bool Statements::checkCases(const Cx &cx) {
  struct Range {
    __int128 low, high;
    SourceLoc loc;
  };
  std::vector<Range> ranges;
  for (NodeId i = cx.state->switches.back().first_case; i != NodeId::None; i = cx.node(i).d) {
    const Node n = cx.node(i);
    __int128 low = 0, high = 0;
    // Each instance looks at all; outside a template an open value is from a prior error.
    if ((n.b != NodeId::None && isOpen(cx, n.b)) || (n.c != NodeId::None && isOpen(cx, n.c))) {
      if (cx.env && cx.env->open)
        return true;
      continue;
    }
    if (n.b == NodeId::None || !u.constants.constantInteger(cx, n.b, low))
      continue;
    high = low;
    if (n.c != NodeId::None && !u.constants.constantInteger(cx, n.c, high))
      continue;
    if (low <= high)
      ranges.push_back({low, high, n.loc});
  }
  std::ranges::sort(ranges, {}, &Range::low);
  const Range *last = nullptr;
  bool ok = true;
  for (const Range &r : ranges) {
    // Of a value and a range, the range is reported.
    const bool is_range = r.low != r.high, was_range = last && last->low != last->high;
    if (last && r.low <= last->high) {
      ok = false;
      cx.fail(is_range == was_range ? std::max(r.loc, last->loc)
              : is_range            ? r.loc
                                    : last->loc,
              "duplicate case value '" + decimal(r.low) + "'");
      if (!cx.errors->goOn())
        return false;
    }
    if (!last || r.high > last->high)
      last = &r;
  }
  return ok;
}

// A converted constant expression.
NodeId Statements::caseValue(const Cx &cx, const ExprTree &tree) {
  const SourceLoc loc = cx.loc(tree.extent);
  const QualType type = cx.state->switches.back().type, to = cx.state->switches.back().condition_type;
  if (!u.options.lang.isCXX()) {
    __int128 value = 0;
    return u.exprs.constant(cx, tree, value, "case value") ? u.nodes.constant(cx, value, type, loc) : Bad;
  }
  NodeId e = u.exprs.check(cx, tree);
  if (e == Bad || isOpen(cx, e))
    return e;
  // The value is read even so, and a lambda need not capture the constant.
  if (to->kind == TypeKind::Dependent)
    return u.nodes.rvalue(cx, e) == Bad ? Bad : u.nodes.open(cx, loc);
  if (cx.typeOf(e)->isRecord()) {
    const Conversion c = u.overloading.userConversion(cx, e, to, /*with_explicit=*/false);
    if (cx.failed())
      return Bad;
    if (!c.function || c.is_ambiguous)
      return u.init.convertCopy(cx, to, e, "converting to", loc), Bad;
    const QualType result = c.function->type.element();
    if (!(result->isReference() ? result.element() : result)->isInteger())
      return cx.fail(loc, "conversion from '" + u.print(cx.typeOf(e)) + "' to '" + u.print(to) +
                              "' is not allowed in a converted constant expression");
    if ((e = u.operators.buildCall(cx, *c.function, e, {}, loc)) == Bad)
      return Bad;
  }
  const QualType from = cx.typeOf(e);
  const bool is_scoped = (from->isEnum() && from->enumeration->is_scoped) || to->isEnum();
  __int128 value = 0;
  if (from->isReal() && !from->isInteger())
    return cx.fail(loc, "conversion from '" + u.print(from) + "' to '" + u.print(to) +
                            "' is not allowed in a converted constant expression");
  if (!from->isInteger() || (is_scoped && !u.overloading.isSame(from.unqualified(), to.unqualified())))
    return cx.fail(loc, "value of type '" + u.print(from) + "' is not implicitly convertible to '" + u.print(to) + "'");
  if (!u.constants.constantInteger(cx, e, value))
    return u.constants.failTo(cx, loc, "case value is not a constant expression"), Bad;
  const NodeId result = u.nodes.constant(cx, value, type, loc);
  __int128 converted = 0;
  if (u.options.lang.isCXX() && !u.diags.sources.ignores(NarrowingConversions, loc) &&
      u.constants.constantInteger(cx, result, converted) && converted != value) {
    cx.fail(loc,
            "case value evaluates to " + decimal(value) + ", which cannot be narrowed to type '" + u.print(to) + "'");
    return cx.errors->goOn() ? result : Bad;
  }
  return result;
}

NodeId Statements::caseStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  const bool is_default = s.kind == StmtKind::Default;
  auto recover = [&] { return cx.errors->goOn() ? labelledPart(cx, s, loc) : Bad; };
  if (state.switches.empty()) {
    cx.fail(loc, is_default ? "'default' statement not in switch statement"
                            : "'case' statement not in switch statement");
    return recover();
  }
  if (state.expansion && state.expansion->num_switches == state.switches.size())
    return cx.fail(loc, std::string(is_default ? "'default'" : "'case'") +
                            " belongs to 'switch' outside enclosing expansion statement");
  if (state.region != state.switches.back().region) {
    cx.fail(loc, "cannot jump from switch statement to this case label");
    return recover();
  }
  NodeId low = NodeId::None, high = NodeId::None;
  if (is_default) {
    if (std::exchange(state.switches.back().has_default, true)) {
      cx.fail(loc, "multiple default labels in one switch");
      return recover();
    }
  } else {
    low = caseValue(cx, *s.value);
    if (low != Bad && s.value_end)
      high = caseValue(cx, *s.value_end);
    if (anyBad(low, high))
      return recover();
  }
  ++state.num_labels;
  markBypassed(state, state.switches.back().first_node);
  const NodeId c = u.classes.statement(cx, NodeKind::Case, loc, NodeId::None, low, high);
  BodyState::Switch &around = state.switches.back();
  if (around.last_case == NodeId::None)
    around.first_case = c;
  else
    cx.node(around.last_case).d = c;
  around.last_case = c;
  const NodeId part = labelledPart(cx, s, loc);
  if (part == Bad)
    return Bad;
  cx.node(c).a = part;
  cx.node(c).flags |= Node::HasLabel;
  return c;
}

// What is behind a label. A declaration there is the next statement of the block.
NodeId Statements::labelledPart(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  if (!s.body || s.body->kind == StmtKind::Declaration)
    return u.classes.statement(cx, NodeKind::Null, loc);
  return check(cx, *s.body);
}

Label *Statements::labelNamed(const Cx &cx, Identifier *name, SourceLoc loc, bool is_use) {
  BodyState &state = *cx.state;
  auto find = [&]() -> Label * {
    for (size_t i = state.local_labels.size(); i--;)
      if (state.local_labels[i].first == name)
        return state.local_labels[i].second;
    for (const auto &[id, label] : state.labels)
      if (id == name)
        return label;
    state.labels.push_back({name, u.create<Label>(DeclKind::Label, loc, name, {})});
    return state.labels.back().second;
  };
  Label *label = find();
  label->is_used |= is_use;
  return label;
}

NodeId Statements::labelAddress(const Cx &cx, Identifier *name, SourceLoc loc) {
  if (!cx.function())
    return cx.fail(loc, "expected a label");
  if (cx.body().coroutine)
    return cx.fail(loc, "the GNU address of label extension is not allowed in coroutines");
  Label *label = labelNamed(cx, name, loc, /*is_use=*/false);
  if (!std::exchange(label->is_address_taken, true)) {
    cx.body().taken_labels.push(label);
    label->number = cx.body().taken_labels.size();
  }
  const NodeId e = u.nodes.add(cx, NodeKind::LabelAddress, u.types.pointerTo(u.types.voidType()), loc);
  cx.node(e).decl = label;
  return e;
}

NodeId Statements::gotoStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  Label *label = s.kind == StmtKind::Goto ? labelNamed(cx, s.word, loc) : nullptr;
  if (!label) {
    auto &taken = cx.body().taken_labels;
    const size_t num_taken = taken.size();
    NodeId e = u.nodes.rvalue(cx, u.exprs.check(cx, *s.value));
    if (e != Bad && cx.node(e).is(NodeKind::LabelAddress)) {
      // "goto *&&l;" is "goto l;".
      label = const_cast<Label *>(as<Label>(cx.node(e).decl));
      label->is_used = true;
      if (taken.size() != num_taken)
        label->is_address_taken = false, taken.shrink(num_taken);
    } else {
      if (e != Bad && !isOpen(cx, e))
        e = u.init.fullExpression(cx,
                                  u.nodes.convert(cx, e, u.types.pointerTo(u.types.voidType().with(QualType::Const)),
                                                  "a computed goto needs"));
      cx.body().has_computed_goto = cx.body().has_jump_into_block = true;
      cx.state->jumps.push({nullptr, cx.state->region, loc});
      return e == Bad ? Bad : u.classes.statement(cx, NodeKind::IndirectGoto, loc, e);
    }
  }
  addJump(cx, *label, loc);
  const NodeId n = u.classes.statement(cx, NodeKind::Goto, loc);
  cx.node(n).decl = label;
  return n;
}

//===----------------------------------------------------------------------===//
// Loops
//===----------------------------------------------------------------------===//

// The condition declares a variable: it is made and destroyed in each iteration.
NodeId Statements::loopBody(const Cx &cx, SmallVector<NodeId> &declarations, NodeId c, NodeId step,
                            const StmtTree &body, uint32_t scope, SourceLoc loc) {
  const uint32_t first_label = cx.state->num_labels;
  ++cx.state->num_loops;
  NodeId b = controlled(cx, body);
  --cx.state->num_loops;
  if (b == Bad)
    return Bad;
  // The variables of the condition live until the step is done.
  if (step != NodeId::None)
    b = labelled(cx, u.classes.statement(cx, NodeKind::LoopBody, loc, b, step), first_label);
  const NodeId leave = u.classes.statement(cx, NodeKind::Break, loc);
  declarations.push_back(u.classes.statement(cx, NodeKind::If, loc, c, b, leave));
  return u.classes.block(cx, declarations, scope, loc);
}

NodeId Statements::whileStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  const uint32_t first_label = state.num_labels;
  SmallVector<NodeId> statements;
  if (!s.condition.variable) {
    const NodeId c = condition(cx, s, false, statements);
    if (c == Bad)
      return Bad;
    ++state.num_loops;
    const NodeId b = controlled(cx, *s.body);
    --state.num_loops;
    return b == Bad ? Bad : labelled(cx, u.classes.statement(cx, NodeKind::While, loc, c, b), first_label);
  }
  const BlockScope scope(state);
  const NodeId c = condition(cx, s, false, statements);
  const NodeId b = c == Bad ? Bad : loopBody(cx, statements, c, NodeId::None, *s.body, scope.number, loc);
  if (b == Bad)
    return Bad;
  const NodeId always = u.nodes.constant(cx, 1, u.types.get(TypeKind::Bool), loc);
  return labelled(cx, u.classes.statement(cx, NodeKind::While, loc, always, b), first_label);
}

NodeId Statements::forStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  const uint32_t first_label = state.num_labels;
  const BlockScope scope(state);
  SmallVector<NodeId> statements;
  if (!initStatement(cx, s.init, statements))
    return Bad;
  const NodeId init = statements.empty()       ? NodeId::None
                      : statements.size() == 1 ? statements[0]
                                               : u.classes.block(cx, statements, scope.number, loc);
  auto step_of = [&] {
    if (!s.value)
      return NodeId::None;
    const NodeId e = u.exprs.check(cx, *s.value);
    if (!u.options.lang.isCXX() && e != Bad && !isOpen(cx, e))
      return u.nodes.orOpen(cx, u.exprs.withSizes(cx, u.nodes.toVoid(cx, e), 0), loc);
    return e == Bad || isOpen(cx, e) ? u.nodes.orOpen(cx, e, loc) : u.init.fullExpression(cx, u.nodes.toVoid(cx, e));
  };
  NodeId c = NodeId::None, step = NodeId::None, b;
  if (s.condition.variable) {
    const BlockScope body_scope(state);
    SmallVector<NodeId> body_statements;
    c = condition(cx, s, false, body_statements);
    if (c == Bad || (step = step_of()) == Bad)
      return Bad;
    b = loopBody(cx, body_statements, c, step, *s.body, body_scope.number, loc);
    c = step = NodeId::None;
  } else {
    if (s.condition.value) {
      SmallVector<NodeId> none;
      c = condition(cx, s, false, none);
    }
    if (c == Bad || (step = step_of()) == Bad)
      return Bad;
    ++state.num_loops;
    b = controlled(cx, *s.body);
    --state.num_loops;
  }
  if (b == Bad)
    return Bad;
  const NodeId n = labelled(cx, u.classes.statement(cx, NodeKind::For, loc, init, c, step, b), first_label);
  u.classes.statement(cx, NodeKind::ForScope, loc, NodeId(scope.number));
  return n;
}

// A variable that the source does not name. `type` may be deduced. Null after an error.
Var *Statements::declareHidden(const Cx &cx, QualType type, NodeId value, SourceLoc loc, SmallVector<NodeId> &out,
                               const char *constant_name) {
  if (value == Bad)
    return nullptr;
  Specifiers specifiers;
  if (constant_name)
    specifiers.storage = Storage::Static, specifiers.is_constexpr = true;
  Var *v = createInBlock(cx, specifiers, constant_name ? u.types.qualified(type, QualType::Const) : type,
                         constant_name ? u.lookup.special(constant_name) : nullptr, loc);
  Cx inner = cx;
  inner.initialized_variable = v;
  if (u.init.containsAuto(type) &&
      !u.init.deduceInitialized(inner, type, {&value, 1}, cx.node(value).is(NodeKind::BracedList), InitKind::Copy, loc))
    return nullptr;
  value = u.init.initialize(inner, type, value, InitKind::Copy, loc);
  if (value != NodeId::None)
    value = u.init.fullExpression(inner, value);
  if (value == Bad)
    return nullptr;
  v->type = type;
  // A reference can be a constant, too.
  if (constant_name || type->isReference())
    v->init = value, v->body = &cx.body();
  if (constant_name) {
    if (!u.constants.checkConstant(cx, *v))
      return nullptr;
    u.emission.defineStatic(cx, *v, loc, &out);
  } else {
    out.push_back(declareNode(cx, v, value, loc));
  }
  return v;
}

bool Statements::hasMembers(const Cx &cx, QualType type, std::string_view first, std::string_view second,
                            SourceLoc loc) {
  auto has_member = [&](std::string_view name) {
    SmallVector<Decl *> found;
    return u.lookup.findMembers(cx, as<Class>(*type->record), u.lookup.special(name), found, loc) && !found.empty();
  };
  return type->isRecord() && has_member(first) && has_member(second);
}

// begin or end of the object of a class: a member, or a function that its namespaces have.
NodeId Statements::rangeEnd(const Cx &cx, const Var &range, std::string_view name, bool is_member, SourceLoc loc) {
  const NodeId object = u.operators.nameVariable(cx, range, loc);
  if (object == Bad)
    return Bad;
  if (is_member)
    return u.operators.callNamed(cx, cx.typeOf(object), object, name, {}, loc);
  SmallVector<Decl *> found, functions;
  u.lookup.byArguments(cx, u.lookup.special(name), {&object, 1}, found);
  u.overloading.collectOverloads(found, functions);
  if (functions.empty())
    return cx.fail(loc, "invalid range expression of type '" + u.print(cx.typeOf(object)) + "'; no viable '" +
                            std::string(name) + "' function available");
  Function *f = u.overloading.resolve(cx, functions, NodeId::None, {&object, 1}, {}, false, name, loc);
  return f ? u.operators.buildCall(cx, *f, NodeId::None, {&object, 1}, loc) : Bad;
}

// Reads the loop only for its errors: its range is not known, or is empty.
bool Statements::openLoop(const Cx &cx, const StmtTree &s) {
  if (s.decls[0]->kind != DeclTreeKind::Variable)
    return true;
  const BlockScope scope(*cx.state);
  Var *const v = declareVariable(cx, *as<VariableTree>(s.decls[0]));
  if (!v)
    return false;
  if (u.init.containsAuto(v->type))
    v->type = u.types.get(TypeKind::Dependent);
  ++cx.state->num_loops;
  const NodeId body = controlled(cx, *s.body);
  --cx.state->num_loops;
  return body != Bad;
}

// `value`: an element of the range, or None if the declaration has it as its initializer.
bool Statements::loopVariable(const Cx &cx, DeclTree &d, NodeId value, SmallVector<NodeId> &out) {
  if (value == Bad)
    return false;
  if (d.kind == DeclTreeKind::Binding)
    return bind(cx, *as<BindingTree>(&d), value, &out);
  auto &t = *as<VariableTree>(&d);
  Var *const v = declareVariable(cx, t);
  return v && initializeVariable(cx, *v, t, value, out);
}

// C++23: all temporaries of the range live as long as the loop.
static void extendTemporaries(const Cx &cx, uint32_t first_node) {
  for (uint32_t i = first_node; i != cx.body().nodes.size(); ++i)
    if (const Node &n = cx.node(NodeId(i)); n.is(NodeKind::CompoundLiteral) && !(n.flags & Node::Unevaluated))
      if (auto *v = const_cast<Variable *>(as<Variable>(n.decl)); v->is_temporary && v->is_local)
        v->is_extended = true;
}

std::pair<NodeId, NodeId> Statements::rangeEnds(const Cx &cx, const Var &range, SourceLoc loc) {
  const QualType type = range.type->isReference() ? range.type.element() : range.type;
  if (type->isArray()) {
    if (type->is_unbounded)
      return {cx.unsupported(loc, "range-based for over an array of unknown size"), Bad};
    const NodeId begin = u.nodes.rvalue(cx, u.operators.nameVariable(cx, range, loc));
    const NodeId first = u.nodes.rvalue(cx, u.operators.nameVariable(cx, range, loc));
    return {begin, u.nodes.pointerAdd(cx, first, u.nodes.countOf(cx, type, loc), false, loc)};
  }
  if (!u.nodes.requireComplete(cx, type, loc))
    return {Bad, Bad};
  if (type->isArithmetic() && !type->isEnum())
    return {
        cx.fail(loc, "invalid range expression of type '" + u.print(type) + "'; no viable 'begin' function available"),
        Bad};
  const bool is_member = hasMembers(cx, type, "begin", "end", loc);
  const NodeId begin = rangeEnd(cx, range, "begin", is_member, loc);
  return {begin, begin == Bad ? Bad : rangeEnd(cx, range, "end", is_member, loc)};
}

NodeId Statements::rangeFor(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  return scoped(cx, loc, [&](SmallVector<NodeId> &out) {
    const uint32_t first_label = state.num_labels;
    if (!initStatement(cx, s.init, out))
      return false;
    const uint32_t first_node = cx.body().nodes.size();
    // The range is read first: the declaration can take its type from it.
    const NodeId range = u.nodes.orOpen(cx, u.operators.resolveName(cx, u.exprs.check(cx, *s.value)), loc);
    if (range == Bad)
      return false;
    if (isOpen(cx, range)) {
      // The body can have errors, too.
      if (u.hasErrors() || cx.is_discarded)
        openLoop(cx, s);
      out.push_back(range);
      return true;
    }
    const Var *object = declareHidden(cx, u.types.referenceTo(u.types.get(TypeKind::Auto), true), range, loc, out);
    if (!object)
      return false;
    if (u.since(LangOptions::CXX23))
      extendTemporaries(cx, first_node);
    const auto [begin, end] = rangeEnds(cx, *object, loc);
    const QualType automatic = u.types.get(TypeKind::Auto);
    const Var *first = anyBad(begin, end) ? nullptr : declareHidden(cx, automatic, begin, loc, out);
    const Var *last = first ? declareHidden(cx, automatic, end, loc, out) : nullptr;
    if (!last)
      return false;
    const NodeId a = u.operators.nameVariable(cx, *first, loc), b = u.operators.nameVariable(cx, *last, loc);
    const NodeId differs = u.operators.binaryOperator(cx, Tok::ExclaimEqual, a, b, loc);
    const NodeId c = u.init.fullExpression(cx, u.init.contextualBool(cx, differs));
    if (c == Bad)
      return false;
    const NodeId next = u.operators.updateCXX(cx, Tok::PlusPlus, u.operators.nameVariable(cx, *first, loc), loc, false);
    const NodeId step = u.init.fullExpression(cx, u.nodes.toVoid(cx, next));
    if (step == Bad)
      return false;
    const uint32_t outer = state.scope, scope = state.body.scopes.push({outer, state.body.scopes[outer].depth + 1});
    state.scope = scope;
    ++state.num_loops;
    const NodeId body = scoped(cx, loc, [&](SmallVector<NodeId> &statements) {
      const NodeId element = u.operators.unaryCXX(cx, Tok::Star, u.operators.nameVariable(cx, *first, loc), loc);
      if (!loopVariable(cx, *s.decls[0], element, statements))
        return false;
      if (u.references && s.value->extent.first)
        u.references->placeElement(cx, loc, cx.loc({.at = s.value->extent.first - 1}));
      statements.push_back(controlled(cx, *s.body));
      return statements.back() != Bad;
    });
    --state.num_loops;
    state.scope = outer;
    if (body == Bad)
      return false;
    out.push_back(labelled(cx, u.classes.statement(cx, NodeKind::For, loc, NodeId::None, c, step, body), first_label));
    u.classes.statement(cx, NodeKind::ForScope, loc, NodeId(scope));
    return true;
  });
}

//===----------------------------------------------------------------------===//
// Expansion statements
//===----------------------------------------------------------------------===//

// Whether the elements are those between begin and end. Otherwise they are what a structured binding would name.
bool Statements::isIterable(const Cx &cx, NodeId range, SourceLoc loc) {
  const QualType type = cx.typeOf(range);
  if (!type->isRecord() && !type->isEnum())
    return false;
  if (hasMembers(cx, type, "begin", "end", loc))
    return true;
  Errors quiet(u);
  Cx attempt = cx;
  attempt.errors = &quiet;
  const NodeId object = u.nodes.opaque(cx, type, loc);
  cx.node(object).flags |= Node::LValue;
  // CWG3123: one that the object can be the argument of.
  auto is_found = [&](std::string_view name) {
    SmallVector<Decl *> found, functions;
    SmallVector<Candidate> candidates;
    u.lookup.byArguments(attempt, u.lookup.special(name), {&object, 1}, found);
    u.overloading.collectOverloads(found, functions);
    u.overloading.addCandidates(attempt, functions, NodeId::None, {&object, 1}, {}, /*with_explicit=*/true, candidates);
    return !candidates.empty();
  };
  return is_found("begin") && is_found("end");
}

bool Statements::rangeSize(const Cx &cx, const Var &range, size_t &size, SourceLoc loc) {
  const uint32_t first_node = cx.body().nodes.size();
  const QualType automatic = u.types.get(TypeKind::Auto);
  NodeId block, value;
  {
    const BlockScope scope(*cx.state);
    SmallVector<NodeId> statements;
    const auto [begin, end] = rangeEnds(cx, range, loc);
    const Var *first = anyBad(begin, end) ? nullptr : declareHidden(cx, automatic, begin, loc, statements);
    const Var *last = first ? declareHidden(cx, automatic, end, loc, statements) : nullptr;
    if (!last)
      return false;
    const QualType type = u.types.get(TypeKind::Long);
    const Var *count = declareHidden(cx, type, u.nodes.constant(cx, 0, type, loc), loc, statements);
    auto name = [&](const Var *v) { return u.operators.nameVariable(cx, *v, loc); };
    auto next = [&](const Var *v) {
      return u.init.fullExpression(cx,
                                   u.nodes.toVoid(cx, u.operators.updateCXX(cx, Tok::PlusPlus, name(v), loc, false)));
    };
    const NodeId differs = u.operators.binaryOperator(cx, Tok::ExclaimEqual, name(first), name(last), loc);
    const NodeId c = u.init.fullExpression(cx, u.init.contextualBool(cx, differs));
    const NodeId steps[] = {next(first), next(count)};
    if (c == Bad || anyBad(steps[0], steps[1]))
      return false;
    const NodeId body = u.classes.block(cx, steps, scope.number, loc);
    statements.push_back(u.classes.statement(cx, NodeKind::While, loc, c, body));
    block = u.classes.block(cx, statements, scope.number, loc);
    value = u.nodes.rvalue(cx, name(count));
  }
  const NodeId whole = u.nodes.add(cx, NodeKind::StatementExpr, cx.typeOf(value), loc, block, value);
  __int128 number = 0;
  const bool is_known = u.constants.constantInteger(cx, whole, number);
  size = number;
  u.operators.markUnevaluated(cx, first_node);
  return is_known || u.constants.failTo(cx, loc, "expansion size is not a constant expression");
}

// The elements of a list in braces, each with the declaration that it is the initializer of.
bool Statements::listElements(const Cx &cx, const StmtTree &s, Elements &elements) {
  auto add = [&](ExprTree *e, int32_t pack_index) {
    auto with_value = [&](const auto &t) -> DeclTree * {
      auto *const own = u.arena.create<std::remove_cvref_t<decltype(t)>>(t);
      own->style = InitStyle::Copy, own->init = u.arena.copy(std::span<ExprTree *const>(&e, 1));
      return own;
    };
    DeclTree *const d = s.decls[0];
    elements.values.push_back(
        {d->kind == DeclTreeKind::Binding ? with_value(*as<BindingTree>(d)) : with_value(*as<VariableTree>(d)),
         pack_index});
  };
  for (ExprTree *e : s.value->list()) {
    if (e->kind != ExprKind::Expansion) {
      add(e, cx.pack_index);
      continue;
    }
    Templates::PackShape shape;
    if (!u.templates.shapeOf(cx, {.value = e->a()}, shape, cx.loc(e->extent)))
      return false;
    elements.is_open |= shape.is_open || std::ranges::any_of(shape.expansions, std::identity());
    for (size_t i = 0; i != shape.expansions.size(); ++i)
      add(e->a(), int32_t(i));
  }
  elements.size = elements.values.size();
  return true;
}

// The elements between begin and end, or those that a structured binding would name.
bool Statements::rangeElements(const Cx &cx, const StmtTree &s, Elements &elements, SmallVector<NodeId> &out) {
  const SourceLoc loc = cx.loc(s.value->extent);
  const uint32_t first_node = cx.body().nodes.size();
  const NodeId range = u.nodes.orOpen(cx, u.operators.resolveName(cx, u.exprs.check(cx, *s.value)), loc);
  if (range == Bad)
    return false;
  if (isOpen(cx, range)) {
    out.push_back(range);
    return elements.is_open = true;
  }
  const Node value = cx.node(range);
  elements.is_lvalue = value.isLValue() && !value.isXValue();
  const DeclTree &d = *s.decls[0];
  elements.is_constexpr =
      (d.kind == DeclTreeKind::Binding ? as<BindingTree>(&d)->specifiers : as<VariableTree>(&d)->specifiers)
          ->is_constexpr;
  if (isIterable(cx, range, loc)) {
    const QualType type = value.isLValue() ? u.types.referenceTo(value.type, value.isXValue()) : value.type;
    const Var *const object = declareHidden(cx, type, range, loc, out, elements.is_constexpr ? "__range" : nullptr);
    extendTemporaries(cx, first_node);
    const NodeId begin = object ? rangeEnds(cx, *object, loc).first : Bad;
    elements.begin =
        declareHidden(cx, u.types.get(TypeKind::Auto), begin, loc, out, elements.is_constexpr ? "__begin" : nullptr);
    return elements.begin && rangeSize(cx, *object, elements.size, loc);
  }
  if (value.type->isRecord() && value.type->record->is_lambda)
    return cx.failTo(loc, "cannot expand lambda closure type");
  // auto &&[...parts] = range;
  auto type = [&](TypeTreeKind kind, TypeTree *element) {
    auto *t = u.arena.create<TypeTree>();
    t->kind = kind, t->extent = s.value->extent, t->element = element, t->builtin = TypeKind::Auto;
    return t;
  };
  auto *const parts = u.arena.create<Symbol>();
  parts->kind = SymbolKind::Variable, parts->name = u.lookup.special("__part"), parts->is_pack = true;
  auto *const specifiers = u.arena.create<Specifiers>();
  specifiers->is_constexpr = elements.is_constexpr;
  auto *const binding = u.arena.create<BindingTree>();
  binding->extent = s.value->extent, binding->base = d.base;
  binding->specifiers = specifiers;
  binding->type = type(TypeTreeKind::RValueReference, type(TypeTreeKind::Auto, nullptr));
  binding->names = u.arena.copy(std::span<Symbol *const>(&parts, 1));
  binding->places = u.arena.copy(std::span<const uint32_t>(&s.value->extent.at, 1));
  if (!bind(cx, *binding, range, &out))
    return false;
  extendTemporaries(cx, first_node);
  elements.parts = as<PackDecl>(*parts->entity).elements;
  elements.size = elements.parts.size();
  return true;
}

// The value of the loop variable for one element, or None if its declaration has it.
NodeId Statements::elementValue(const Cx &cx, const Elements &elements, size_t i, SourceLoc loc,
                                SmallVector<NodeId> &out) {
  if (!elements.values.empty())
    return NodeId::None;
  if (!elements.begin) {
    const auto &part = as<Var>(*elements.parts[i]);
    const NodeId e = u.operators.nameVariable(cx, part, loc);
    const QualType type = part.rare->tuple_element ? part.rare->tuple_element : part.type;
    if (e == Bad || elements.is_lvalue || type->isLValueReference())
      return e;
    if (u.init.isBitField(cx, e))
      return u.nodes.rvalue(cx, e);
    return u.operators.castCXX(cx, e, u.types.referenceTo(type->isReference() ? type.element() : type, true), loc);
  }
  // auto it = begin + decltype(begin - begin){i};
  auto begin = [&](const Cx &c) { return u.operators.nameVariable(c, *elements.begin, loc); };
  const Cx unevaluated = cx.unevaluated();
  const NodeId distance =
      u.operators.binaryOperator(unevaluated, Tok::Minus, begin(unevaluated), begin(unevaluated), loc);
  if (distance == Bad)
    return Bad;
  const NodeId number = u.nodes.constant(cx, i, u.types.get(TypeKind::Long), loc);
  const NodeId index = u.operators.castCXX(cx, number, cx.typeOf(distance).unqualified(), loc);
  const NodeId sum = index == Bad ? Bad : u.operators.binaryOperator(cx, Tok::Plus, begin(cx), index, loc);
  const Var *const it =
      declareHidden(cx, u.types.get(TypeKind::Auto), sum, loc, out, elements.is_constexpr ? "__iter" : nullptr);
  return it ? u.operators.unaryCXX(cx, Tok::Star, u.operators.nameVariable(cx, *it, loc), loc) : Bad;
}

// A copy of the body for each element, in a loop that never repeats: a break leaves that.
NodeId Statements::expansion(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  const ExpansionTree &tree = *s.expansion;
  auto enter = [&](const Cx &cx, const Env *args) {
    Env &env = u.envs.emplace_back(Env::OfFrame);
    env.outer = args, env.open = args->open;
    env.frame = u.arena.create<Frame>(Frame{tree.function, cx.function(), u.arena.array<Decl *>(tree.num_slots),
                                            tree.first_slot, /*is_element=*/true});
    Cx inner = cx;
    inner.env = &env;
    return inner;
  };
  return scoped(cx, loc, [&](SmallVector<NodeId> &out) {
    const uint32_t first_label = state.num_labels;
    if (!initStatement(cx, s.init, out))
      return false;
    Elements elements;
    if (!(s.value->kind == ExprKind::BracedList ? listElements(cx, s, elements) : rangeElements(cx, s, elements, out)))
      return false;

    const BodyState::Expansion own{state.switches.size(), state.local_labels.size()};
    const auto *const outer = std::exchange(state.expansion, &own);
    auto read_open = [&](const Cx &cx) { return openLoop(enter(cx, u.templates.open(cx.env, tree.depth)), s); };
    bool is_valid = true;
    SmallVector<NodeId> copies;
    if (elements.is_open) {
      if (u.hasErrors() || cx.is_discarded)
        read_open(cx);
      out.push_back(u.nodes.open(cx, loc));
    } else if (!elements.size) {
      is_valid = unused(cx, loc, read_open);
    }
    for (size_t i = 0; i != elements.size && !elements.is_open; ++i) {
      TemplateArg index;
      index.kind = TemplateArg::Integer, index.type = u.types.sizeType(), index.value = i;
      Cx inner = enter(cx, u.templates.bind(cx.env, tree.depth, {&index, 1}));
      inner.is_instance = true;
      const uint32_t first_label = state.num_labels;
      ++state.num_loops;
      const NodeId body = scoped(inner, loc, [&](SmallVector<NodeId> &statements) {
        const NodeId value = elementValue(inner, elements, i, loc, statements);
        const auto &[d, pack_index] =
            elements.values.empty() ? std::pair(s.decls[0], cx.pack_index) : elements.values[i];
        if (!loopVariable(inner.withPack(pack_index), *d, value, statements))
          return false;
        statements.push_back(controlled(inner, *s.body));
        return statements.back() != Bad;
      });
      --state.num_loops;
      if (body == Bad) {
        is_valid = false;
        if (!Classes::goOn(cx))
          break;
        continue;
      }
      const NodeId end = u.classes.statement(cx, NodeKind::Null, loc);
      copies.push_back(labelled(cx, u.classes.statement(cx, NodeKind::LoopBody, loc, body, end), first_label));
    }
    state.expansion = outer;
    if (!is_valid || copies.empty())
      return is_valid;
    const NodeId never = u.nodes.constant(cx, 0, u.types.get(TypeKind::Bool), loc);
    const NodeId all = u.classes.block(cx, copies, state.scope, loc);
    out.push_back(labelled(cx, u.classes.statement(cx, NodeKind::Do, loc, all, never), first_label));
    return true;
  });
}

//===----------------------------------------------------------------------===//
// Exceptions and return
//===----------------------------------------------------------------------===//

NodeId Statements::tryStatement(const Cx &cx, const StmtTree &s, SourceLoc loc) {
  BodyState &state = *cx.state;
  const uint32_t first_label = state.num_labels, outer_region = state.region;
  const uint32_t outer_scope = std::exchange(state.try_scope, state.body.scopes.size());
  protect(state, /*has_exit=*/true);
  const NodeId b = check(cx, *s.body);
  state.region = outer_region;
  state.try_scope = outer_scope;
  return b == Bad ? Bad : labelled(cx, handlers(cx, s, b, false, loc), first_label);
}

// `tried`: the block. `is_structor`: it is that of a constructor or destructor.
NodeId Statements::handlers(const Cx &cx, const StmtTree &s, NodeId tried, bool is_structor, SourceLoc loc) {
  BodyState &state = *cx.state;
  SmallVector<NodeId> list;
  for (const HandlerTree &h : s.handlers) {
    const SourceLoc handler_loc = cx.loc(h.extent);
    if (!h.variable && &h != &s.handlers.back())
      return cx.fail(handler_loc, "catch-all handler must come last");
    const BlockScope scope(state);
    protect(state, /*has_exit=*/true);
    HandlerInfo info{NodeId::None, nullptr, NodeId::None, NodeId::None};
    QualType type = u.types.voidType();
    if (VariableTree *t = h.variable) {
      const SourceLoc variable_loc = cx.loc(t->extent);
      type = u.type_trees.of(cx, *t->type);
      if (!type)
        return Bad;
      type = u.type_trees.adjustParameter(type);
      const QualType caught = type->isReference() ? type.element() : type;
      if (type->kind == TypeKind::RValueReference)
        return cx.fail(variable_loc, "cannot catch exceptions by rvalue reference");
      if (caught->isVoid())
        return cx.fail(variable_loc, "cannot catch incomplete type 'void'");
      // template <class T> void f() { struct Local {}; try { g(); } catch (Local &) {} }
      const QualType pointee = elementOf(caught->isPointer() ? caught.element() : caught);
      const bool is_open = pointee->isRecord() && as<Class>(pointee->record)->is_open;
      if (!is_open && (!u.nodes.requireComplete(cx, caught, variable_loc, "cannot catch incomplete type") ||
                       (!type->isReference() && !u.classes.checkConcrete(cx, type, variable_loc))))
        return Bad;
      if (!is_open && type->isPointer() && (type.element()->isRecord() || type.element()->isArray()) &&
          !u.nodes.requireComplete(cx, type.element(), variable_loc, "cannot catch pointer to incomplete type"))
        return Bad;
      Var *v = u.init.createLocal(cx, type, t->name, variable_loc);
      v->tree = t, v->env = cx.env;
      if (u.unit.written)
        u.type_trees.noteWritten(cx, *v, *t->type, type);
      v->function = cx.function();
      info.variable = v;
      if (type->isRecord() && !is_open) {
        // It is a copy.
        const QualType own = type.unqualified();
        info.object = u.nodes.opaque(cx, u.types.pointerTo(own), variable_loc);
        const NodeId object = u.nodes.dereference(cx, info.object, variable_loc);
        info.init = u.init.fullExpression(cx, u.init.convertCopy(cx, own, object, "catching", variable_loc));
        if (info.init == Bad || !u.classes.useDestructor(cx, *type->record, variable_loc, "variable of type"))
          return Bad;
      }
      if (t->symbol)
        setEntity(cx, *t->symbol, v);
    }
    const bool outer_handler = std::exchange(state.is_in_handler, true);
    info.block = check(cx, *h.body);
    state.is_in_handler = outer_handler;
    if (info.block == Bad)
      return Bad;
    list.push_back(u.nodes.add(cx, NodeKind::Handler, type, handler_loc, NodeId(state.body.handlers.push(info))));
  }
  const uint32_t first = state.body.lists.extend(list.size());
  std::copy(list.begin(), list.end(), state.body.lists.begin() + first);
  const NodeId n = u.classes.statement(cx, NodeKind::Try, loc, tried, NodeId(first), NodeId(list.size()));
  if (n != Bad)
    cx.node(n).extra = is_structor;
  return n;
}

NodeId Statements::returnValue(const Cx &cx, NodeId e, SourceLoc loc) {
  BodyState &state = *cx.state;
  Function &f = *cx.function();
  if (e == Bad)
    return Bad;
  if (e != NodeId::None && isOpen(cx, e) && u.hasErrors() && u.init.containsAuto(f.type.element()))
    u.classes.setResultType(f, cx.typeOf(e));
  if (e != NodeId::None && (isOpen(cx, e) || f.type.element()->is_dependent))
    return u.classes.statement(cx, NodeKind::Return, loc, e);
  if (!u.options.lang.isCXX()) {
    const QualType type = f.type.element();
    if (e == NodeId::None) {
      if (!type->isVoid() && !u.diags.sources.ignores(ImplicitFunctions, loc))
        return cx.fail(loc, "non-void function '" + std::string(f.name->name) + "' should return a value");
      return u.classes.statement(cx, NodeKind::Return, loc);
    }
    if (!type->isVoid())
      e = u.nodes.convert(cx, e, type, "returning from a function with result type");
    else if (!cx.typeOf(e)->isVoid())
      return cx.fail(loc, "void function '" + std::string(f.name->name) + "' should not return a value");
    e = u.exprs.withSizes(cx, e, 0);
    return e == Bad ? Bad : u.classes.statement(cx, NodeKind::Return, loc, e);
  }
  const Variable *v = e == NodeId::None ? nullptr : u.operators.movableVariable(cx, e);
  // C++23: the name of what can be moved is an xvalue, but decltype(auto) takes the type of a name without parentheses.
  const bool is_variable = v && cx.node(e).is(NodeKind::DeclRef), is_xvalue = v && u.since(LangOptions::CXX23);
  const NodeId named = e;
  if (is_xvalue)
    e = u.init.toXValue(cx, e, loc);
  if (u.init.containsAuto(state.result_pattern)) {
    const FunctionTree *const tree = as<Fn>(f).tree;
    const bool is_first = u.init.containsAuto(f.type.element());
    const TypeTree *const declared = is_first && tree && tree->type ? tree->type->element : nullptr;
    if (cx.is_discarded)
      return u.classes.statement(cx, NodeKind::Null, loc);
    QualType type = state.result_pattern;
    if (e == NodeId::None || cx.typeOf(e)->isVoid()) {
      if (!type->isAuto())
        return cx.fail(loc, "cannot deduce the return type from an omitted expression");
      type = u.types.voidType();
      if (!u.init.checkDeduced(cx, declared, type))
        return Bad;
    } else if (cx.node(e).is(NodeKind::BracedList)) {
      return cx.fail(loc, "cannot deduce return type from initializer list");
    } else {
      const bool is_name = type->kind == TypeKind::DecltypeAuto && !(cx.node(named).flags & Node::Paren);
      type = u.init.deduceAuto(cx, type, is_name ? named : e, loc, declared);
    }
    if (!type)
      return Bad;
    if (is_first) {
      if (f.function_kind == FunctionKind::Conversion)
        f.ownRare(u.arena).written_result = state.result_pattern;
      u.classes.setResultType(f, type);
    } else if (!u.overloading.isSame(f.type.element(), type->isRecord() ? type : type.unqualified()))
      return cx.fail(loc, "'auto' in return type deduced as '" + u.print(type) + "' here but deduced as '" +
                              u.print(f.type.element()) + "' in earlier return statement");
  }
  const QualType type = f.type.element();
  if (!f.attrs.is_noreturn && type->isVoid() && e != NodeId::None && !cx.typeOf(e)->isVoid())
    return cx.fail(loc, f.function_kind == FunctionKind::Constructor
                            ? "constructor '" + std::string(f.parent->name->name) + "' should not return a value"
                        : f.function_kind == FunctionKind::Destructor
                            ? "destructor '~" + std::string(f.parent->name->name) + "' should not return a value"
                            : "void function '" + u.operators.nameOf(f) + "' should not return a value");
  if (e == NodeId::None) {
    if (!type->isVoid() && !type->is_dependent)
      return cx.fail(loc, "non-void function '" + u.operators.nameOf(f) + "' should return a value");
    return u.classes.statement(cx, NodeKind::Return, loc);
  }
  if (f.function_kind == FunctionKind::Constructor || f.function_kind == FunctionKind::Destructor)
    return cx.fail(loc, (f.function_kind == FunctionKind::Constructor ? "constructor '" : "destructor '~") +
                            std::string(f.parent->name->name) + "' must not return void expression");
  if (type->isVoid())
    return u.classes.statement(cx, NodeKind::Return, loc, u.init.fullExpression(cx, e));
  if (!type->isReference() && !u.nodes.requireComplete(cx, type, loc))
    return Bad;
  const bool is_result = v && !v->is_parameter && !v->type->isReference() && type->isRecord() && v->type->isRecord() &&
                         v->type->record == type->record && !v->attrs.align && is_variable;
  if (v && !is_xvalue)
    e = u.operators.moveIfPossible(cx, type, e, loc);
  if (e == Bad)
    return Bad;
  e = cx.node(e).is(NodeKind::BracedList) && type->isReference() ? u.init.bindReference(cx, type, e, loc)
                                                                 : u.init.convertCopy(cx, type, e, "returning", loc);
  if (e == Bad)
    return Bad;
  if (type->isReference() && u.since(LangOptions::CXX26) && u.init.refersToTemporary(cx, e))
    return cx.fail(loc, "returning reference to local temporary object");
  if (type->isRecord() && !u.classes.useDestructor(cx, *type->record, loc))
    return Bad;
  const NodeId s = u.classes.statement(cx, NodeKind::Return, loc, u.init.fullExpression(cx, e));
  if (s != Bad)
    state.returned.push({s, state.scope, is_result ? v : nullptr});
  return s;
}

NodeId Statements::tailCall(const Cx &cx, const StmtTree &s, NodeId e, NodeId n, SourceLoc loc) {
  // Templates are checked when they are instantiated.
  if ((cx.env && cx.env->open) || !cx.node(n).is(NodeKind::Return) || (e != NodeId::None && isOpen(cx, e)))
    return n;
  const ExprTree *written = s.value;
  while (written && written->kind == ExprKind::Paren)
    written = written->a();
  if (e != NodeId::None && cx.node(e).is(NodeKind::Deref) && cx.typeOf(cx.node(e).a)->isReference())
    e = cx.node(e).a;
  const bool is_conversion = written && (written->kind == ExprKind::Cast || written->kind == ExprKind::NamedCast ||
                                         written->kind == ExprKind::Construct);
  if (e == NodeId::None || is_conversion || !cx.node(e).is(NodeKind::Call)) {
    if (e != NodeId::None && !is_conversion && cx.node(e).is(NodeKind::Destroy))
      return cx.fail(loc, "cannot perform a tail call to a destructor");
    if (e != NodeId::None && written->kind == ExprKind::Call && !cx.node(e).is(NodeKind::Construct))
      return cx.unsupported(loc, "'musttail' for this call");
    return cx.fail(loc, "'musttail' attribute requires that the return value is the result of a function call");
  }
  NodeId value = cx.node(n).a;
  if (cx.node(value).is(NodeKind::FullExpr) || u.init.needsDestructor(cx.typeOf(e)))
    return cx.fail(loc, "tail call requires that the return value, all parameters, and any temporaries created by the "
                        "expression are trivially destructible");
  if (!checkTailCall(cx, cx.node(e), loc))
    return Bad;
  const BodyState &state = *cx.state;
  for (uint32_t r = state.region; r; r = state.regions[r].outer)
    if (state.regions[r].has_exit)
      return cx.fail(loc, "cannot perform a tail call from this return statement");
  while (value != e && (cx.node(value).is(NodeKind::Cast) || cx.node(value).is(NodeKind::AddressOf) ||
                        cx.node(value).is(NodeKind::Deref)))
    value = cx.node(value).a;
  if (value != e)
    return cx.unsupported(loc, "'musttail' for this conversion");
  cx.node(n).a = e;
  cx.node(n).extra = ReturnTailCall;
  return n;
}

// Whether the callee can use the place of the function: it has the same class, parameters and result.
bool Statements::checkTailCall(const Cx &cx, const Node &call, SourceLoc loc) {
  const Function &f = *cx.function();
  const Node &pointer = cx.node(call.a);
  const Function *callee = nullptr;
  if (pointer.is(NodeKind::VirtualCallee))
    callee = as<Function>(pointer.decl);
  else if (pointer.is(NodeKind::Decay) && cx.node(pointer.a).is(NodeKind::DeclRef))
    callee = as<Function>(cx.node(pointer.a).decl);
  auto structor = [](const Function &g) -> const char * {
    return g.function_kind == FunctionKind::Constructor  ? "constructor"
           : g.function_kind == FunctionKind::Destructor ? "destructor"
                                                         : nullptr;
  };
  if (const char *const kind = structor(f))
    return cx.failTo(loc, std::string("cannot perform a tail call from a ") + kind);
  if (const char *const kind = callee ? structor(*callee) : nullptr)
    return cx.failTo(loc, std::string("cannot perform a tail call to a ") + kind);
  const QualType own = f.type, type = pointer.type.element();
  if (!own->has_prototype || !type->has_prototype)
    return cx.failTo(loc, "'musttail' attribute requires that both caller and callee functions have a prototype");
  if (own->is_variadic || type->is_variadic)
    return cx.failTo(loc, "'musttail' attribute may not be used with variadic functions");
  // clang refuses [[noreturn]], but not the attribute of GNU.
  if (type->is_noreturn || (callee && callee->attrs.is_noreturn))
    return cx.unsupported(loc, "'musttail' for a function that does not return"), false;
  // The class of the object, or null.
  auto class_of = [](const Function &g) { return g.is_static_member && !g.hasExplicitObject() ? nullptr : g.parent; };
  const Record *const from = class_of(f);
  const Record *const to = pointer.is(NodeKind::MemberCallee) ? cx.typeOf(pointer.a)->params[0]->record
                           : callee                           ? class_of(*callee)
                                                              : nullptr;
  const std::string name = callee ? " function '" + u.operators.nameOf(*callee) + "'" : " function";
  if (own->convention != type->convention)
    return cx.failTo(loc,
                     "cannot perform a tail call to" + name + " because it uses an incompatible calling convention");
  if (!from != !to)
    return cx.failTo(loc, std::string(from ? "non-static member" : "non-member") +
                              " function cannot perform a tail call to " + (to ? "non-static member" : "non-member") +
                              name);
  if (from != to || !u.overloading.isSimilar(own.element(), type.element()) ||
      !std::ranges::equal(own->params, type->params,
                          [&](QualType a, QualType b) { return u.overloading.isSimilar(a, b); }))
    return cx.failTo(loc, "cannot perform a tail call to" + name +
                              " because its signature is incompatible with the calling function");
  return true;
}

//===----------------------------------------------------------------------===//
// Assembler
//===----------------------------------------------------------------------===//

// The last character of the alternative that '#' at `i` turns into a comment.
static size_t skipAsmComment(std::string_view c, size_t i) { return std::min(c.find(',', i), c.size()) - 1; }

// Letters that are not known pass as registers.
static bool isValidAsmOutput(std::string_view c) {
  if (!c.starts_with('=') && !c.starts_with('+'))
    return false;
  bool has_early_clobber = false, allows_register = false, allows_memory = false;
  for (size_t i = 1; i < c.size(); ++i)
    switch (c[i]) {
    case '=':
    case '+':
      // Every alternative may repeat it.
      if (c[i - 1] != ',')
        return false;
      break;
    case '[':
      return false;
    case '#':
      i = skipAsmComment(c, i);
      break;
    case '&':
      has_early_clobber = true;
      break;
    case ',':
    case '%':
    case '*':
    case '?':
    case '!':
    case 'i':
    case 'n':
    case 's':
    case 'e':
    case 'E':
    case 'F':
      break;
    case 'm':
    case 'o':
    case 'V':
    case '<':
    case '>':
      allows_memory = true;
      break;
    case 'g':
    case 'X':
      allows_register = allows_memory = true;
      break;
    case '@':
      return true;
    case 'Y':
      ++i, allows_register = true;
      break;
    default:
      if (c[i] >= '0' && c[i] <= '9')
        return false;
      allows_register = true;
    }
  return allows_register || (allows_memory && !(c[0] == '+' && has_early_clobber));
}

static bool isValidAsmInput(std::string_view c, std::span<const AsmOperandTree> outputs) {
  for (size_t i = 0; i < c.size(); ++i)
    if (c[i] == '=' || c[i] == '+' || c[i] == '&')
      return false;
    else if (c[i] == '#')
      i = skipAsmComment(c, i);
    else if (c[i] == '[') {
      const size_t end = c.find(']', i);
      if (end == c.npos)
        return false;
      const auto it = std::ranges::find(outputs, c.substr(i + 1, end - i - 1), &AsmOperandTree::name);
      if (it == outputs.end() || it->constraint.starts_with('+'))
        return false;
      i = end;
    } else if (c[i] >= '0' && c[i] <= '9') {
      size_t number = 0;
      for (; i < c.size() && c[i] >= '0' && c[i] <= '9' && number <= outputs.size(); ++i)
        number = number * 10 + (c[i] - '0');
      if (number >= outputs.size() || outputs[number].constraint.starts_with('+'))
        return false;
      --i;
    }
  return !c.empty();
}

bool Statements::asmOperands(const Cx &cx, std::span<const AsmOperandTree> trees, bool is_output,
                             std::vector<AsmOperand> &out) {
  for (const AsmOperandTree &t : trees) {
    const std::string_view c = t.constraint;
    if (is_output && !isValidAsmOutput(c))
      return cx.failTo(cx.loc(t.value->extent), "invalid output constraint '" + std::string(c) + "' in asm");
    NodeId e = u.exprs.check(cx, *t.value);
    if (e == Bad)
      return false;
    // An operand in memory is an object.
    const bool is_aarch64 = u.options.target.isAArch64();
    const bool is_memory = c.find_first_of(is_aarch64 ? "rwxyXgi0123456789[nIJKLMNSYZz"
                                                      : "rqQRabcdSDAxXgi0123456789[nIJKLMNOeZstuf") == c.npos;
    __int128 value;
    if (is_output) {
      // An array can be in memory.
      if (!Nodes::isOpen(cx, e) && !(cx.typeOf(e)->isArray() && cx.node(e).isLValue()) &&
          !u.nodes.checkAssignable(cx, e, cx.locOf(e)))
        return false;
    } else if (c.find_first_of("inIJKLMNOeZg") != c.npos && cx.typeOf(e)->isInteger() &&
               u.constants.constantInteger(cx, e, value)) {
      e = u.nodes.constant(cx, value, cx.typeOf(e), cx.locOf(e));
    } else if (!cx.node(e).isLValue() && cx.typeOf(e)->kind != TypeKind::Overload && !Nodes::isOpen(cx, e) &&
               c.find_first_not_of("moV,%*?!") == c.npos) {
      return cx.failTo(cx.locOf(e), "invalid lvalue in asm input for constraint '" + std::string(c) + "'");
    } else if (!is_memory || !cx.node(e).isLValue()) {
      e = u.nodes.rvalue(cx, e);
    } else if (!cx.typeOf(e)->isFunction() &&
               !u.nodes.requireComplete(cx, cx.typeOf(e), cx.locOf(e), "dereference of pointer to incomplete type")) {
      return false;
    }
    if (e == Bad)
      return false;
    out.push_back({t.constraint, t.name, e});
  }
  return true;
}

NodeId Statements::asmStatement(const Cx &cx, const AsmStmtTree &a, SourceLoc loc) {
  std::vector<AsmOperand> outputs, inputs;
  if (!asmOperands(cx, a.outputs, true, outputs))
    return Bad;
  for (const AsmOperandTree &t : a.inputs)
    if (!isValidAsmInput(t.constraint, a.outputs))
      return cx.fail(cx.loc(t.value->extent), "invalid input constraint '" + std::string(t.constraint) + "' in asm");
  if (!asmOperands(cx, a.inputs, false, inputs))
    return Bad;
  std::vector<const Label *> labels;
  for (Identifier *name : a.labels) {
    Label *const label = labelNamed(cx, name, loc);
    labels.push_back(label);
    addJump(cx, *label, loc, /*is_asm=*/true);
  }
  AsmStatement s{};
  s.text = a.text;
  s.labels = u.arena.copy(std::span<const Label *const>(labels));
  s.is_basic = a.is_basic, s.is_volatile = a.is_volatile;
  s.outputs = u.arena.copy(std::span<const AsmOperand>(outputs));
  s.inputs = u.arena.copy(std::span<const AsmOperand>(inputs));
  s.clobbers = u.arena.copy(a.clobbers);
  return u.classes.statement(cx, NodeKind::Asm, loc, NodeId(cx.body().assembly.push(s)));
}

//===----------------------------------------------------------------------===//
// Declarations in blocks
//===----------------------------------------------------------------------===//

// The place of a local declaration in the innermost function, or null.
static Decl **slotOf(const Cx &cx, const Symbol *s) {
  if (!s || !s->is_local)
    return nullptr;
  for (const Env *env = cx.env; env; env = env->outer)
    if (env->kind == Env::OfFrame && (!env->frame->is_element || env->frame->has(*s)))
      return env->frame->has(*s) ? &(*env->frame)[*s] : nullptr;
  return nullptr;
}

void Statements::setEntity(const Cx &cx, Symbol &s, Decl *d) {
  if (Decl **slot = slotOf(cx, &s))
    *slot = d;
  else
    s.entity = d;
}

// A type or function. Each element of an expansion has its own, but reading a declaration again gives the same.
Decl *Statements::declareLocal(const Cx &cx, DeclTree &t) {
  Decl **const slot = slotOf(cx, t.symbol);
  if (slot && *slot && cx.pack_index < 0)
    return *slot;
  Decl *d = u.decls.create(cx, t, cx.env, nullptr);
  if (d && slot)
    *slot = d;
  return d;
}

bool Statements::declarations(const Cx &cx, std::span<DeclTree *const> decls, SmallVector<NodeId> &out) {
  DeducedAuto first_auto;
  bool is_valid = true;
  for (DeclTree *d : decls) {
    const SourceLoc loc = cx.loc(d->extent);
    switch (d->kind) {
    case DeclTreeKind::Variable: {
      auto &t = *as<VariableTree>(d);
      // int A::n, i; declares only the second one.
      if (!t.name && t.type->mask & HasError) {
        is_valid = false;
        break;
      }
      if (!t.name) {
        if (!anonymousUnion(cx, t, out))
          return false;
        break;
      }
      // One with an open type is not that of the instances.
      if (t.specifiers->storage == Storage::Extern && !Expressions::isDependent(cx, t.type->mask)) {
        if (t.style != InitStyle::None)
          return cx.failTo(loc, "declaration of block scope identifier with linkage cannot have an initializer");
        Decl *v = declareLocal(cx, t);
        if (!v || !u.decls.typed(as<Var>(*v)))
          return false;
        break;
      }
      Var *v = declareVariable(cx, t);
      if (!v)
        return u.setBroken(t.name), cx.state->is_cut = cx.is_instance && !(cx.env && cx.env->open), false;
      const QualType declared = v->type;
      if (!initializeVariable(cx, *v, t, NodeId::None, out))
        return false;
      if (!u.init.checkSameAuto(cx, first_auto, declared, t, v->type))
        return false;
      break;
    }
    case DeclTreeKind::Binding:
      if (!bind(cx, *as<BindingTree>(d), NodeId::None, &out))
        return false;
      break;
    case DeclTreeKind::Function: {
      cx.state->pending_sizes.clear();
      Decl *f = declareLocal(cx, *d);
      if (!f || !u.decls.typed(as<Fn>(*f)) || !u.decls.checkDefaultArguments(cx, as<Fn>(*f)))
        return false;
      break;
    }
    case DeclTreeKind::Class: {
      auto &t = *as<ClassTree>(d);
      if (t.is_elaborated)
        break;
      // The definition of a member of a local class: class A::B {};
      const bool is_member = t.symbol && t.symbol->scope && t.symbol->scope->kind == Scope::Class;
      auto *c = as<Class>(is_member ? u.lookup.entityOf(cx, *t.symbol) : declareLocal(cx, t));
      if (!c || (t.is_definition && !c->is_open && !u.decls.complete(*c)))
        return false;
      flushSizes(cx, out);
      break;
    }
    case DeclTreeKind::Enum: {
      auto &t = *as<EnumTree>(d);
      if (t.is_elaborated)
        break;
      auto *e = as<EnumDecl>(declareLocal(cx, t));
      if (!e || (t.is_definition && !u.decls.complete(*e, &cx)))
        return false;
      break;
    }
    case DeclTreeKind::Typedef: {
      auto &t = *as<TypedefTree>(d);
      auto *a = as<Alias>(declareLocal(cx, t));
      const QualType type = a ? u.type_trees.of(cx, *t.type) : QualType();
      if (!type)
        return false;
      flushSizes(cx, out);
      // The sizes are values of this body.
      if (!u.options.lang.isCXX()) {
        Attributes attrs;
        a->type = u.type_trees.withAttributes(cx, type, t.attributes(), attrs), a->typed = State::Known;
        if (!a->type || !u.decls.checkTypedef(cx, *a))
          return false;
      } else if (isVariablyModified(type)) {
        a->type = type, a->typed = State::Known;
        if (t.symbol)
          setEntity(cx, *t.symbol, a);
        if (!u.decls.checkTypedef(cx, *a))
          return false;
      } else if (!u.decls.typed(*a, type)) {
        return false;
      }
      if (u.unit.written)
        u.type_trees.noteWritten(cx, *a, *t.type, a->type);
      break;
    }
    case DeclTreeKind::StaticAssert:
      if (!staticAssert(cx, *as<StaticAssertTree>(d)))
        return false;
      break;
    case DeclTreeKind::Using:
      if (!u.decls.checkUsing(cx, *as<UsingTree>(d)))
        return false;
      break;
    default:
      return cx.unsupported(loc, "declaration in a block"), false;
    }
  }
  if (!is_valid)
    cx.errors->silence();
  return is_valid;
}

bool Statements::staticAssert(const Cx &cx, const StaticAssertTree &t) {
  auto is_plain_string = [&](const ExprTree &e) {
    if (e.kind != ExprKind::String)
      return false;
    for (const Token &tok : std::span(cx.base + e.extent.first, cx.base + e.extent.last + 1))
      if (tok.is(Tok::String) && textOf(tok).back() != '"')
        return false;
    return true;
  };
  const bool is_plain_message = !t.message || is_plain_string(*t.message);
  if (!is_plain_message) {
    if (!u.options.lang.isCXX())
      return cx.failTo(cx.loc(t.message->extent), "expected string literal for diagnostic message in static_assert");
    if (!Expressions::isDependent(cx, t.message->mask)) {
      Scratch scratch;
      Cx own = cx;
      own.state = &scratch.state;
      // Only its type is checked: nothing is captured, and a local of this function is no error.
      own.is_unevaluated = true;
      const NodeId msg = u.exprs.check(own, *t.message);
      if (msg == Bad)
        return false;
      if (!Nodes::isOpen(own, msg) && !hasMembers(own, own.typeOf(msg), "data", "size", cx.loc(t.message->extent)))
        return cx.failTo(cx.loc(t.message->extent),
                         "the message in a static assertion must be a string literal or an object with 'data()' and "
                         "'size()' member functions");
    }
  }
  if (Expressions::isDependent(cx, t.condition->mask))
    return true;
  const std::optional<bool> value = u.exprs.condition(cx, *t.condition, "static assertion expression");
  // One that fails in a template matters only in an instance.
  if (!value || *value || (cx.env && cx.env->open))
    return value.has_value();
  std::string message;
  if (t.message && is_plain_message && !u.exprs.text(cx, *t.message, message))
    return false;
  const Notes notes = cx.errors->isQuiet()
                          ? Notes()
                          : u.templates.whyUnsatisfied([&] { u.templates.explainCondition(cx, *t.condition); });
  cx.fail(cx.loc(t.extent), "static assertion failed" + (message.empty() ? "" : ": " + message));
  return u.addNotes(notes), false;
}

void Statements::loopHints(const Cx &cx, const StmtTree &s) {
  if (cx.env && cx.env->open)
    return;
  std::pair<std::string, std::string> seen[8];
  for (const LoopHintTree &hint : s.hints) {
    if (!cx.errors->goOn())
      return;
    const LoopHintRule &rule = *hint.rule;
    bool is_state = !hint.value && !(rule.flags & LoopHintRule::Width);
    std::string text(hint.text);
    if (hint.value) {
      const NodeId expr = u.exprs.check(cx, *hint.value);
      if (expr == Bad || isOpen(cx, expr))
        continue;
      const QualType type = cx.typeOf(expr);
      const SourceLoc loc = cx.loc(hint.value->extent);
      __int128 value = 0;
      if (!type->isInteger() || type->isBool() || type->kind == TypeKind::Char)
        cx.fail(loc, "invalid argument of type '" + u.print(type) + "'; expected an integer type");
      else if (!u.constants.constantInteger(cx, u.nodes.rvalue(cx, expr), value))
        u.constants.failTo(cx, loc, "expression is not an integral constant expression");
      else if (rule.flags & LoopHintRule::Bare ? value < 0 : value <= 0)
        cx.fail(loc, "invalid value '" + std::to_string(int64_t(value)) + "'; must be positive");
      else if (value > 0x7fffffff)
        cx.fail(loc, "value '" + std::to_string(int64_t(value)) + "' is too large");
      else
        text += '(' + std::to_string(int64_t(value)) + ')',
            is_state = (rule.flags & LoopHintRule::Bare) && !rule.category && value <= 1;
      if (cx.errors->has_failed)
        continue;
    }
    auto &[state, numeric] = seen[rule.category];
    std::string &slot = is_state ? state : numeric;
    if (!slot.empty())
      cx.fail(hint.loc, "duplicate directives '" + slot + "' and '" + text + "'"), cx.errors->goOn();
    slot = std::move(text);
    if (!state.empty() && !numeric.empty() && (rule.category < 2 || state.ends_with("(disable)")))
      cx.fail(hint.loc, "incompatible directives '" + state + "' and '" + numeric + "'");
  }
  cx.errors->goOn();
}

Var *Statements::createInBlock(const Cx &cx, const Specifiers &spec, QualType type, Identifier *name, SourceLoc loc) {
  Var *v = u.init.createLocal(cx, type, name, loc);
  v->function = cx.function();
  v->storage = spec.storage;
  v->is_constexpr = spec.is_constexpr;
  if (spec.storage == Storage::Static || spec.is_thread) {
    v->is_local = false;
    v->tls = spec.is_thread ? TLSKind::GeneralDynamic : TLSKind::None;
    v->local_number = u.emission.nextLocalNumber(cx.function(), name);
    v->is_linkonce = cx.function() && cx.function()->is_linkonce;
  }
  return v;
}

// A variable of the block, with its type as it is declared. Null after an error.
Var *Statements::declareVariable(const Cx &cx, VariableTree &t) {
  const SourceLoc loc = cx.loc(t.extent);
  const Specifiers &spec = *t.specifiers;
  Attributes attrs;
  u.type_trees.attributesOf(cx, spec.attributes, attrs);
  u.type_trees.attributesOf(cx, t.attributes(), attrs);
  Cx own = cx;
  if (spec.storage == Storage::Static || t.style != InitStyle::None)
    own.bounds = Bounds::Folded;
  own.ignores_access |= bool(attrs.unavailable);
  QualType type = u.type_trees.of(own, *t.type);
  // The alignment is that of the variable, not of its type.
  if (type)
    type = u.type_trees.applyAttributes(cx, type, attrs, loc);
  if (!type || cx.failed() || !u.type_trees.checkAlignas(cx, attrs, type))
    return nullptr;
  if (spec.is_constexpr)
    type = u.types.qualified(type, QualType::Const);
  if (type->isVoid())
    return hasError(t.init) ? (cx.errors->silence(), nullptr)
                            : (cx.fail(loc, "variable has incomplete type 'void'"), nullptr);
  const bool is_static = spec.storage == Storage::Static || spec.is_thread;
  if (is_static && (u.options.lang.isCXX() ? isVariablyModified(type) : isVariable(type)))
    return cx.fail(loc, "variably modified type of a variable with linkage or static storage"), nullptr;
  Var *v = createInBlock(cx, spec, type, t.name, loc);
  v->tree = &t, v->env = cx.env;
  if (u.unit.written)
    u.type_trees.noteWritten(cx, *v, *t.type, type);
  v->attrs.assign(attrs, u.arena);
  u.operators.noteUnavailable(*v, attrs);
  if (!u.type_trees.checkPlaces(cx, t.attributes(), placeOf(*v)))
    return nullptr;
  if (attrs.is_weakref)
    return cx.fail(loc, "weakref declaration of '" + std::string(t.name->name) + "' must be in a global context"),
           nullptr;
  // In C++, a static variable of an inline function has a symbol.
  if (attrs.weak && !(is_static && u.options.lang.isCXX()))
    return cx.fail(loc, "weak declaration cannot have internal linkage"), nullptr;
  if (!t.asm_name().empty())
    v->attrs.ownRare(u.arena).asm_name = t.asm_name();
  // Several "_" in a block have no name that is of use.
  const Symbol *before = t.symbol ? t.symbol->prev : nullptr;
  v->is_repeated = !is_static && before && before->kind == SymbolKind::Variable && t.name && t.name->name == "_";
  if (t.symbol)
    setEntity(cx, *t.symbol, v);
  return v;
}

// The function gets the address of `v`; qualifiers of `v` do not matter.
static bool checkCleanup(Unit &u, const Cx &cx, const Variable &v, SourceLoc loc) {
  const Function &f = *v.attrs.rare->cleanup;
  const std::string name = "'cleanup' function '" + u.operators.nameOf(f) + "' ";
  if (f.type->params.size() != 1)
    return cx.failTo(loc, name + "must take 1 parameter");
  const QualType type = v.type, to = f.type->params[0];
  if (type->is_dependent || to->is_dependent)
    return true;
  if (to->isBool())
    return cx.unsupported(loc, "'cleanup' function with a parameter of type bool"), false;
  auto has_type = [&](QualType x) {
    return u.options.lang.isCXX() ? u.overloading.isSameUnqualified(x, type) : u.types.areCompatible(x, type);
  };
  if (to->isPointer() && (to.element()->isVoid() || (!type->isReference() && has_type(to.element()))))
    return true;
  return cx.failTo(loc, name + "parameter has type '" + u.print(to) + "' which is incompatible with type '" +
                            (type->isReference() ? u.print(type) + "*" : u.print(u.types.pointerTo(type))) + "'");
}

bool Statements::initializeVariable(const Cx &cx, Var &v, const VariableTree &t, NodeId value,
                                    SmallVector<NodeId> &out) {
  BodyState &state = *cx.state;
  const SourceLoc loc = v.loc;
  if (v.is_local || !u.options.lang.isCXX())
    flushSizes(cx, out);
  auto is_open = [&](const ExprTree *e) { return Expressions::isDependent(cx, e->mask); };
  // Whatever T is, "T &x;" and "T x[];" are errors.
  const bool lacks_value = value == NodeId::None && t.style == InitStyle::None &&
                           t.specifiers->storage != Storage::Extern &&
                           (v.type->isReference() || (v.type->isArray() && v.type->is_unbounded));
  if (!lacks_value && (Expressions::isDependent(cx, t.type->mask) || std::ranges::any_of(t.init, is_open))) {
    // A class template that x tells the arguments of, as in "A a{x}", is as unknown as auto.
    if (u.init.containsAuto(v.type) || (v.type->kind == TypeKind::TemplateId && v.type->args.empty()))
      v.type = u.types.get(TypeKind::Dependent);
    return !cx.is_discarded ||
           std::ranges::all_of(t.init, [&](const ExprTree *e) { return u.exprs.check(cx, *e) != Bad; });
  }
  v.initialized = State::InProgress;
  const unsigned outer_temporaries = std::exchange(state.num_temporaries, 0);
  Cx inner = cx;
  inner.initialized_variable = &v;
  QualType type = v.type;
  const bool is_deduced = u.init.containsAuto(type) || type->kind == TypeKind::TemplateId;
  if (value == NodeId::None) {
    value = u.exprs.initializer(inner, type, t.style, t.init, loc, t.type);
  } else {
    if (is_deduced && !u.init.deduceInitialized(inner, type, {&value, 1}, false, InitKind::Copy, loc, t.type))
      value = Bad;
    value = value == Bad ? Bad : u.init.initialize(inner, type, value, InitKind::Copy, loc);
  }
  if (value != NodeId::None)
    value = u.init.fullExpression(inner, value);
  state.num_temporaries = outer_temporaries;
  v.initialized = value == Bad ? State::Failed : State::Known;
  if (value == Bad)
    return false;
  if (value != NodeId::None && isOpen(cx, value))
    return v.type = type, true;
  v.type = type;
  if (u.references)
    u.references->noteType(&t, type);
  if (is_deduced && !u.type_trees.checkAlignas(cx, t, type))
    return false;
  if (v.attrs.rare->cleanup && v.is_local && v.storage != Storage::Static && !checkCleanup(u, cx, v, loc))
    return false;
  if (!u.options.lang.isCXX()) {
    v.setFlexibleEnd(std::exchange(state.flexible_end, 0), u.arena);
    if (!isVariable(type) && !u.nodes.requireComplete(cx, type, loc, "variable has incomplete type"))
      return false;
    if (v.is_local && v.flexible_end())
      return cx.failTo(loc, "initialization of a flexible array member of a local variable");
    if (!v.is_local && !v.is_constexpr && value != NodeId::None && !u.constants.foldStatic(cx, value))
      return false;
    if (!v.is_local || v.is_constexpr || type.isConst())
      v.init = value, v.body = &cx.body();
    if (v.is_constexpr && !u.constants.checkConstant(cx, v))
      return false;
    if (v.is_local)
      out.push_back(declareNode(cx, &v, v.is_constexpr ? v.init : value, loc));
    else
      v.is_defined = true;
    // A use that the program does not show.
    if (v.linkage == Linkage::None && !v.is_local && (v.attrs.used || v.attrs.retain))
      out.push_back(declareNode(cx, &v, NodeId::None, loc));
    return true;
  }
  const QualType element = elementOf(type);
  if ((!isVariable(type) && !u.nodes.requireComplete(cx, type, loc, "variable has incomplete type")) ||
      (type->isRecord() && !u.classes.checkConcrete(cx, type, loc, "variable")) ||
      (element->isRecord() && !v.attrs.no_destroy &&
       !u.classes.useDestructor(cx, *element->record, loc, type->isArray() ? "temporary of type" : "variable of type")))
    return false;
  if (v.is_constexpr || Classes::isTopConst(type) || type->isReference() || !v.is_local) {
    v.init = value;
    v.body = &cx.body();
  }
  if (((v.is_constexpr || t.specifiers->is_constinit || v.attrs.is_constinit) && !u.constants.checkConstant(cx, v)) ||
      !u.emission.checkThread(cx, v, *t.specifiers))
    return false;
  // [expr.const]: std::is_constant_evaluated() is true in the initializer if it is constant.
  if (v.is_local && !v.is_constexpr && value != NodeId::None && !type->is_dependent &&
      u.constants.isUsableInConstants(v) && u.constants.foldInitializer(v))
    value = v.init;
  if (v.is_local)
    out.push_back(declareNode(cx, &v, v.is_constexpr ? v.init : value, loc));
  else
    u.emission.defineStatic(cx, v, loc, &out);
  return true;
}

NodeId Statements::declareNode(const Cx &cx, Variable *v, NodeId init, SourceLoc loc) {
  const NodeId n = u.classes.statement(cx, NodeKind::Declare, loc, init);
  if (n == Bad)
    return Bad;
  cx.node(n).decl = v;
  if (isVariable(v->type)) {
    const NodeId size = u.nodes.sizeOfNode(cx, v->type, loc);
    cx.node(n).b = size;
  }
  const bool has_exit =
      std::exchange(cx.state->extends_destroyed, false) || u.init.needsDestructor(v->type) || v->attrs.rare->cleanup;
  if (isVariable(v->type) || has_exit || (u.options.lang.isCXX() && init != NodeId::None))
    protect(*cx.state, has_exit);
  return n;
}

// Variables of a template whose types are only known in an instance.
void Statements::setOpen(const Cx &cx, std::span<Symbol *const> names, SourceLoc loc) {
  for (Symbol *s : names)
    setEntity(cx, *s, u.init.createLocal(cx, u.types.get(TypeKind::Dependent), s->name, loc));
}

// union { int a; char b; }; in a block: a variable without a name, and one for each member that stands for that part.
bool Statements::anonymousUnion(const Cx &cx, VariableTree &t, SmallVector<NodeId> &out) {
  const SourceLoc loc = cx.loc(t.extent);
  const QualType type = u.type_trees.of(cx, *t.type);
  if (type && type->isRecord() && as<Class>(type->record)->is_open) {
    setOpen(cx, t.anonymous_members, loc);
    return true;
  }
  if (!type || !u.nodes.requireComplete(cx, type, loc, "variable has incomplete type"))
    return false;
  if (!type->isRecord() || !type->record->is_union)
    return cx.failTo(loc, "anonymous structs and classes must be class members");
  if (t.anonymous_members.empty())
    return true;
  Var *v = createInBlock(cx, *t.specifiers, type.unqualified(), t.anonymous_members[0]->name, loc);
  bool is_valid = initializeVariable(cx, *v, t, NodeId::None, out);
  // A constant one needs no initializer.
  v->type = type;
  for (Symbol *s : t.anonymous_members) {
    const NodeId part = u.nodes.member(cx, u.nodes.reference(cx, v, loc), s->name, false, loc);
    if (part == Bad) {
      is_valid = false;
      continue;
    }
    Var *alias = u.create<Var>(DeclKind::Variable, loc, s->name, cx.typeOf(part));
    alias->typed = alias->initialized = State::Known;
    alias->is_local = true;
    alias->function = cx.function();
    alias->ownRare(u.arena).alias = part;
    alias->body = &cx.body();
    setEntity(cx, *s, alias);
  }
  return is_valid;
}

//===----------------------------------------------------------------------===//
// Structured bindings
//===----------------------------------------------------------------------===//

// The object that is bound, or the reference to an element of a tuple.
static std::string namesOf(const BindingTree &t) {
  std::string s;
  for (const Symbol *name : t.names)
    s += (s.empty() ? "[" : ", ") + std::string(name->name->name);
  return s + "]";
}

Var *Statements::createBinding(const Cx &cx, const BindingTree &t, QualType type, Identifier *name, SourceLoc loc,
                               bool is_block, DeclScope *scope) {
  const Specifiers &spec = *t.specifiers;
  // Without a function for its outline, where completion needs only the type.
  if (is_block && ((spec.storage != Storage::Static && !spec.is_thread) || !cx.function())) {
    Var *v = u.init.createLocal(cx, type, name, loc);
    v->function = cx.function();
    return v;
  }
  Var *v = u.create<Var>(DeclKind::Variable, loc, name, type);
  v->typed = v->initialized = State::Known;
  v->storage = spec.storage;
  v->tls = spec.is_thread ? TLSKind::GeneralDynamic : TLSKind::None;
  if (is_block) {
    v->function = cx.function();
    v->local_number = u.emission.nextLocalNumber(cx.function(), name);
    v->is_linkonce = cx.function()->is_linkonce;
    return v;
  }
  const bool is_const = !type->isReference() && Classes::isTopConst(type) && !type.isVolatile();
  const bool is_internal = spec.storage == Storage::Static || Classes::isInternalScope(scope) ||
                           (is_const && spec.storage != Storage::Extern && !spec.is_inline);
  v->linkage = is_internal ? Linkage::Internal : Linkage::External;
  v->attrs.visibility = is_internal ? 0 : t.visibility.symbols;
  v->scope = scope;
  v->definition = t.base + t.extent.last + 1;
  u.emission.setThread(*v, spec);
  return v;
}

// Declares or defines what createBinding made.
bool Statements::initializeBinding(const Cx &cx, const BindingTree &t, Var &v, NodeId value, SmallVector<NodeId> *out) {
  if (value == Bad)
    return false;
  v.init = value, v.body = &cx.body();
  v.is_constexpr = t.specifiers->is_constexpr;
  if (v.is_constexpr || t.specifiers->is_constinit) {
    // Messages have the names, not that of the object.
    Identifier *const own = std::exchange(v.name, v.is_binding ? u.lookup.special(namesOf(t)) : v.name);
    const bool is_constant = u.constants.checkConstant(cx, v);
    v.name = own;
    if (!is_constant)
      return false;
  }
  if (v.is_local) {
    out->push_back(declareNode(cx, &v, value, v.loc));
    return true;
  }
  u.emission.defineStatic(cx, v, v.loc, out);
  return true;
}

std::span<Decl *> Statements::createPack(const Cx &cx, Symbol &s, size_t count, SourceLoc loc) {
  auto *pack = u.create<PackDecl>(DeclKind::Pack, loc, s.name, {});
  pack->elements = u.arena.copy(std::span<Decl *const>(std::vector<Decl *>(count)));
  pack->is_variable = true;
  setEntity(cx, s, pack);
  return pack->elements;
}

bool Statements::bind(const Cx &cx, const BindingTree &t, NodeId value, SmallVector<NodeId> *out, DeclScope *scope,
                      Decision *decision) {
  if (bindObject(cx, t, value, out, scope, decision))
    return true;
  // What uses the names has no error of its own.
  for (Symbol *s : t.names) {
    Var *v = u.init.createLocal(cx, u.types.get(TypeKind::Auto), s->name, cx.loc(t.extent));
    v->initialized = State::Failed;
    if (s->is_pack)
      createPack(cx, *s, 1, v->loc)[0] = v;
    else
      setEntity(cx, *s, v);
  }
  return false;
}

// The value is known before the names get theirs from the elements of a tuple.
bool Statements::decide(const Cx &cx, const Var &object, Decision &d, SmallVector<NodeId> &out,
                        SmallVector<Step> *steps) {
  if (object.type->isArray())
    return cx.failTo(object.loc, "an array type is not allowed here");
  NodeId e = u.operators.nameVariable(cx, object, object.loc);
  if (steps && e != Bad && !isOpen(cx, e)) {
    e = d.is_switch ? u.operators.contextualInteger(cx, e, /*is_switch=*/true) : u.init.contextualBool(cx, e);
    if (e == Bad)
      return false;
    Var *const v = u.init.createLocal(cx, cx.typeOf(e).unqualified(), nullptr, object.loc);
    v->function = cx.function();
    steps->push_back({v, u.nodes.rvalue(cx, e)});
    d.value = u.nodes.rvalue(cx, u.operators.nameVariable(cx, *v, object.loc));
    return d.value != Bad;
  }
  d.value = conditionOf(cx, e, d.is_switch);
  if (d.value == Bad || isOpen(cx, d.value) || d.statement.is_constexpr)
    return d.value != Bad;
  const Var *const v = declareHidden(cx, cx.typeOf(d.value), d.value, object.loc, out);
  d.value = v ? u.nodes.rvalue(cx, u.operators.nameVariable(cx, *v, object.loc)) : Bad;
  return d.value != Bad;
}

bool Statements::bindObject(const Cx &cx, const BindingTree &t, NodeId value, SmallVector<NodeId> *out,
                            DeclScope *scope, Decision *decision) {
  const SourceLoc loc = cx.loc(t.extent);
  QualType declared = u.type_trees.of(cx, *t.type);
  Attributes attrs;
  u.type_trees.attributesOf(cx, t.attributes(), attrs);
  if (declared)
    declared = u.type_trees.applyAttributes(cx, declared, attrs, loc);
  if (!declared || cx.failed())
    return false;
  const TypeTree *written = t.type;
  while (written->element && written->kind != TypeTreeKind::Pointer)
    written = written->element;
  if (written->kind != TypeTreeKind::Auto || written->builtin != TypeKind::Auto)
    return cx.failTo(loc, "structured binding declaration cannot be declared with type '" + u.print(declared) +
                              "'; declared type must be 'auto' or reference to 'auto'");
  if (t.specifiers->is_constexpr && !declared->isReference())
    declared = declared.with(QualType::Const);
  std::string name = "DC";
  for (const Symbol *s : t.names)
    name += std::to_string(s->name->name.size()) + std::string(s->name->name);
  Var *object = createBinding(cx, t, declared, u.lookup.special(name + "E"), loc, out, scope);
  object->is_binding = true;
  object->env = cx.env;
  if (!attrs.visibility || object->linkage != Linkage::External)
    attrs.visibility = object->attrs.visibility;
  object->attrs.assign(attrs, u.arena);
  if (!u.type_trees.checkPlaces(cx, t.attributes(), placeOf(*object)))
    return false;
  Cx inner = cx;
  inner.initialized_variable = object;
  bool is_direct = false;
  if (value == NodeId::None) {
    // auto [a, b](x) and {x}, too.
    is_direct = t.style == InitStyle::Direct || t.style == InitStyle::List;
    if (t.init.size() != 1)
      return cx.failTo(loc, "initializer for variable '" + namesOf(t) + "' with type '" + u.print(declared) +
                                "' contains multiple expressions");
    const ExprTree *e = t.init[0];
    if (t.style == InitStyle::List && e->kind == ExprKind::BracedList && e->list().size() == 1)
      e = e->list()[0];
    value = u.operators.resolveName(cx, u.exprs.check(inner, *e));
  }
  if (value == Bad)
    return false;
  if (isOpen(cx, value) || declared->is_dependent) {
    setOpen(cx, t.names, loc);
    if (decision)
      decision->value = u.nodes.open(cx, loc);
    return true;
  }
  QualType type = declared;
  if (type->isAuto() && cx.typeOf(value)->isArray()) {
    // An array is copied, element by element.
    type = u.types.qualified(cx.typeOf(value), type.quals());
    if (cx.node(value).isLValue()) {
      const bool is_move = cx.node(value).isXValue();
      // auto [a, b] = f().array; calls f() once.
      NodeId store = NodeId::None;
      if (const QualType element = elementOf(type); element->isRecord() && !element->record->is_trivially_copyable) {
        const Var *const address = u.operators.keepAddress(inner, value, store, loc);
        if (!address)
          return false;
        value = u.nodes.dereference(inner, u.nodes.rvalue(inner, u.nodes.reference(inner, address, loc)), loc);
      }
      value = u.classes.copyOfPart(inner, u.types.unqualified(type), value, is_move, loc, is_direct);
      if (store != NodeId::None && value != Bad)
        value = u.nodes.add(inner, NodeKind::Comma, cx.typeOf(value), loc, store, value);
    }
  } else {
    if (!u.init.deduceInitialized(inner, type, {&value, 1}, cx.node(value).is(NodeKind::BracedList), InitKind::Copy,
                                  loc))
      return false;
    value = u.init.initialize(inner, type, value, InitKind::Copy, loc);
  }
  if (value == Bad)
    return false;
  if (const QualType bound = type->isReference() ? type.element() : type;
      object->is_local && !t.specifiers->is_constexpr && !(decision && decision->statement.is_constexpr) &&
      bound->isRecord()) {
    const std::optional<int64_t> tuple_size = u.deduction.tupleSize(cx, bound, loc);
    if (!tuple_size)
      return false;
    if (*tuple_size > 0) {
      object->type = type, object->init = value, object->body = &cx.body();
      SmallVector<Step> steps{{object, value}};
      return u.type_trees.checkAlignas(cx, attrs, type) &&
             (!decision || decide(cx, *object, *decision, *out, &steps)) &&
             bindParts(cx, t, *object, out, scope, &steps) && declareTogether(cx, steps, *out);
    }
  }
  if (value != NodeId::None)
    value = u.init.fullExpression(inner, value);
  if (value == Bad)
    return false;
  object->type = type;
  return u.type_trees.checkAlignas(cx, attrs, type) && initializeBinding(cx, t, *object, value, out) &&
         (!decision || decide(cx, *object, *decision, *out)) && bindParts(cx, t, *object, out, scope);
}

bool Statements::declareTogether(const Cx &cx, std::span<const Step> steps, SmallVector<NodeId> &out) {
  NodeId before = NodeId::None;
  for (auto [v, init] : steps) {
    if (cx.state->num_temporaries) {
      if (v != steps.back().variable) {
        // An extended temporary is destroyed at the end of the scope.
        v->is_temporary = !v->type->isReference(), v->is_extended = true;
        cx.state->extends_destroyed |= u.init.needsDestructor(v->type);
        init = u.nodes.add(cx, NodeKind::CompoundLiteral, v->type, v->loc, init);
        cx.node(init).decl = v;
        cx.node(init).flags = Node::LValue;
        init = u.nodes.toVoid(cx, init);
      }
      if (before != NodeId::None)
        init = u.nodes.add(cx, NodeKind::Comma, cx.typeOf(init), v->loc, before, init);
      before = init;
      if (v != steps.back().variable)
        continue;
    }
    v->init = init = u.init.fullExpression(cx, init);
    if (init == Bad)
      return false;
    out.push_back(declareNode(cx, v, init, v->loc));
  }
  return true;
}

// Not unnamed bit-fields.
static bool hasOwnMembers(const Record &r) {
  return std::ranges::any_of(r.fields, [](const Field *f) { return f->name || f->is_anonymous; });
}

// The nearest bases of `r` that have members, once for each way to them.
static void basesWithMembers(const Record &r, SmallVector<const Record *> &found) {
  for (const BaseClass &b : r.bases)
    if (hasOwnMembers(*b.record))
      found.push_back(b.record);
    else
      basesWithMembers(*b.record, found);
}

std::optional<Statements::BoundParts> Statements::partsOf(const Cx &cx, QualType type, SourceLoc loc) {
  auto fail = [&](const std::string &what) {
    cx.fail(loc, what);
    return std::nullopt;
  };
  const std::string name = "'" + u.print(type) + "'";
  if (type->isComplex())
    return BoundParts{.count = 2};
  if (type->isVector() || (type->isArray() && !type->is_unbounded && !type->is_variable))
    return BoundParts{.count = type->count};
  if (!type->isRecord())
    return fail("cannot bind non-class, non-array type " + name);
  const std::optional<int64_t> tuple_size = u.deduction.tupleSize(cx, type, loc);
  if (!tuple_size)
    return {};
  if (*tuple_size >= 0)
    return BoundParts{.count = uint64_t(*tuple_size), .is_tuple = true};
  if (!u.nodes.requireComplete(cx, type, loc))
    return {};
  if (type->record->is_union)
    return fail("cannot bind union type " + name);
  // All members are in the class or in one base.
  const Record *owner = type->record;
  auto both_have = [&](const Record &a, const Record &b) {
    return fail("cannot bind class type " + name + ": " +
                (&a == type->record ? "both it and its base class '"
                                    : "its base classes '" + u.print(a.type) + "' and '") +
                u.print(b.type) + "' have non-static data members");
  };
  SmallVector<const Record *> bases;
  basesWithMembers(*owner, bases);
  if (!hasOwnMembers(*owner) && !bases.empty()) {
    owner = bases[0];
    for (const Record *other : bases)
      if (other != owner)
        return both_have(*owner, *other);
    SmallVector<uint32_t> path;
    const bool is_ambiguous = findBasePath(*type->record, *owner, path) != 1;
    if (is_ambiguous || !u.operators.mayUseBase(cx, *type->record, *owner))
      return fail(std::string("cannot bind members of ") + (is_ambiguous ? "ambiguous" : "inaccessible") +
                  " base class '" + u.print(owner->type) + "' of " + name);
    bases.clear();
    basesWithMembers(*owner, bases);
  }
  if (!bases.empty())
    return both_have(*owner, *bases[0]);
  BoundParts parts{.owner = owner};
  for (const Field *f : owner->fields)
    if (f->name || f->is_anonymous)
      parts.fields.push_back(f);
  parts.count = parts.fields.size();
  return parts;
}

bool Statements::mayBind(const Cx &cx, QualType type, const BoundParts &parts, SourceLoc loc) {
  if (parts.fields.empty())
    return true;
  const std::string name = "'" + u.print(type) + "'";
  if (parts.owner->is_lambda)
    return cx.failTo(loc, "cannot bind lambda closure type");
  Errors quiet(u);
  Cx attempt = cx;
  attempt.errors = &quiet;
  bool may_use = true;
  for (const Field *f : parts.fields) {
    if (f->is_anonymous)
      return cx.failTo(loc, "cannot bind class type " + name + " because it has an anonymous " +
                                (f->type->record->is_union ? "union" : "struct") + " member");
    if (!u.operators.checkAccess(attempt, *f, loc, type->record, type->record))
      may_use = quiet.is_silent ? (cx.errors->silence(), false)
                                : cx.failTo(loc, std::string("cannot bind ") +
                                                     (f->access == Access::Protected ? "protected" : "private") +
                                                     " member '" + std::string(f->name->name) + "' of " + name);
  }
  return may_use;
}

bool Statements::bindParts(const Cx &cx, const BindingTree &t, Var &object, SmallVector<NodeId> *out, DeclScope *scope,
                           SmallVector<Step> *steps) {
  const SourceLoc loc = object.loc;
  const QualType type = object.type->isReference() ? object.type.element() : object.type;
  const std::optional<BoundParts> parts = partsOf(cx, type, loc);
  if (!parts)
    return false;
  const uint64_t count = parts->count;
  const size_t pack = std::ranges::find_if(t.names, [](const Symbol *s) { return s->is_pack; }) - t.names.begin();
  const bool has_pack = pack != t.names.size();
  if (has_pack ? count + 1 < t.names.size() : count != t.names.size())
    return cx.failTo(loc, "type '" + u.print(type) + "' binds to " + std::to_string(count) +
                              (count == 1 ? " element, but " : " elements, but ") +
                              (t.names.empty()          ? "no"
                               : t.names.size() < count ? "only " + std::to_string(t.names.size())
                                                        : std::to_string(t.names.size())) +
                              (t.names.size() == 1 ? " name was provided" : " names were provided"));
  const size_t pack_size = has_pack ? count + 1 - t.names.size() : 0;
  const std::span<Decl *> elements =
      has_pack ? createPack(cx, *t.names[pack], pack_size, cx.loc(t.extent)) : std::span<Decl *>();
  if (has_pack) {
    Variable::Rare &rare = object.ownRare(u.arena);
    rare.first_in_pack = pack, rare.pack_size = pack_size;
  }
  auto number_of = [&](size_t i) { return object.rare->nameOfPart(i); };
  auto place_of = [&](size_t i) { return cx.base ? cx.base[t.places[number_of(i)]].loc : loc; };
  auto declare = [&](size_t i, Var *v) {
    if (u.unit.written)
      u.unit.written->bindings[&object].push_back(v);
    Symbol &s = *t.names[number_of(i)];
    if (u.references)
      u.references->noteType(&s, v->rare->tuple_element ? v->rare->tuple_element : v->type);
    v->is_repeated = out && s.name->name == "_" && s.prev && s.prev->kind == SymbolKind::Variable;
    if (s.is_pack)
      elements[i - pack] = v;
    else
      setEntity(cx, s, v);
  };
  auto bind_part = [&](size_t i, NodeId alias) {
    if (alias == Bad)
      return false;
    Var *v = u.init.createLocal(cx, cx.typeOf(alias), t.names[number_of(i)]->name, place_of(i));
    v->function = object.is_local ? cx.function() : nullptr;
    v->ownRare(u.arena).alias = alias;
    v->is_binding = true;
    v->body = &cx.body();
    declare(i, v);
    return true;
  };
  if (type->isArray() || type->isVector() || type->isComplex()) {
    for (size_t i = 0; i != count; ++i) {
      const NodeId all = u.operators.nameVariable(cx, object, loc);
      const NodeId part = type->isComplex()
                              ? u.nodes.unary(cx, i ? Tok::Imag : Tok::Real, all, loc)
                              : u.nodes.subscript(cx, all, u.nodes.constant(cx, i, u.types.sizeType(), loc), loc);
      if (part != Bad && type->isComplex())
        cx.node(part).type = u.types.qualified(type.element(), type.quals());
      if (!bind_part(i, part))
        return false;
    }
    return true;
  }
  if (parts->is_tuple) {
    for (size_t i = 0; i != count; ++i) {
      const SourceLoc loc = place_of(i);
      QualType element;
      NodeId init = u.deduction.tupleElement(cx, object, i, element, loc);
      if (init == Bad)
        return false;
      const Node n = cx.node(init);
      // CWG3135: a prvalue needs no reference.
      QualType type = n.isLValue() ? u.types.referenceTo(element, n.isXValue()) : element;
      Var *v = createBinding(cx, t, type, t.names[number_of(i)]->name, loc, out, scope);
      v->ownRare(u.arena).tuple_element = element;
      Cx of_name = cx;
      of_name.initialized_variable = v;
      init = u.init.initialize(of_name, type, init, InitKind::Copy, loc);
      if (init == Bad)
        return false;
      if (steps) {
        v->init = init, v->body = &cx.body();
        steps->push_back({v, init});
        declare(i, v);
        continue;
      }
      if (!initializeBinding(cx, t, *v, u.init.fullExpression(cx, init), out))
        return false;
      declare(i, v);
    }
    return true;
  }
  if (!mayBind(cx, type, *parts, loc))
    return false;
  for (size_t i = 0; i != parts->fields.size(); ++i) {
    const NodeId base = u.overloading.toBase(cx, u.operators.nameVariable(cx, object, loc), *parts->owner, loc);
    if (base == Bad || !bind_part(i, u.operators.memberOf(cx, base, *parts->fields[i], loc)))
      return false;
  }
  return true;
}
} // namespace lamvil::front
