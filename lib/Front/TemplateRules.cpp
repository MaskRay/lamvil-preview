// What the parser checks about declarations of templates.
#include "Front/Parser.h"

namespace lamvil::front {
// In front of the declaration of the name at `at`: no parameter of a template around has it.
void Parser::checkShadow(const Identifier *name, const Token *at) {
  if (!name || !name->names_parameter || !depth || trial_depth)
    return;
  for (const Scope *s = scope; s->kind != Scope::Namespace; s = s->parent)
    if (s->findKnown(name)) {
      if (s->kind == Scope::TemplateParams)
        note(at, "declaration of '" + std::string(name->name) + "' shadows template parameter");
      return;
    }
}

// template <class... T> struct A { template <T... N, class U> struct B; };
static bool isExpansion(const TemplateParamTree *p) {
  return p->is_pack && ((p->type && hasPack(p->type)) ||
                        std::ranges::any_of(p->params, [](const TemplateParamTree *q) { return hasPack(q->type); }));
}

// The lists in front of a declaration belong to the classes in front of the last "::" of `n`, from the outermost one
// on. Missing ones are added. `word`: its name; `first`: its beginning. `has_own`: the last one is of what it declares.
bool Parser::matchLists(const NameTree *n, std::vector<TemplateList> &lists, bool is_friend, const Token *word,
                        const Token *first, bool &has_own) {
  has_own = !lists.empty();
  const NameTree *s = n ? n->scope() : nullptr;
  if (trial_depth || (!s && lists.size() < 2 && !(n && n->has_args)) || (n && n->mask & HasError))
    return true;
  // From the innermost one on. An instance needs an empty list, a template its own parameters.
  struct Around {
    const TemplateTree *tmpl = nullptr;
    const Class *instance = nullptr;
    const NameTree *name = nullptr;
  };
  std::vector<Around> classes;
  bool is_member = false;
  // Members of an explicit specialization are declared like those of a class.
  auto is_special = [](const TemplateTree *tt) { return tt && tt->is_specialization && tt->params.empty(); };
  auto add_instances = [&](const Class *c) {
    while (c && !is_special(c->tree ? c->tree->tmpl : nullptr)) {
      if (c->tmpl)
        classes.push_back({nullptr, c, nullptr});
      c = c->scope && c->scope->kind == DeclScope::Class ? as<Class>(c->scope->owner) : nullptr;
    }
  };
  auto add_trees = [&](const ClassTree *c) {
    while (c && !is_special(c->tmpl)) {
      if (c->tmpl)
        classes.push_back({c->tmpl, nullptr, s});
      const Scope *const around = c->symbol ? c->symbol->scope : nullptr;
      c = around && around->kind == Scope::Class ? as<ClassTree>(around->owner) : nullptr;
    }
  };
  const Restore<bool> own(is_own_name, true);
  for (bool is_last = !s; !is_last;) {
    const ScopeRef r = scopeOf(*s);
    is_last = true, is_member |= r.kind != ScopeRef::Namespace;
    if (r.kind == ScopeRef::Instance) {
      add_instances(r.cls);
    } else if (r.kind == ScopeRef::Tree && s->in()) {
      if (r.tree->tmpl)
        classes.push_back({r.tree->tmpl, nullptr, s});
      add_instances(s->in());
    } else if (r.kind == ScopeRef::Tree) {
      add_trees(r.tree);
    } else if (r.kind == ScopeRef::Dependent) {
      const Symbol *const of = targetOf(s->symbol);
      if (!of || of->kind != SymbolKind::Template || !s->has_args || !patternOf(*of) ||
          patternOf(*of)->kind != DeclTreeKind::Class)
        return true;
      classes.push_back({as<TemplateTree>(of->tree), nullptr, s});
      if (s->in())
        add_instances(s->in());
      else if (s->scope())
        s = s->scope(), is_last = false;
      else if (of->scope->kind == Scope::Class)
        add_trees(as<ClassTree>(of->scope->owner));
    } else if (r.kind != ScopeRef::Namespace) {
      return true;
    }
  }
  size_t i = 0;
  bool has_params = false;
  auto add_missing = [&] {
    if (has_params)
      return reject(word, "cannot specialize a member of an unspecialized template");
    if (!complain(word, no_list))
      return false;
    lists.insert(lists.begin() + i++, {{}, scope, nullptr, first, first});
    return true;
  };
  for (const Around &c : std::views::reverse(classes)) {
    const TemplateList *const list = i < lists.size() ? &lists[i] : nullptr;
    if (list && list->params.empty() && has_params)
      return reject(word, "cannot specialize (with 'template<>') a member of an unspecialized template");
    has_params |= list && !list->params.empty();
    if (c.instance) {
      if (list && !list->params.empty())
        return reject(list->keyword, "template parameter list matching the non-templated nested type '" +
                                         u.print(c.instance->type) + "' should be empty ('template<>')");
      if (!list && !is_friend && !add_missing())
        return false;
      i += bool(list);
      continue;
    }
    if (is_friend && !(list && has_params && c.name->mask & listAt(list->params[0]->depth)))
      continue;
    if (!list)
      return reject(word,
                    "template specialization or definition requires a template parameter list corresponding to the "
                    "nested type '" +
                        wordsOf(c.name->extent) + "'");
    if (!is_friend && !checkSameParams(c.tmpl->params, list->params, list->keyword))
      return false;
    ++i;
  }
  has_own = i < lists.size();
  if (!has_own)
    return !(n && n->has_args) || is_friend || (has_own = add_missing());
  const auto extra = lists.begin() + i;
  bool is_known = true;
  for (auto p = extra; p != lists.end() - 1; ++p)
    is_known &= p->params.empty();
  has_params |= !is_known && is_member;
  if (extra != lists.end() - 1) {
    const std::string message = "extraneous template parameter list in template specialization";
    if (!is_known && !lists.back().params.empty())
      return reject(extra->keyword, message + " or out-of-line template definition");
    if (!complain(extra->keyword, message + (is_known ? "" : " or out-of-line template definition")))
      return false;
    lists.erase(extra, lists.end() - 1);
  }
  return !has_params || !lists.back().params.empty() ||
         reject(word, "cannot specialize (with 'template<>') a member of an unspecialized template");
}

// The same for a function or variable.
bool Parser::matchLists(Declarator &d, std::vector<TemplateList> &lists, bool is_friend, const Token *first) {
  const NameTree *const in = d.id->scope();
  const bool is_open = in && in->mask & ~UsesFrame && !is_friend;
  // Most members: template <class T> void A<T>::f() {}, and templates of them.
  if (is_open && !in->in() && !d.id->has_args && cls && cls->depth == 1 && cls->tmpl && !lists.empty() &&
      lists.size() < 3 && !lists[0].params.empty() && !lists.back().params.empty()) {
    d.has_own_list = lists.size() == 2;
    return checkSameParams(cls->tmpl->params, lists[0].params, lists[0].keyword);
  }
  if (!is_friend && !checkMemberScope(*d.id, lists, /*friend_at=*/nullptr))
    return false;
  const Restore<bool> own(is_own_name, true);
  if (is_open && !lists.empty() && scopeOf(*in).kind == ScopeRef::Dependent)
    return bool(failInScope(*d.id, "no member"));
  if (!matchLists(d.id, lists, is_friend, d.at, first, d.has_own_list))
    return false;
  // friend and template <> void A<int>::f(); names the member of the instance.
  if (is_friend && !d.has_own_list && !lists.empty() && lists.back().params.empty())
    lists.clear();
  return true;
}

// The packs and default arguments of a list. `old`: the first declaration of the same template.
void Parser::checkParams(TemplateParamTrees params, const TemplateTree *old, ParamsOf of) {
  if (trial_depth)
    return;
  bool has_default = false, is_missing = false;
  for (size_t i = 0; i != params.size(); ++i) {
    TemplateParamTree &p = *params[i];
    const Token *const at = &tokens[p.base + p.extent.at];
    if (p.is_pack) {
      if (&p != params.back() && (of == ParamsOf::Other || of == ParamsOf::Concept) && !isExpansion(&p) &&
          !note(at, "template parameter pack must be the last template parameter"))
        return;
      continue;
    }
    if (p.has_default && (of == ParamsOf::Member || of == ParamsOf::Friend)) {
      p.has_default = false;
      if (!note(at, of == ParamsOf::Friend ? "default template argument not permitted on a friend template"
                                           : "cannot add a default template argument to the definition of a member of "
                                             "a class template"))
        return;
    }
    bool has_old = false;
    for (const TemplateTree *d = old && old->last ? old->last : old; d && !has_old; d = d->previous)
      has_old = i < d->params.size() && d->params[i]->has_default;
    if (p.has_default && has_old &&
        !note(&tokens[p.base + p.default_at], "template parameter redefines default argument"))
      return;
    has_default |= p.has_default;
    if (has_default && !p.has_default && !has_old && of == ParamsOf::Other) {
      is_missing = true;
      if (!note(at, "template parameter missing a default argument"))
        return;
    }
  }
  for (TemplateParamTree *p : params)
    p->has_default &= !is_missing;
}

static bool hasDefault(const Symbol &tmpl, const TemplateParamTree &p, size_t i) {
  const TemplateTree *d = tmpl.kind == SymbolKind::Template ? as<TemplateTree>(tmpl.tree) : nullptr;
  for (d = d && d->last ? d->last : d; d; d = d->previous)
    if (i < d->params.size() && d->params[i]->has_default)
      return true;
  return p.has_default;
}

static std::string kindOf(const Symbol &tmpl) {
  if (tmpl.kind == SymbolKind::TemplateParam)
    return "template template parameter";
  const DeclTree *of = patternOf(tmpl);
  return !of                                 ? "concept"
         : of->kind == DeclTreeKind::Class   ? "class template"
         : of->kind == DeclTreeKind::Typedef ? "alias template"
                                             : "variable template";
}

// The kinds and the number of the arguments of the template that `n` names, but not of a function: others can have its
// name. `num_in_front`: of a concept, those that the declaration gives.
void Parser::checkArgs(NameTree &n, unsigned num_in_front) {
  const Symbol *s = targetOf(n.symbol);
  if (s && s->kind == SymbolKind::Class && s->is_injected && as<ClassTree>(s->tree)->tmpl) {
    const TemplateTree &own = *as<ClassTree>(s->tree)->tmpl;
    s = own.primary ? own.primary : own.symbol;
  }
  if (!s || !s->tree || (s->kind != SymbolKind::Template && s->kind != SymbolKind::TemplateParam) || n.mask & HasError)
    return;
  TemplateParamTrees params;
  if (s->kind == SymbolKind::Template) {
    const auto &tt = *as<TemplateTree>(s->tree);
    // One of the compiler shows no parameters.
    if (tt.params.empty() || tt.has_param_error || (tt.pattern && tt.pattern->kind == DeclTreeKind::Function))
      return;
    params = tt.params;
  } else {
    params = as<TemplateParamTree>(s->tree)->params;
  }
  auto wrong = [&](uint32_t at, std::string message) {
    n.mask |= HasError;
    complain(&tokens[base + at], std::move(message));
  };
  auto wrong_number = [&](const char *number) {
    wrong(n.extent.at, "too " + std::string(number) + " template arguments for " + kindOf(*s) + " '" +
                           std::string(s->name->name) + "'");
  };
  // Arguments of the class around can make several parameters of a pack.
  if (std::ranges::any_of(params, isExpansion))
    return;
  bool has_pack = num_in_front && params[0]->is_pack;
  size_t next = num_in_front;
  for (const ArgTree &a : n.args()) {
    if (next == params.size() && !has_pack)
      return wrong_number("many");
    if (a.is_expansion)
      return;
    const TemplateParamTree &p = *params[has_pack ? params.size() - 1 : next++];
    has_pack |= p.is_pack;
    // Whether the name of a member is a type, only an instance tells.
    const bool is_name = a.type ? a.type->kind == TypeTreeKind::Name || a.type->kind == TypeTreeKind::Deduced
                                : a.value && a.value->kind == ExprKind::Name;
    const NameTree *const name = a.tmpl ? a.tmpl : !is_name ? nullptr : a.type ? a.type->name : a.value->name;
    const bool is_unknown = name && !name->symbol;
    // decltype(x)::A, where the type of the local variable is known later.
    if (is_unknown && name->mask == UsesFrame)
      continue;
    switch (p.param_kind) {
    case SymbolKind::TypeParam:
      if (a.value)
        return wrong(a.first, std::string("template argument for template type parameter must be a type") +
                                  (is_unknown ? "; did you forget 'typename'?" : ""));
      if (a.tmpl && !is_unknown)
        return wrong(a.first, "use of " + kindOf(*targetOf(name->symbol)) + " '" + std::string(name->id->name) +
                                  "' requires template arguments");
      break;
    case SymbolKind::ValueParam:
      if (a.tmpl || (a.type && a.type->kind != TypeTreeKind::Function))
        return wrong(a.first, "template argument for non-type template parameter must be an expression");
      break;
    default:
      if ((a.value && !is_unknown) ||
          (a.type && !(name && name->symbol && !name->has_args && namesTemplate(name->symbol))))
        return wrong(
            a.value ? a.value->extent.at : a.first,
            "template argument for template template parameter must be a class template or type alias template");
    }
  }
  // A using-declaration finds the template without a definition that waits.
  if (next < params.size() && !params[next]->is_pack && !hasDefault(*s, *params[next], next) &&
      !(s->kind == SymbolKind::Template && u.readDefinitions(s->tree) && hasDefault(*s, *params[next], next)))
    wrong_number("few");
}

const NameTree *Parser::templateIn(const TypeTree *type) {
  while (type && type->kind != TypeTreeKind::Deduced)
    type = type->element;
  return type ? type->name : nullptr;
}

void Parser::needsArgs(const NameTree *name) {
  if (name)
    complain(&tokens[base + name->extent.at], "use of " + kindOf(*targetOf(name->symbol)) + " '" +
                                                  std::string(name->id->name) + "' requires template arguments");
}

// Whether the declaration behind `list` can be one of a template. `is_friend_function`: then it is not one of the
// class.
void Parser::checkTemplatePlace(const TemplateList &list, bool is_friend_function) {
  if (is_extern_c)
    complain(list.keyword, "templates must have C++ linkage");
  else if (cls && cls->function)
    complain(list.keyword, is_friend_function ? "templates can only be declared in namespace or class scope"
                                              : "templates cannot be declared inside of a local class");
}

// Behind the name of a partial specialization, at `at`.
void Parser::addPartial(TemplateTree &tt, const Token *at) {
  if (trial_depth)
    return;
  for (TemplateParamTree *p : tt.params)
    if (std::exchange(p->has_default, false) && tt.pattern->kind == DeclTreeKind::Class)
      note(&tokens[p->base + p->default_at], "default template argument in a class template partial specialization");
  as<TemplateTree>(tt.primary->tree)->partials.push_back(&tt, arena);
  // Deductions::checkPartial looks at it even if nothing uses the template.
  if (u.options.reads_all && !u.diags.sources.isChecked(at->loc))
    u.unnamed.push(&tt);
}

//===----------------------------------------------------------------------===//
// Names that are declared again
//===----------------------------------------------------------------------===//

// `s` is new in its scope. Of two templates with one name, or a template and something else, both are functions;
// otherwise the name keeps its meaning.
bool Parser::checkKind(Symbol &s, const Token *at) {
  if (s.kind == SymbolKind::Template && !declaresFunction(s))
    for (const Symbol *o = s.prev; o; o = o->prev)
      if (o->is_injected)
        return complain(at, "member '" + std::string(s.name->name) + "' has the same name as its class");
  const Symbol *old = s.prev;
  // struct A { friend int f(A); };   template <class T> struct f;
  while (old && ((old->is_hidden && old->is_templated) || old->is_injected || old->order > s.order))
    old = old->prev;
  if (!old || s.is_broken || (s.kind != SymbolKind::Template && old->kind != SymbolKind::Template))
    return true;
  const DeclTree *const pattern = s.kind == SymbolKind::Template ? patternOf(s) : nullptr;
  const bool is_class = pattern && pattern->kind == DeclTreeKind::Class,
             is_alias = pattern && pattern->kind == DeclTreeKind::Typedef;
  if (is_alias)
    --at;
  if (old->kind == SymbolKind::Using && !old->through()) {
    const Symbol &target = *targetOf(const_cast<Symbol *>(old));
    if (target.kind == SymbolKind::Using || target.kind == SymbolKind::Invalid ||
        (declaresFunction(s) &&
         (declaresFunction(target) || target.kind == SymbolKind::Class || target.kind == SymbolKind::Enum)))
      return true;
    s.scope->remove(s);
    if (is_class)
      at = &tokens[pattern->base + pattern->extent.first];
    const bool is_set = s.scope->kind == Scope::Class && declaresFunction(target);
    note(at, is_alias || !pattern || (is_set && !is_class)
                 ? "redefinition of '" + std::string(s.name->name) + "' as different kind of symbol"
                 : "declaration conflicts with target of using declaration already in scope");
    return false;
  }
  const bool is_type = s.kind == SymbolKind::Class || s.kind == SymbolKind::Enum,
             was_type = old->kind == SymbolKind::Class || old->kind == SymbolKind::Enum;
  if (declaresFunction(s) ? declaresFunction(*old) || was_type : is_type && declaresFunction(*old))
    return true;
  s.scope->remove(s);
  const bool is_member =
      s.scope->kind == Scope::Class && declaresVariable(s) && s.kind == old->kind && declaresVariable(*old);
  note(at, s.kind == SymbolKind::Field || is_member
               ? "duplicate member '" + std::string(s.name->name) + "'"
               : "redefinition of '" + std::string(s.name->name) + "' as different kind of symbol");
  return false;
}

// Leaves out the declaration that `t` is in because of something at `at`. What it names keeps its meaning.
bool Parser::reject(const Token *at, std::string message) {
  reportAt(at->loc, std::move(message));
  const Token *end = t;
  while (!end->is(Tok::Semi) && !end->is(Tok::LBrace) && !end->is(Tok::RBrace) && !end->is(Tok::Eof))
    end = after(end);
  if (end->is(Tok::LBrace))
    end = after(end);
  stop(t);
  failed_at = nullptr, resume_at = end + end->is(Tok::Semi);
  return false;
}

// `first`: of the declaration that has the parameters `later`.
bool Parser::checkSameParams(TemplateParamTrees old, TemplateParamTrees later, const Token *first) {
  const std::string message = u.templates.differenceOf(old, later, first);
  return message.empty() || reject(first, message);
}

// Whether the types and constraints are the same without a look at what the names in them mean.
static bool hasSameTypes(const TemplateTree &a, const TemplateTree &b) {
  if (a.requires_clause || b.requires_clause)
    return false;
  return std::ranges::equal(a.params, b.params, [](const TemplateParamTree *p, const TemplateParamTree *q) {
    const TypeTree *x = p->type, *y = q->type;
    if (p->constraint || q->constraint || !x || !y)
      return !p->constraint && !q->constraint && !x && !y;
    return x->kind == y->kind &&
           (x->kind == TypeTreeKind::Builtin
                ? x->builtin == y->builtin
                : x->kind == TypeTreeKind::Name && !x->mask && !y->mask && x->name->symbol == y->name->symbol);
  });
}

// In a class template its arguments decide whether two constraints are the same, but not whether there are any.
bool Parser::checkConstrained(const TemplateTree &old, const TemplateTree &later, const Token *at) {
  if (!old.requires_clause != !later.requires_clause)
    return reject(at, "requires clause differs in template redeclaration");
  return std::ranges::equal(
             old.params, later.params, {}, [](const TemplateParamTree *p) { return !p->constraint; },
             [](const TemplateParamTree *p) { return !p->constraint; }) ||
         reject(at, "type constraint differs in template redeclaration");
}

// Whether `later` can declare the template `s` again, which has the same name and is of the same kind.
bool Parser::checkAgain(Symbol &s, TemplateTree &later) {
  const TemplateTree &old = *as<TemplateTree>(s.tree);
  if (trial_depth || u.isBroken(s.name))
    return true;
  if (!checkSameParams(old.params, later.params, &tokens[later.base + later.extent.first]))
    return false;
  const Token *at = &tokens[later.base + later.extent.at];
  if ((old.depth || later.depth) && !checkConstrained(old, later, at))
    return false;
  const bool is_class_or_variable = later.pattern && later.pattern->kind != DeclTreeKind::Typedef;
  if (old.depth || later.depth || (is_class_or_variable && hasSameTypes(old, later)))
    return true;
  const std::string message = u.templates.differenceOf(s, later, at);
  return message.empty() || reject(at, message);
}

// An attribute for the visibility is the same in all declarations. `at`: the later one.
bool Parser::checkVisibility(const ClassTree &old, const ClassTree &later, const Token *at) {
  auto visibility_of = [&](const ClassTree &c) -> hir::Visibilities {
    Attributes a;
    if (std::ranges::none_of(c.attributes(), [](const AttributeTree &t) {
          const std::string_view name = t.name ? hir::plainAttribute(t.name->name) : "";
          return name == "visibility" || name == "type_visibility";
        }))
      return {};
    Errors errors(u);
    Cx cx;
    cx.errors = &errors, cx.base = &tokens[c.base];
    u.type_trees.attributesOf(cx, c.attributes(), a);
    return {a.own_visibility, a.type_visibility};
  };
  auto differ = [](uint8_t a, uint8_t b) { return a && b && a != b; };
  const hir::Visibilities x = visibility_of(later), y = x.symbols || x.type ? visibility_of(old) : x;
  return !(differ(x.symbols, y.symbols) || differ(x.type, y.type)) || trial_depth ||
         note(at, "visibility does not match previous declaration");
}

//===----------------------------------------------------------------------===//
// Where specializations and instantiations are
//===----------------------------------------------------------------------===//

static const Scope *realOf(const Scope *s) {
  while (s->kind == Scope::TemplateParams)
    s = s->parent;
  return s->real() ? s->real() : s;
}

static bool encloses(const Scope *outer, const Scope *s) {
  while (s != outer && s->parent)
    s = realOf(s->parent);
  return s == outer;
}

// Whether names of `outer` find what `s` declares, which is `outer` or an inline namespace in it.
static bool isSetOf(const Scope *outer, const Scope *s) {
  while (s != outer && s->is_inline)
    s = realOf(s->parent);
  return s == outer;
}

static std::string quotedName(const Scope &s) {
  const Identifier *name = s.owner ? s.owner->name : s.entity() ? s.entity()->name : nullptr;
  return "'" + (name ? std::string(name->name) : "(anonymous namespace)") + "'";
}

static std::string notEnclosed(const std::string &name, const Scope &here, const Scope &home) {
  return !home.parent ? "definition or redeclaration of '" + name + "' cannot name the global scope"
                      : "cannot define or redeclare '" + name + "' here because namespace " + quotedName(here) +
                            " does not enclose namespace " + quotedName(home);
}

// `n`: of a declarator or tag in `here`, whose scope is entered if it is not the global one.
bool Parser::checkEnclosed(const NameTree &n, const std::string &name, const Scope &here, const Token *at) {
  const Scope *const from = realOf(&here), *const home = n.scope() || n.type() ? realOf(scope) : &u.global;
  return trial_depth || from->kind != Scope::Namespace || encloses(from, home) ||
         complain(at, notEnclosed(name, *from, *home));
}

// A specialization of `s` behind `list` is in a namespace around it. `what`: of what kind it is.
bool Parser::checkPlace(const Symbol &s, const TemplateList &list, const NameTree *n, const char *what,
                        const Token *at) {
  if (trial_depth || !s.scope)
    return true;
  const Scope *const here = realOf(list.scope), *const home = realOf(s.scope);
  const std::string name = "'" + std::string(s.name->name) + "'";
  const bool is_function = declaresFunction(s), is_qualified = n && n->isQualified();
  if (here->kind == Scope::Block || here->kind == Scope::Params)
    return true;
  if (is_function && !is_qualified)
    return here->kind != Scope::Namespace || isSetOf(here, home) ||
           fail(at, "no function template matches function template specialization " + name);
  if (here->kind == Scope::Class ? here == home : encloses(here, home))
    return true;
  std::string message = std::string(what) + " specialization of " + name;
  if (is_qualified && !n->has_args && (is_function || s.kind == SymbolKind::Variable))
    message = notEnclosed(std::string(s.name->name), *here, *home);
  else if (home == &u.global)
    message += " must occur at global scope";
  else if (home->kind == Scope::Class)
    message += " not in class " + quotedName(*home) + " or an enclosing namespace";
  else
    message += " not in a namespace enclosing " + quotedName(*home);
  return here->kind == Scope::Class ? reject(at, message) : note(at, message);
}

// An explicit instantiation of `s` in `here`.
bool Parser::checkInstantiation(const Symbol &s, const Scope *here, const NameTree &n, const Token *at) {
  if (trial_depth || !s.scope)
    return true;
  here = realOf(here);
  const Scope *home = realOf(s.scope);
  while (home->kind != Scope::Namespace)
    home = realOf(home->parent);
  // Something else of the name can be the template: "using ::f;" next to it.
  for (const Symbol *o = n.isQualified() || s.kind == SymbolKind::Template ? nullptr : here->findKnown(s.name); o;
       o = o->prev)
    if (o->kind == SymbolKind::Template)
      return true;
  const DeclTree *of = patternOf(s);
  const bool is_variable = of && of->kind == DeclTreeKind::Variable, is_qualified = n.isQualified() || is_variable;
  if (is_qualified ? encloses(here, home) : isSetOf(here, home))
    return true;
  std::string name(s.name->name);
  Cx cx;
  Errors quiet(u);
  cx.errors = &quiet, cx.base = &tokens[base];
  if (ArgList args; is_variable && n.has_args && u.templates.argsOf(cx, n.args(), args))
    name += print(args);
  std::string message = "explicit instantiation of '";
  if (home == &u.global)
    message += name + "' must occur at global scope";
  else if (is_qualified)
    message += name + "' not in a namespace enclosing " + quotedName(*home);
  else
    message += (home->entity() ? hir::qualifiedName(*home->entity()) + "::" : "") + name +
               "' must occur in namespace " + quotedName(*home);
  return u.isAnyBroken({s.name}, /*is_lookup=*/false) || note(at, message);
}

// Behind the name of a concept.
void Parser::checkConcept(const TemplateTree &tt, const Token *word, size_t num_lists) {
  if (declarationScope()->kind != Scope::Namespace)
    return void(note(word, "concept declarations may only appear in global or namespace scope"));
  if (num_lists > 1)
    return void(note(word, "extraneous template parameter list in concept definition"));
  if (tt.params.empty())
    return void(note(word, "concept template parameter list must have at least one parameter; explicit specialization "
                           "of concepts is not allowed"));
  checkParams(tt.params, nullptr, ParamsOf::Concept);
  if (tt.requires_clause ||
      std::ranges::any_of(tt.params, [](const TemplateParamTree *p) { return p->constraint != nullptr; }))
    note(word, "concept cannot have associated constraints");
}
} // namespace lamvil::front
