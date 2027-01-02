//===- Templates.cpp - Parameters, arguments and instances ----------------===//
#include "Front/References.h"
#include "Front/Unit.h"
#include "Front/Walk.h"
#include "HIR/Mangle.h"
#include <bit>

namespace lamvil::front {
//===----------------------------------------------------------------------===//
// Environments
//===----------------------------------------------------------------------===//

static bool isAnyDependent(std::span<const TemplateArg> args) {
  return std::any_of(args.begin(), args.end(), [](const TemplateArg &a) { return a.isDependent(); });
}

const Env *Templates::bind(const Env *outer, uint32_t depth, std::span<const TemplateArg> args) {
  Env e{Env::Args};
  e.depth = depth, e.outer = outer, e.args = u.arena.copy(args);
  e.open = (outer ? outer->open : 0) | (isAnyDependent(args) ? listAt(depth) : 0);
  return &u.envs.emplace_back(e);
}

const Env *Templates::open(const Env *outer, uint32_t depth) {
  Env e{Env::Args};
  e.is_open = true, e.depth = depth, e.outer = outer;
  e.open = (outer ? outer->open : 0) | listAt(depth);
  return &u.envs.emplace_back(e);
}

// How many lists stand for themselves.
static unsigned levelOf(const Env *env) {
  unsigned level = 0;
  for (; env; env = env->outer)
    level += env->kind == Env::Args && env->is_open;
  return level;
}

Class *Templates::classAround(const DeclScope *s) {
  return s && s->kind == DeclScope::Class ? as<Class>(s->owner) : nullptr;
}

uint32_t Templates::depthIn(const DeclScope *s) {
  for (const Class *c = classAround(s); c; c = classAround(c->scope))
    if (c->instance)
      return c->instance->depth;
  return 0;
}

bool Templates::failDepth(Errors &errors, SourceLoc loc) {
  const std::string message = "recursive template instantiation exceeded maximum depth of " + std::to_string(max_depth);
  if (errors.isQuiet() && !u.loud.has_failed)
    u.loud.report(loc, message);
  errors.report(loc, message);
  // What the others say would follow from it.
  u.diags.limit = u.diags.num_earlier + 1;
  return false;
}

bool Templates::checkDepth(const Cx &cx, SourceLoc loc) {
  return (cx.instance_depth <= max_depth && !u.isStackLow()) || failDepth(u.loud, loc);
}

bool Templates::enter(const Cx &cx, const Tmpl &t, const Env *env, Cx &out) {
  if (cx.instance_depth >= max_depth || u.isStackLow())
    return failDepth(*cx.errors, t.loc);
  out = {};
  out.env = env, out.errors = cx.errors, out.is_instance = true;
  out.base = t.tree ? &u.tokens[t.tree->base] : cx.base;
  out.instance_depth = cx.instance_depth + 1;
  out.access_class = classAround(t.scope);
  // The names of a friend and of an inherited constructor have the access of the class that declares it.
  if ((!out.access_class || t.inherited) && t.env && t.env->kind == Env::OfClass)
    out.access_class = t.env->cls;
  // A friend in a class that is no template has no environment: class A { using I = int; template <class T, I = 0>
  // friend void f(T) {} };
  const Scope *const around = t.tree && t.tree->params_scope ? t.tree->params_scope->parent : nullptr;
  if (!out.access_class && !t.env && around && around->kind == Scope::Class)
    out.access_class = u.lookup.classOfTree(out, *as<ClassTree>(around->owner));
  if (const auto *c = as<Class>(out.access_class)) {
    // Of a lambda in an expansion.
    out.pack_index = c->pack_index;
    // The parameters of a lambda can name the object around it.
    if (c->is_lambda && c->function && c->function->this_param)
      out.this_type = c->function->this_param->type;
  }
  return true;
}

bool Templates::argOfParam(const Cx &cx, const Symbol &s, TemplateArg &a) {
  const Env *env = u.lookup.envOf(cx.env, s);
  if (!env || env->kind != Env::Args || s.slot >= env->args.size())
    return false;
  a = env->args[s.slot];
  if (a.kind != TemplateArg::Pack)
    return a.kind != TemplateArg::None && a.kind != TemplateArg::Invalid;
  // Without an index: the only element, if that stands for more of them.
  const bool is_single = cx.pack_index < 0 && a.count == 1 && a.pack[0].is_expansion;
  if (!is_single && (cx.pack_index < 0 || uint32_t(cx.pack_index) >= a.count))
    return false;
  a = a.pack[is_single ? 0 : cx.pack_index];
  a.is_expansion = false;
  if (a.kind == TemplateArg::Type && a.type->kind == TypeKind::PackExpansion)
    a.type = a.type.element();
  return a.kind != TemplateArg::Invalid;
}

Decl *Templates::declarationOf(Identifier *name, const TemplateArg &a) {
  switch (a.kind) {
  case TemplateArg::Type:
    return u.create<Decl>(DeclKind::Typedef, 0, name, a.type);
  case TemplateArg::Template: {
    auto *d = u.create<UsingDecl>(DeclKind::Using, 0, name, {});
    d->target = const_cast<Decl *>(a.decl);
    return d;
  }
  case TemplateArg::Pack: {
    auto *p = u.create<PackDecl>(DeclKind::Pack, 0, name, {});
    SmallVector<Decl *> elements;
    for (const TemplateArg &e : a.elements())
      elements.push_back(declarationOf(name, e));
    p->elements = u.arena.copy(std::span<Decl *const>(elements));
    return p;
  }
  default: {
    auto *v = u.create<ValueDecl>(DeclKind::Value, 0, name, a.type);
    v->arg = a;
    return v;
  }
  }
}

//===----------------------------------------------------------------------===//
// Parameters that stand for themselves
//===----------------------------------------------------------------------===//

Tmpl &Templates::paramTemplate(uint64_t index, Identifier *name) {
  Tmpl *&p = u.param_templates[index];
  if (!p) {
    p = u.create<Tmpl>(DeclKind::Template, 0, name, {});
    p->template_kind = Template::Param;
    p->index = index, p->typed = State::Known;
  }
  // One stands for all parameters in a place, and only a named one is written with arguments.
  if (!p->name)
    p->name = name;
  return *p;
}

// The number is that of no parameter: nothing is deduced for it.
Tmpl &Templates::dependentTemplate(QualType name) {
  Tmpl &t = paramTemplate(uint64_t(1) << 63 | reinterpret_cast<uintptr_t>(name.raw()->canonical), name->name);
  t.dependent = name;
  return t;
}

TemplateArg Templates::dependentArg(const TemplateParam &p, unsigned level, unsigned index) {
  TemplateArg a;
  if (p.kind == TemplateParam::Type) {
    a = TemplateArg::ofType(u.types.templateParam(level, index, p.is_pack, p.name));
  } else if (p.kind == TemplateParam::Template) {
    a = TemplateArg::ofTemplate(&paramTemplate(uint64_t(level) << 32 | index, p.name));
    a.value = 1;
  } else {
    a.kind = TemplateArg::Tokens;
    a.type = p.type;
    a.text = u.lookup.special("T" + std::to_string(level) + "_" + std::to_string(index));
    a.param = index + 1;
    a.count = p.is_pack;
  }
  return a;
}

std::span<const TemplateArg> Templates::openArgs(std::span<const TemplateArg> args, const Env *outer) {
  ArgList open(args.begin(), args.end());
  for (size_t i = 0; i != open.size(); ++i) {
    const bool is_pack = open[i].kind == TemplateArg::Pack;
    const TemplateArg a = is_pack && open[i].count ? open[i].pack[0] : open[i];
    TemplateParam p;
    p.kind = a.kind == TemplateArg::Type || a.kind == TemplateArg::Pack ? TemplateParam::Type
             : a.kind == TemplateArg::Template                          ? TemplateParam::Template
                                                                        : TemplateParam::Value;
    p.type = a.type;
    p.name = p.kind == TemplateParam::Value    ? nullptr
             : a.kind == TemplateArg::Template ? a.decl->name
             : a.type                          ? a.type->name
                                               : nullptr;
    p.is_pack =
        is_pack || (a.kind == TemplateArg::Type ? a.type->is_variadic : a.kind == TemplateArg::Tokens && a.count);
    open[i] = dependentArg(p, levelOf(outer), i);
  }
  return u.arena.copy(std::span<const TemplateArg>(open));
}

const Env *Templates::inPattern(const Env *env) {
  if (!env)
    return nullptr;
  if (env->kind == Env::OfClass) {
    const Class *const c = env->cls->is_open || !env->cls->tree ? nullptr : u.lookup.classOfTree({}, *env->cls->tree);
    return c && c->is_open ? c->inner : env;
  }
  const Env *const outer = inPattern(env->outer);
  if (outer == env->outer)
    return env;
  Env own = *env;
  own.outer = outer, own.open |= outer->open;
  if (own.kind == Env::Args && own.is_open) {
    // More lists around it stand for themselves now, and its parameters have the number of the list.
    own.args = openArgs(own.args, outer);
  }
  return &u.envs.emplace_back(own);
}

TemplateArg Templates::packOf(std::span<const TemplateArg> elements) {
  TemplateArg a;
  a.kind = TemplateArg::Pack;
  a.count = elements.size();
  a.pack = u.arena.copy(elements).data();
  return a;
}

//===----------------------------------------------------------------------===//
// Templates
//===----------------------------------------------------------------------===//

// Calls `fn` for the declarations of the template, the definition and those before it first, until one gives something.
template <class F> static auto findDeclaration(const Tmpl &t, F fn) -> decltype(fn(*t.tree)) {
  TemplateTree *const trees[] = {t.tree ? t.tree->definition : nullptr, t.tree ? t.tree->last : nullptr, t.tree};
  for (TemplateTree *first : trees)
    for (TemplateTree *d = first; d; d = d->previous)
      if (auto found = fn(*d))
        return found;
  return {};
}

static bool hasBody(const TemplateTree &t) {
  if (t.value)
    return true;
  switch (t.pattern->kind) {
  case DeclTreeKind::Class:
    return as<ClassTree>(t.pattern)->is_definition;
  case DeclTreeKind::Function:
    return as<FunctionTree>(t.pattern)->is_definition;
  default:
    return true;
  }
}

static TemplateTree *knownDefinition(const Tmpl &t) {
  return findDeclaration(t, [](TemplateTree &d) { return hasBody(d) ? &d : nullptr; });
}

TemplateTree *Templates::definitionOf(const Tmpl &t) {
  u.readDefinitions(t.tree);
  return knownDefinition(t);
}

Templates::Definition Templates::definitionOf(const Fn &f) {
  if (!f.tree || f.tree->definition)
    return {f.tree ? f.tree->definition : nullptr, f.env};
  auto friend_of = [&](const Decl *d) {
    const auto it = u.friend_definitions.find(d);
    return it != u.friend_definitions.end() ? it->second : nullptr;
  };
  if (const auto *own = as<Fn>(friend_of(&f)))
    return {own->tree, own->env};
  if (!f.instance || !f.instance->from || f.instance->is_explicit_specialization)
    return {};
  // The friend that the instance was made of has no body. One in the namespace joins it with its entity.
  const auto &from = as<Tmpl>(*f.instance->from);
  if (from.is_hidden)
    for (Symbol *s = from.tree->symbol->scope->find(from.name); s; s = s->prev)
      if (s->kind == SymbolKind::Template && !s->is_templated)
        u.lookup.entityOf({}, *s);
  const auto *own = as<Tmpl>(friend_of(&from));
  const Tmpl &t = own ? *own : from;
  const TemplateTree *const tree = definitionOf(t);
  if (!tree)
    return {};
  return {as<FunctionTree>(tree->pattern), bind(t.env, depthOf(t), f.instance->args)};
}

const TemplateParamTree *Templates::defaultOf(const Tmpl &t, size_t param) {
  return findDeclaration(t, [&](TemplateTree &d) -> const TemplateParamTree * {
    return param < d.params.size() && d.params[param]->has_default ? d.params[param] : nullptr;
  });
}

bool Templates::hasDefault(const Tmpl &t, size_t param) {
  return defaultOf(t, param) || (u.readDefinitions(t.tree) && defaultOf(t, param));
}

Tmpl &Templates::templateFor(const Cx &cx, TemplateTree &tree, const Env *env, DeclScope *scope) {
  DeclTree *pattern = tree.pattern;
  Identifier *name = tree.name ? tree.name : pattern ? pattern->name : nullptr;
  Tmpl &t = *u.create<Tmpl>(DeclKind::Template, cx.loc(tree.extent), name, {});
  t.tree = &tree, t.env = env, t.scope = scope;
  t.access = tree.symbol ? tree.symbol->access : tree.access;
  t.order = tree.symbol ? tree.symbol->order : 0;
  t.has_requires_clause = tree.requires_clause;
  if (!pattern) {
    t.template_kind = Template::Concept;
    return t;
  }
  switch (pattern->kind) {
  case DeclTreeKind::Class:
    t.template_kind = Template::Class;
    t.is_union = as<ClassTree>(pattern)->key == Tok::Union;
    break;
  case DeclTreeKind::Function:
    t.template_kind = Template::Function;
    t.is_guide = as<FunctionTree>(pattern)->is_guide;
    break;
  case DeclTreeKind::Typedef:
    t.template_kind = Template::Alias;
    break;
  default:
    t.template_kind = Template::Variable;
  }
  Attributes attrs;
  u.type_trees.tagsOf(cx, pattern->attributes(), attrs);
  t.abi_tags = attrs.abi_tags;
  t.visibility = attrs.visibilitiesIn(classAround(scope) ? Visibilities{} : pattern->visibility);
  return t;
}

const NameTree *Templates::constraintOf(const TemplateParamTree &p) {
  if (p.constraint)
    return p.constraint;
  for (const TypeTree *t = p.type; t; t = t->element)
    if (t->kind == TypeTreeKind::Auto)
      return t->name;
  return nullptr;
}

// Calls `fn` for the types in the pack that its "..." expands, also those of parameters of a template template
// parameter, until it returns false.
template <class F> static bool forTypesWithPack(const TemplateParamTree &pack, F fn) {
  if (pack.type && hasPack(pack.type) && !fn(*pack.type))
    return false;
  return std::ranges::all_of(pack.params,
                             [&](const TemplateParamTree *q) { return q->is_pack || forTypesWithPack(*q, fn); });
}

// Whether the pack goes through a pack of a template around it.
static bool isFixedPack(const Templates::PackShape &s) { return s.has_known && !s.is_open; }

// `first`: the number of the first one among those that stand for themselves.
bool Templates::addParams(const Cx &cx, TemplateParamTrees trees, Env &own, unsigned level, unsigned first,
                          std::vector<TemplateParam> &out) {
  const std::span<TemplateArg> storage = u.arena.array<TemplateArg>(trees.size());
  auto add_one = [&](const TemplateParamTree &tree, const Cx &c, TemplateParam &p) {
    p.kind = tree.param_kind == SymbolKind::TypeParam    ? TemplateParam::Type
             : tree.param_kind == SymbolKind::ValueParam ? TemplateParam::Value
                                                         : TemplateParam::Template;
    p.is_pack = tree.is_pack, p.is_invented = tree.is_invented;
    p.name = tree.name, p.loc = cx.loc(tree.extent);
    if (const NameTree *constraint = constraintOf(tree)) {
      ArgList args;
      // The parameters of the function are not known yet: Encoding::encodeConstraints reads arguments that name them.
      const bool names_params = tree.is_invented && (constraint->mask & UsesFrame);
      // Arguments of a member template are not read before they are checked.
      p.concept_decl =
          names_params ? conceptOf(c, *constraint) : conceptOf(c, *constraint, args, /*allows_invalid=*/c.is_instance);
      if (!p.concept_decl)
        return false;
      p.concept_args = u.arena.copy(std::span<const TemplateArg>(args));
    }
    if (p.kind == TemplateParam::Value) {
      const QualType type = u.type_trees.of(c, *tree.type);
      if (!type)
        return false;
      // The concept of "C auto" is in concept_decl.
      p.type = type->isAuto() ? u.types.get(type->kind) : u.type_trees.adjustParameter(type).unqualified();
      if (!checkValueParam(c, p.type, p.loc))
        return false;
    } else if (p.kind == TemplateParam::Template) {
      Env *inner = const_cast<Env *>(open(&own, own.depth + 1));
      Cx nested = c;
      nested.env = inner;
      std::vector<TemplateParam> params;
      if (!addParams(nested, tree.params, *inner, level + 1, 0, params))
        return false;
      p.params = u.arena.copy(std::span<const TemplateParam>(params));
      p.has_requires_clause = tree.requires_clause;
    }
    return true;
  };
  for (size_t i = 0; i != trees.size(); ++i) {
    const TemplateParamTree &tree = *trees[i];
    TemplateParam p;
    PackShape shape;
    // template <class... T> struct A { template <T... N> struct B; }: B of A<int, char> has two of these types.
    if (tree.is_pack && !forTypesWithPack(tree, [&](TypeTree &type) {
          return shapeOf(cx, {.type = &type}, shape, cx.loc(tree.extent));
        }))
      return false;
    if (isFixedPack(shape)) {
      std::vector<TemplateParam> elements(shape.expansions.size());
      for (size_t k = 0; k != elements.size(); ++k)
        if (!add_one(tree, cx.withPack(k), elements[k]))
          return false;
      p.type = u.types.intType();
      if (!elements.empty())
        p = elements[0];
      p.kind = tree.param_kind == SymbolKind::ValueParam ? TemplateParam::Value : TemplateParam::Template;
      p.name = tree.name, p.loc = cx.loc(tree.extent);
      p.is_pack = p.is_fixed = true;
      p.elements = u.arena.copy(std::span<const TemplateParam>(elements));
    } else if (!add_one(tree, cx, p)) {
      return false;
    }
    storage[i] = dependentArg(p, level, first + i);
    own.args = storage.first(i + 1);
    out.push_back(p);
  }
  return true;
}

// Whether deduction finds out everything that the pattern says: no alias has arguments that only have to exist.
static bool namesAlias(std::span<const ArgTree> args) {
  bool found = false;
  NameWalker walker;
  walker.name = [&](const NameTree &n) {
    if (n.has_args && n.symbol && n.symbol->kind == SymbolKind::Template && n.symbol->tree) {
      const DeclTree *pattern = as<TemplateTree>(n.symbol->tree)->pattern;
      found |= pattern && pattern->kind == DeclTreeKind::Typedef;
    }
  };
  walker.walk(args);
  return found;
}

static bool isPattern(QualType t);
static bool isPattern(const TemplateArg &a) {
  switch (a.kind) {
  case TemplateArg::Type:
    return isPattern(a.type);
  case TemplateArg::Pack:
    return std::all_of(a.pack, a.pack + a.count, [](const TemplateArg &e) { return isPattern(e); });
  case TemplateArg::Tokens:
    return a.param;
  case TemplateArg::Template:
    return !as<Template>(a.decl)->dependent;
  default:
    return true;
  }
}

static bool isPattern(QualType t) {
  if (!t->is_dependent)
    return true;
  if (t->kind == TypeKind::DependentName || t->kind == TypeKind::DependentTokens ||
      (t->kind == TypeKind::TemplateId && as<Template>(t->decl)->template_kind == Template::Alias))
    return false;
  return (!t.element() || isPattern(t.element())) &&
         std::all_of(t->params.begin(), t->params.end(), [](QualType p) { return isPattern(p); }) &&
         std::all_of(t->args.begin(), t->args.end(), [](const TemplateArg &a) { return isPattern(a); });
}

bool Templates::typed(Tmpl &t) {
  if (t.typed != State::Unknown || !t.tree)
    return t.typed != State::Failed;
  t.typed = State::InProgress;
  // What a declaration says about its parameters is no matter of overload resolution.
  Errors quiet(u);
  const Class *const around = classAround(t.scope);
  Cx outer;
  outer.errors = around && around->made_by_guide ? &quiet : &u.loud;
  Cx cx;
  Env *own = const_cast<Env *>(open(t.env, depthOf(t)));
  t.own = own;
  auto fail = [&] {
    t.typed = State::Failed;
    return false;
  };
  if (!enter(outer, t, own, cx))
    return fail();
  std::vector<TemplateParam> params;
  if (!addParams(cx, t.tree->params, *own, levelOf(t.env), 0, params))
    return fail();
  t.params = u.arena.copy(std::span<const TemplateParam>(params));
  t.has_constraint = std::ranges::any_of(params, std::identity(), &TemplateParam::concept_decl);
  t.is_defined = knownDefinition(t) != nullptr;
  if (t.primary) {
    ArgList given, all;
    Tmpl &primary = templateOf(*t.primary);
    // The arguments may name what is private.
    Cx own = cx;
    own.ignores_access = own.ignores_base_access = true;
    if (!u.decls.typed(primary) || !argsOf(own, t.tree->args, given, &primary) ||
        !complete(cx, primary, given, all, t.loc))
      return fail();
    t.pattern = u.arena.copy(std::span<const TemplateArg>(all));
    t.is_simple = !namesAlias(t.tree->args) &&
                  std::all_of(all.begin(), all.end(), [](const TemplateArg &a) { return isPattern(a); });
  }
  // Substitution stops at the first error, and default arguments are in front of the parameters of the function.
  if (t.template_kind == Template::Function && around && around->made_by_guide)
    for (size_t i = 0; i != params.size(); ++i)
      if (const TemplateParamTree *const p = defaultOf(t, i)) {
        Cx at = cx;
        at.base = &u.tokens[p->base];
        if (TemplateArg a; !argOf(at, p->default_arg, &params[i], a))
          return fail();
      }
  if (t.template_kind == Template::Function) {
    auto *f = as<Fn>(u.decls.create(cx, *t.tree->pattern, own, t.scope));
    if (!f)
      return fail();
    f->tmpl = &t;
    if (!u.decls.typed(*f))
      return fail();
    t.function = f;
  } else if (t.template_kind == Template::Variable) {
    Scratch scratch;
    Cx type_cx = cx;
    type_cx.state = &scratch.state;
    if (!u.type_trees.of(type_cx, *as<VariableTree>(t.tree->pattern)->type))
      return fail();
  }
  t.typed = State::Known;
  return true;
}

ArgList Templates::ownArgs(const Tmpl &t) {
  ArgList args(t.own->args.begin(), t.own->args.end());
  // While the parameters are read there are fewer of them.
  for (size_t i = 0; i != std::min(args.size(), t.params.size()); ++i)
    if (TemplateArg &a = args[i]; t.params[i].is_pack) {
      a.is_expansion = true;
      if (a.kind == TemplateArg::Type)
        a.type = u.types.packExpansion(a.type);
      a = packOf({&a, 1});
    }
  return args;
}

Fn *Templates::flatFunction(const Cx &outer, Tmpl &t, std::vector<TemplateParam> &params,
                            std::span<const TemplateArg> known) {
  Env own{Env::Args};
  own.depth = depthOf(t), own.outer = t.env;
  own.open = (t.env ? t.env->open : 0) | listAt(own.depth);
  Env &env = u.envs.emplace_back(own);
  Cx cx;
  if (!enter(outer, t, &env, cx) || !addParams(cx, t.tree->params, env, 0, params.size(), params))
    return nullptr;
  if (!known.empty()) {
    ArgList args(env.args.begin(), env.args.end());
    for (size_t i = 0; i != args.size(); ++i)
      if (known[i].kind != TemplateArg::None)
        args[i] = known[i];
    env.args = u.arena.copy(std::span<const TemplateArg>(args));
  }
  auto *f = as<Fn>(u.decls.create(cx, *t.tree->pattern, &env, t.scope));
  if (!f)
    return nullptr;
  f->is_typed_quietly = true;
  return u.decls.typed(*f) ? f : nullptr;
}

// The arguments of a partial specialization, for a message. The names of parameters are not part of types.
static ArgList withNames(const Tmpl &partial) {
  ArgList args(partial.pattern.begin(), partial.pattern.end());
  for (TemplateArg &a : args)
    for (size_t i = 0; i != partial.params.size(); ++i)
      if (const TemplateArg &own = partial.own->args[i]; partial.params[i].name && a == own && !a.is_expansion)
        a.kind = TemplateArg::Tokens, a.text = partial.params[i].name;
  return args;
}

// A class template of an instance: arguments have made two different partial specializations of it the same.
static bool isMadeByArguments(const Tmpl &t) {
  const Class *const around = Templates::classAround(t.scope);
  return around && !around->is_open && Classes::isInTemplate(*around) && t.template_kind == Template::Class;
}

void Templates::addPartials(Tmpl &t) {
  // The arguments of one can name instances, which find the others.
  while (t.tree && t.num_partials < t.tree->partials.size())
    addPartial(t, *t.tree->partials[t.num_partials++]);
}

void Templates::addPartial(Tmpl &t, TemplateTree &tree) {
  Cx cx;
  cx.errors = &u.loud, cx.base = &u.tokens[tree.base];
  Tmpl &p = templateFor(cx, tree, t.env, t.scope);
  p.primary = &t, p.name = t.name, p.access = t.access;
  t.partials.push_back(&p, u.arena);
  if (const bool had_failed = u.loud.has_failed; !u.decls.typed(p) || p.typed != State::Known) {
    // The next one is no worse for that.
    if (!had_failed && u.loud.has_failed)
      u.loud.goOn();
    return;
  }
  if (!u.deduction.checkPartial(t, p)) {
    p.typed = State::Failed;
    return;
  }
  for (size_t k = 0; t.partials[k] != &p; ++k) {
    Tmpl &q = *t.partials[k];
    if (q.typed != State::Known || !std::ranges::equal(q.pattern, p.pattern) || !isSameParams(q, p))
      continue;
    // One for an instance replaces that of all instances.
    if (tree.is_member_specialization && !q.tree->is_member_specialization) {
      q.typed = State::Failed;
      continue;
    }
    // Another declaration of an earlier one.
    if (hasBody(tree)) {
      // Another instance may have seen it already.
      const TemplateTree *const old = hasBody(*q.tree) ? q.tree : q.tree->definition;
      if (old && old != &tree &&
          (tree.pattern->kind == DeclTreeKind::Class || (as<VariableTree>(tree.pattern)->style != InitStyle::None &&
                                                         as<VariableTree>(old->pattern)->style != InitStyle::None))) {
        const std::string name = "'" + std::string(t.name->name) + print(withNames(p)) + "'";
        u.loud.note(p.loc, isMadeByArguments(t)
                               ? "class template partial specialization " + name + " cannot be redeclared"
                               : "redefinition of " + name);
        p.typed = State::Failed;
        break;
      }
      q.tree->definition = &tree, q.is_defined = true;
      if (tree.pattern->kind == DeclTreeKind::Class)
        as<ClassTree>(q.tree->pattern)->definition = as<ClassTree>(tree.pattern);
      else if (tree.pattern->kind == DeclTreeKind::Variable && q.tree->pattern->kind == DeclTreeKind::Variable)
        as<VariableTree>(q.tree->pattern)->ownRare(u.arena).next_declaration =
            as<VariableTree>(q.tree->pattern)->definition = as<VariableTree>(tree.pattern);
    }
    p.typed = State::Failed;
    break;
  }
}

void Templates::replaceTree(Tmpl &t, TemplateTree &tree) {
  t.tree = &tree, t.env = nullptr, t.own = nullptr, t.partials = {}, t.num_partials = 0;
  t.params = {}, t.typed = State::Unknown;
}

TemplateTree *Templates::findPartial(Symbol &primary, Class *in, TemplateParamTrees params, ExprTree *requires_clause,
                                     std::span<const ArgTree> args) {
  Cx cx;
  Errors quiet(u);
  cx.errors = &quiet, cx.base = &u.tokens[params[0]->base];
  Decl *d = targetOf(u.lookup.entityOf(cx, primary, in));
  if (!d || d->kind != DeclKind::Template)
    return nullptr;
  auto &t = as<Tmpl>(*d);
  addPartials(t);
  TemplateTree &tree = *u.arena.create<TemplateTree>(*t.tree);
  tree.params = params, tree.args = args, tree.is_specialization = true;
  tree.base = params[0]->base, tree.extent = params[0]->extent, tree.requires_clause = requires_clause;
  Tmpl &own = templateFor(cx, tree, t.env, t.scope);
  own.primary = &t;
  if (!u.decls.typed(own))
    return nullptr;
  for (Tmpl *p : t.partials)
    if (p->typed == State::Known && std::ranges::equal(p->pattern, own.pattern) && isSameParams(*p, own))
      return p->tree->definition ? p->tree->definition : p->tree;
  return nullptr;
}

void Templates::addBuiltinTemplates() {
  auto add_one = [&](std::string_view name, Template::Builtin builtin, std::vector<TemplateParam> params) {
    Tmpl *t = u.create<Tmpl>(DeclKind::Template, 0, u.lookup.special(name), {});
    t->template_kind = Template::Alias;
    t->builtin = builtin;
    t->scope = &u.global_names;
    t->params = u.arena.copy(std::span<const TemplateParam>(params));
    t->typed = State::Known;
    // The parser asks what it is a template of.
    t->tree = u.arena.create<TemplateTree>();
    t->tree->pattern = u.arena.create<TypedefTree>();
    u.builtins.declare(SymbolKind::Template, *t, u.global);
    t->tree->symbol = u.global.find(t->name);
    t->tree->symbol->tree = t->tree;
  };
  TemplateParam type, pack, value, tmpl;
  pack.is_pack = true;
  value.kind = TemplateParam::Value;
  value.type = u.types.sizeType();
  tmpl.kind = TemplateParam::Template;
  TemplateParam auto_value = value;
  auto_value.type = u.types.get(TypeKind::Auto);
  add_one("__make_integer_seq", Template::MakeIntegerSequence, {tmpl, type, auto_value});
  add_one("__type_pack_element", Template::TypePackElement, {value, pack});
  add_one("__builtin_common_type", Template::CommonType, {tmpl, tmpl, type, pack});
}

//===----------------------------------------------------------------------===//
// Packs
//===----------------------------------------------------------------------===//

bool Templates::shapeOf(const Cx &cx, const ArgTree &pattern, PackShape &s, SourceLoc loc) {
  bool is_valid = true;
  auto add = [&](std::vector<bool> expansions) {
    if (!s.has_known) {
      s.has_known = true, s.expansions = std::move(expansions);
    } else if (s.expansions.size() != expansions.size()) {
      is_valid = false;
    } else if (s.expansions != expansions) {
      // An element stands for several in one pack only: nobody knows how many.
      s.is_open = true;
    }
  };
  auto add_args = [&](const Env *env, uint32_t slot) {
    if (slot < env->args.size() && env->args[slot].kind == TemplateArg::Pack) {
      std::vector<bool> expansions;
      for (const TemplateArg &e : env->args[slot].elements())
        expansions.push_back(e.is_expansion ||
                             (e.kind == TemplateArg::Type && e.type->kind == TypeKind::PackExpansion));
      add(std::move(expansions));
    } else {
      s.is_open = true;
    }
  };
  auto add_symbol = [&](const Symbol &symbol) {
    const Env *env = u.lookup.envOf(cx.env, symbol);
    if (!env)
      return;
    if (env->kind == Env::Args)
      return add_args(env, symbol.slot);
    const Decl *d = env->kind == Env::OfFrame && env->frame->has(symbol) ? (*env->frame)[symbol] : nullptr;
    if (!d || d->kind != DeclKind::Pack) {
      s.is_open = true;
      return;
    }
    std::vector<bool> expansions;
    for (const Decl *e : as<PackDecl>(d)->elements)
      expansions.push_back(e->type && e->type->kind == TypeKind::PackExpansion);
    add(std::move(expansions));
  };
  NameWalker walker;
  walker.with_expansions = false;
  walker.name = [&](const NameTree &n) {
    if (!n.isQualified() && n.symbol && n.symbol->is_pack)
      add_symbol(*n.symbol);
  };
  walker.walkPattern(pattern);
  if (!is_valid)
    return cx.failTo(loc, "pack expansion contains parameter packs that have different lengths");
  // In template <class... T> void f(T... a) the only element of `a` stands for as many as T has.
  if (s.is_open && s.expansions.size() == 1 && s.expansions[0])
    s.has_known = false;
  if (!s.is_open && !s.has_known)
    return cx.failTo(loc, "pack expansion does not contain any unexpanded parameter packs");
  return true;
}

//===----------------------------------------------------------------------===//
// Values as arguments
//===----------------------------------------------------------------------===//

// Whether values of the type can be arguments of templates.
bool Templates::isStructural(QualType type) {
  while (type->isArray())
    type = type.element();
  if (!type->isRecord())
    return type->isScalar() || type->isLValueReference() || type->isVector() || type->isComplex();
  if (!u.decls.complete(as<Class>(*type->record)))
    return false;
  const Record &r = *type->record;
  if (r.is_lambda)
    return r.fields.empty();
  return r.is_literal && !r.has_mutable_field && r.virtual_bases.empty() &&
         std::all_of(r.bases.begin(), r.bases.end(),
                     [&](const BaseClass &b) { return b.access == Access::Public && isStructural(b.record->type); }) &&
         std::all_of(r.fields.begin(), r.fields.end(), [&](const Field *f) {
           return Classes::isUnnamedBitField(*f) ||
                  (f->access == Access::Public && !f->is_mutable && isStructural(f->type));
         });
}

// Whether it has a pointer to a member of a union, whose value does not tell which one, or a vector of bits.
static bool isUnsupportedArgument(QualType t) {
  t = elementOf(t);
  if (t->isMemberPointer())
    return !t.element()->isFunction() && t->params[0]->isRecord() && t->params[0]->record->is_union;
  if (t->isVector())
    return t.element()->isBool();
  return t->isRecord() &&
         (std::ranges::any_of(t->record->fields, [](const Field *f) { return isUnsupportedArgument(f->type); }) ||
          std::ranges::any_of(t->record->bases,
                              [](const BaseClass &b) { return isUnsupportedArgument(b.record->type); }));
}

// Finds the member that each union in the part of the type at `at` has. Returns false if one is not known.
static bool collectActive(ConstantObject &o, QualType t, uint64_t at, std::vector<ActiveMember> &out) {
  if (t->isArray()) {
    for (uint64_t i = 0; i != t->count; ++i)
      if (!collectActive(o, t.element(), at + i * sizeOf(t.element()), out))
        return false;
    return true;
  }
  if (!t->isRecord())
    return true;
  const Record &r = *t->record;
  if (!r.is_union)
    return std::ranges::all_of(
               r.bases, [&](const BaseClass &b) { return collectActive(o, b.record->type, at + b.offset, out); }) &&
           std::ranges::all_of(r.fields, [&](const Field *f) {
             return f->is_bit_field || collectActive(o, f->type, at + f->offset, out);
           });
  const Field *f = o.activeMember(at, r);
  // Zero-initialized: the first one.
  if (const auto first = std::ranges::find_if(r.fields, [](const Field *f) { return f->name || f->is_anonymous; });
      !f && first != r.fields.end() && !memchr(o.is_set + at, 0, sizeOf(t))) {
    OwnedVec<uint8_t> zero;
    zero.assign(sizeOf(t), 0);
    forEachMemberPointer(t, 0, [&](uint64_t i) { std::fill_n(zero.begin() + i, 8, 0xff); });
    if (memcmp(o.bytes + at, zero.begin(), zero.size()))
      return false;
    f = *first;
    o.setActive(at, r, *f);
  }
  out.push_back({at, &r, f});
  return !f || f->is_bit_field || collectActive(o, f->type, at, out);
}

// The object with the value `e` of a class: arguments with equal values are the same variable. Returns false if the
// value is no constant.
bool Templates::objectArgument(const Cx &cx, NodeId e, TemplateArg &a) {
  const QualType type = cx.typeOf(e).unqualified();
  const SourceLoc loc = cx.locOf(e);
  if (isUnsupportedArgument(type))
    return cx.unsupported(loc, "template argument with a value of this type"), false;
  const std::unique_ptr<ConstantObject> object = u.constants.interpreter.evaluateObject(cx.body(), e);
  if (!object || !u.constants.interpreter.hasConstantDestruction(*object, type, loc))
    return false;
  // [temp.arg.nontype]/6
  for (const ConstantObject::Relocation &r : object->relocations) {
    const auto *const v = r.base->kind == ConstantObject::Variable ? as<Variable>(r.base->decl) : nullptr;
    const char *const what = r.base->kind == ConstantObject::String     ? "string literal"
                             : r.base->kind == ConstantObject::TypeInfo ? "type_info object"
                             : r.base->kind == ConstantObject::Temporary || (v && (v->is_extended || v->is_temporary))
                                 ? "temporary object"
                                 : nullptr;
    if (what) {
      u.constants.interpreter.reason = std::string("it refers to a ") + what;
      return false;
    }
  }
  std::vector<ActiveMember> active_members;
  if (!collectActive(*object, type, 0, active_members))
    return cx.unsupported(loc, "template argument with this union"), false;
  Body &globals = u.unit.globals;
  BodyState state{globals};
  Cx global = cx;
  global.state = &state;
  auto *v = u.create<Var>(DeclKind::Variable, loc, nullptr, type.with(QualType::Const));
  v->init = u.constants.objectNode(global, *object, type, loc);
  v->body = &globals;
  v->typed = v->initialized = State::Known;
  if (!active_members.empty())
    v->ownRare(u.arena).active_members = u.arena.copy(std::span<const ActiveMember>(active_members));
  if (v->init == NodeId::None || v->init == Bad)
    return false;
  bool is_external = hasExternalName(type);
  const Node init = globals[v->init];
  for (uint32_t i = 0; i != uint32_t(init.c); ++i)
    if (ConstantValue x; u.constants.evaluate(global, globals, globals.inits[uint32_t(init.b) + i].value, x) && x.decl)
      is_external &= hasExternalName(*x.decl);
  const std::string symbol = mangleObject(*v);
  Variable *&known = u.argument_objects[{type.raw()->canonical, &u.identifiers.get(symbol)}];
  if (!known) {
    known = v;
    v->attrs.ownRare(u.arena).asm_name = u.arena.save(std::string_view(symbol));
    v->linkage = is_external ? Linkage::External : Linkage::Internal;
    v->is_constexpr = v->is_defined = v->is_inline = true;
    v->is_linkonce = is_external;
    u.unit.definitions.push_back(v);
  }
  a = {};
  a.kind = TemplateArg::Object, a.type = type, a.decl = known;
  return true;
}

bool Templates::checkValueParam(const Cx &cx, QualType type, SourceLoc loc) {
  if (type->is_dependent || type->isInteger() || type->isPointer() || type->isLValueReference() ||
      type->isMemberPointer() || type->isNullPtr())
    return true;
  const std::string what = "non-type template parameter ", name = "'" + u.print(type) + "'";
  if (u.init.containsAuto(type) || type->kind == TypeKind::TemplateId)
    return u.since(LangOptions::CXX17) || cx.failTo(loc, "'auto' not allowed in template parameter until C++17");
  if (type->kind == TypeKind::RValueReference)
    return cx.failTo(loc, what + "has rvalue reference type " + name);
  if (type->isVoid() || (type->isRecord() && !u.decls.complete(as<Class>(*type->record))))
    return cx.failTo(loc, what + "has incomplete type " + name);
  if (!type->isRecord() && !type->isFloat() && !type->isVector() && !type->isComplex())
    return cx.failTo(loc, "a " + what + "cannot have type " + name);
  if (!u.since(LangOptions::CXX20))
    return cx.failTo(loc, "a " + what + "cannot have type " + name + " before C++20");
  if (type->isRecord() && !type->record->is_literal)
    return cx.failTo(loc, what + "has non-literal type " + name);
  return isStructural(type) || cx.failTo(loc, "type " + name + " of " + what + "is not a structural type");
}

// The types of values that depend on nothing but the lists that `cx` has arguments for: no use of the template is
// needed to find an error.
bool Templates::checkOuterParams(const Cx &cx, TemplateParamTrees params) {
  DepthMask known = 0;
  for (const Env *env = cx.env; env; env = env->outer)
    known |= env->kind == Env::Args && !env->is_open ? listAt(env->depth) : 0;
  for (const TemplateParamTree *p : params) {
    if (!checkOuterParams(cx, p->params))
      return false;
    if (!p->type || p->is_pack || p->type->mask & ~known)
      continue;
    const QualType type = u.type_trees.of(cx, *p->type);
    if (!type || !checkValueParam(cx, u.type_trees.adjustParameter(type).unqualified(), cx.loc(p->extent)))
      return false;
  }
  return true;
}

bool Templates::argumentOf(const Cx &cx, NodeId e, QualType type, TemplateArg &a) {
  a = {};
  if (e == Bad)
    return false;
  a.type = type.unqualified();
  const Body &body = cx.body();
  u.emission.noteConstantExpression(body, e);
  ConstantValue v;
  // Not a temporary; and no cast makes another function of one.
  auto can_be_argument = [&](const Decl &d) {
    if (d.kind == DeclKind::Variable)
      return !as<Variable>(d).is_extended && !as<Variable>(d).is_temporary;
    const QualType own = d.type, wanted = type.element();
    return !(own && own->isFunction()) || !wanted->isFunction() ||
           u.overloading.isSame(u.types.withoutNoexcept(own), u.types.withoutNoexcept(wanted));
  };
  // The instance can read the constant after its function.
  auto keep_function = [&] {
    if (!v.decl || v.decl->kind != DeclKind::Variable || as<Variable>(v.decl)->linkage != Linkage::None)
      return;
    for (const Function *f = cx.state ? cx.function() : nullptr; f; f = f->parent ? f->parent->function : nullptr)
      const_cast<Function *>(f)->keeps_body = true;
  };
  if (type->isReference()) {
    // The value of the reference is the address of the object.
    if (!u.constants.evaluate(cx, body, e, v) || !v.decl || !can_be_argument(*v.decl))
      return false;
    keep_function();
    a.kind = TemplateArg::Address, a.decl = v.decl, a.value = v.bits;
    return true;
  }
  if (type->isInteger()) {
    a.kind = TemplateArg::Integer;
    return u.constants.constantInteger(cx, e, a.value);
  }
  if (type->kind == TypeKind::NullPtr) {
    a.kind = TemplateArg::Integer;
    return true;
  }
  if (type->isFloat()) {
    a.kind = TemplateArg::Integer;
    const bool is_constant = u.constants.evaluate(cx, body, e, v);
    a.value = __int128(v.bits);
    return is_constant;
  }
  if (type->isRecord() || type->isVector() || type->isComplex())
    return isStructural(type) && objectArgument(cx, e, a);
  if (type->isMemberPointer()) {
    const Body *b = &body;
    const Node *n = &cx.node(e);
    while (true) {
      if (n->is(NodeKind::Cast)) {
        n = &(*b)[n->a];
        continue;
      }
      // The value of a constant.
      const Decl *d = n->is(NodeKind::Load) && (*b)[n->a].is(NodeKind::DeclRef) ? (*b)[n->a].decl : nullptr;
      if (!d || d->kind != DeclKind::Variable || !as<Variable>(d)->is_constexpr)
        break;
      auto &constant = const_cast<Variable &>(as<Variable>(*d));
      u.constants.findInitializer(constant);
      if (constant.init == NodeId::None || constant.init == Bad || !constant.body)
        return false;
      b = constant.body, n = &(*b)[constant.init];
    }
    if (n->is(NodeKind::MemberConstant) && n->decl) {
      a.kind = TemplateArg::Address, a.decl = n->decl, a.value = int32_t(n->b);
      return true;
    }
    a.kind = TemplateArg::Integer;
    if (type.element()->isFunction()) {
      a.value = 0;
      if (n->is(NodeKind::MemberConstant))
        return true;
      const std::unique_ptr<ConstantObject> o = u.constants.interpreter.evaluateObject(body, e);
      const NodeId value = o ? u.constants.objectNode(cx, *o, type, cx.locOf(e)) : Bad;
      if (value == Bad)
        return false;
      if (const Node &m = cx.node(value); m.decl)
        a.kind = TemplateArg::Address, a.decl = m.decl, a.value = int32_t(m.b);
      return true;
    }
    a.value = -1;
    if (!u.constants.evaluate(cx, body, e, v))
      return false;
    if (int64_t(v.bits) == -1)
      return true;
    if (type->params[0]->record->is_union) {
      cx.unsupported(cx.locOf(e), "template argument with a union");
      return false;
    }
    const Field *const field = fieldAt(type, int64_t(v.bits));
    if (!field)
      return false;
    const auto [owner, offset] = memberClass(*field);
    // Which of the members of an anonymous union is meant is not in the offset.
    if (field->scope->owner != owner)
      return cx.unsupported(cx.locOf(e), "template argument with a union"), false;
    a.kind = TemplateArg::Address, a.decl = field, a.value = int64_t(v.bits) - int64_t(offset);
    return true;
  }
  if (type->isPointer()) {
    if (!u.constants.evaluate(cx, body, e, v) || v.literal != NodeId::None || v.minus ||
        (v.decl && !can_be_argument(*v.decl)))
      return false;
    keep_function();
    a.kind = v.decl ? TemplateArg::Address : TemplateArg::Integer;
    a.decl = v.decl, a.value = v.bits;
    return true;
  }
  return false;
}

bool Templates::valueArg(const Cx &outer, const ExprTree &tree, const TemplateParam *p, TemplateArg &a) {
  Scratch scratch;
  Cx cx = outer.unevaluated();
  if (!cx.state)
    cx.state = &scratch.state;
  const uint32_t first_node = cx.body().nodes.size();
  const bool is_valid = valueArg(cx, u.exprs.check(cx, tree), p, a, cx.loc(tree.extent));
  // noexcept(A<f()>::x): what the argument calls does not count.
  u.operators.markUnevaluated(cx, first_node);
  return is_valid;
}

bool Templates::valueArg(const Cx &cx, NodeId e, const TemplateParam *p, TemplateArg &a, SourceLoc loc) {
  auto fail_constant = [&] {
    return cx.failed() ? false : u.constants.failTo(cx, loc, "non-type template argument is not a constant expression");
  };
  if (e == Bad)
    return false;
  const bool is_value = p && p->kind == TemplateParam::Value;
  QualType known = is_value ? u.type_trees.adjustParameter(p->type) : QualType();
  // The name of a class template: the value says which class it is.
  if (is_value && Initialization::isDeducedClass(known) &&
      !u.init.deduceInitialized(cx, known, {&e, 1}, cx.node(e).is(NodeKind::BracedList), InitKind::Copy, loc))
    return false;
  // The type of the parameter may be known: then the value gets it at once.
  if (is_value && !known->is_dependent && !u.init.containsAuto(known)) {
    // A value that the type cannot hold is no argument; convertArgument sees that.
    if (known->isInteger() && !cx.node(e).is(NodeKind::BracedList) && cx.typeOf(e)->isInteger() &&
        cx.typeOf(e).unqualified()->canonical != known->canonical) {
      e = u.nodes.rvalue(cx, e);
      if (e == Bad)
        return false;
      if (__int128 value; u.constants.constantInteger(cx, e, value) && __int128(wrap(value, known)) != value)
        return argumentOf(cx, e, cx.typeOf(e), a) || fail_constant();
    }
    // A converted constant takes no conversion to a pointer to a member of another class.
    if (known->isMemberPointer() && cx.typeOf(e)->isMemberPointer() &&
        cx.typeOf(e)->params[0]->canonical != known->params[0]->canonical)
      return fail_constant();
    // Nor one to void * or to a base class.
    if (known->isPointer() || known->isReference()) {
      const QualType from = cx.typeOf(e), to = known.element();
      const QualType object = known->isReference() ? from
                              : from->isPointer() || from->isArray() ? from.element()
                                                                     : QualType();
      if (object && ((to->isVoid() && !object->isVoid()) || u.overloading.isBaseOf(to, object)))
        return cx.failTo(loc, "conversion from '" + u.print(from) + "' to '" + u.print(known) +
                                  "' is not allowed in a converted constant expression");
    }
    // A null pointer constant that is an integer.
    if ((known->isPointer() || known->isMemberPointer() || known->kind == TypeKind::NullPtr) &&
        cx.typeOf(e)->isInteger())
      return cx.failTo(loc, "conversion from '" + u.print(cx.typeOf(e)) + "' to '" + u.print(known) +
                                "' is not allowed in a converted constant expression");
    if (known->isInteger() && cx.typeOf(e)->isRecord())
      if (const Conversion c = u.overloading.userConversion(cx, e, known, /*with_explicit=*/false);
          c.function && !c.is_ambiguous && c.function->function_kind == FunctionKind::Conversion &&
          !c.function->type.element()->isInteger() && !c.function->type.element()->isReference())
        return cx.failTo(loc, "conversion from '" + u.print(cx.typeOf(e)) + "' to '" + u.print(known) +
                                  "' is not allowed in a converted constant expression");
    // Overloaded functions, e.g. &S::f, are no member pointer before the conversion chooses one of them.
    const bool has_class = cx.typeOf(e)->isMemberPointer();
    e = u.init.convertCopy(cx, known, e, "converting a template argument to", loc);
    if (e == Bad)
      return false;
    if (const Node &n = cx.node(e); n.is(NodeKind::MemberConstant) && !has_class && n.decl &&
                                    n.decl->kind == DeclKind::Function &&
                                    as<Function>(n.decl)->parent != known->params[0]->record)
      return fail_constant();
    if (!known->isInteger()) {
      if (known->isRecord() && !isStructural(known))
        return cx.failTo(loc, "a value of type '" + u.print(known) + "' is no template argument");
      return argumentOf(cx, e, known, a) || fail_constant();
    }
    __int128 value;
    return ((u.nodes.isIntConst(cx, e) || u.constants.constantInteger(cx, e, value)) && argumentOf(cx, e, known, a)) ||
           fail_constant();
  }
  e = u.operators.resolveName(cx, e);
  if (e == Bad)
    return false;
  QualType type = cx.typeOf(e);
  bool is_for_reference = is_value && p->type->isReference();
  if (is_value && p->type->kind == TypeKind::DecltypeAuto && cx.node(e).isLValue()) {
    const QualType declared = u.init.decltypeOf(cx, e);
    is_for_reference = declared && declared->isLValueReference();
  }
  // Without a type that is known it stays a reference, which convertArgument makes a pointer.
  if (is_value && u.init.containsAuto(p->type) && !is_for_reference && (type->isFunction() || type->isArray())) {
    e = u.nodes.rvalue(cx, e);
    if (e == Bad)
      return false;
    type = cx.typeOf(e);
  } else {
    is_for_reference |= type->isFunction() || type->isArray();
  }
  if (type->isRecord() && !is_for_reference && isStructural(type)) {
    Attempt attempt(cx);
    const NodeId copy = u.init.convertCopy(attempt.cx, type.unqualified(), e, "copying", loc);
    if (argumentOf(attempt.cx, copy, type, a) && attempt.keep())
      return true;
    a = {};
  }
  // f<x>(), where only the overloads know the type: x can be of a class that converts to a number.
  if (type->isRecord() && !is_value) {
    Attempt attempt(cx);
    const NodeId number = u.operators.contextualInteger(attempt.cx, e);
    if (number != Bad && cx.typeOf(number)->isInteger() && argumentOf(attempt.cx, number, cx.typeOf(number), a) &&
        attempt.keep())
      return true;
    a = {};
  }
  auto is_constant = [&] {
    const NodeId value = u.nodes.rvalue(cx, e);
    return value != Bad && argumentOf(cx, value, type, a);
  };
  if (!type->isRecord() && !(cx.node(e).isLValue() && is_for_reference) && is_constant()) {
    // f<x>(): the parameter can be a reference to x.
    if (const Node &n = cx.node(e); !is_value && a.kind == TemplateArg::Integer && n.is(NodeKind::DeclRef) &&
                                    n.decl->kind == DeclKind::Variable && !as<Variable>(n.decl)->is_local) {
      TemplateArg object;
      const QualType reference = u.types.referenceTo(type, false);
      if (argumentOf(cx, u.init.bindReference(cx, reference, e, loc), reference, object))
        a.decl = object.decl;
    }
    return true;
  }
  if (cx.failed())
    return false;
  // Only a reference can mean an object that is no constant.
  const bool is_for_value =
      is_value && !is_for_reference && u.init.containsAuto(p->type) && u.init.typeOfParameter(p->type, type);
  if ((is_for_value || !cx.node(e).isLValue()) && isStructural(type) && isUnsupportedArgument(type))
    return cx.unsupported(loc, "template argument with a value of this type"), false;
  if (is_for_value || !cx.node(e).isLValue())
    return type->isRecord() ? cx.failTo(loc, "a value of type '" + u.print(type) + "' is no template argument" +
                                                 u.constants.evaluationNote())
                            : fail_constant();
  type = u.types.referenceTo(type, false);
  e = u.init.bindReference(cx, type, e, loc);
  return (e != Bad && argumentOf(cx, e, type, a)) || fail_constant();
}

//===----------------------------------------------------------------------===//
// Arguments
//===----------------------------------------------------------------------===//

static SourceLoc locOf(const Cx &cx, const ArgTree &a) {
  return cx.loc(a.type ? a.type->extent : a.value ? a.value->extent : a.tmpl->extent);
}

bool Templates::argOf(const Cx &cx, const ArgTree &tree, const TemplateParam *p, TemplateArg &a) {
  a = {};
  auto of_template = [&](const Template &t) {
    a = TemplateArg::ofTemplate(&t);
    a.value = t.template_kind == Template::Param;
    return true;
  };
  // Inside of a class template its name is that of the template, too.
  const NameTree *const own = tree.tmpl                                            ? tree.tmpl
                              : tree.type && tree.type->kind == TypeTreeKind::Name ? tree.type->name
                                                                                   : nullptr;
  if (p && p->kind == TemplateParam::Template && own && !own->has_args && own->symbol && own->symbol->is_injected)
    if (Decl *d = targetOf(u.lookup.entityOf(cx, *own->symbol, own->in())); d && d->kind == DeclKind::Record)
      if (const Tmpl *t = as<Class>(d)->tmpl)
        return of_template(t->primary ? *t->primary : as<Template>(*t));
  const NameTree *tmpl = tree.tmpl;
  // "decltype(x)::template A" is parsed as an expression: the parser does not know the types of local variables.
  if ((!p || p->kind == TemplateParam::Template) && tree.value && tree.value->kind == ExprKind::Name &&
      tree.value->name->has_template_keyword && !tree.value->name->has_args)
    tmpl = tree.value->name;
  if (tmpl) {
    const NameTree &n = *tmpl;
    if (!n.isQualified() && n.symbol && n.symbol->kind != SymbolKind::Template && argOfParam(cx, *n.symbol, a))
      return true;
    const NameTree *const scope = n.scope();
    const bool is_dependent = (scope && Expressions::isDependent(cx, scope->mask)) ||
                              (n.scope_type() && Expressions::isDependent(cx, n.scope_type()->mask));
    // The parser can know the symbol, but not the instance that it is a member of:
    //   template <class T> struct S { struct Inner { template <class U> using A = U; }; using B = X<Inner::template A>;
    //   };
    if (is_dependent && !u.lookup.isBound(cx, n)) {
      const QualType type = scope ? u.type_trees.ofName(cx, *scope) : u.type_trees.of(cx, *n.scope_type());
      if (!type)
        return false;
      if (type->is_dependent) {
        const QualType name = u.types.dependentName(type.unqualified(), n.id, {});
        // X<T>::template type, or X<T>::type for such a parameter.
        if (n.has_template_keyword || (p && p->kind == TemplateParam::Template)) {
          a = TemplateArg::ofTemplate(&dependentTemplate(name));
          a.value = 1;
        } else {
          a = TemplateArg::ofType(name);
        }
        return true;
      }
    }
    Lookup::Found found;
    Class *naming = nullptr;
    if (!u.lookup.find(cx, n, found, /*may_be_missing=*/false, &naming) || found.empty() ||
        (found[0]->access != Access::Public && !u.operators.checkNamedType(cx, *found[0], locOf(cx, tree), naming)))
      return false;
    Decl *d = targetOf(found[0]);
    if (d->kind == DeclKind::Template)
      return of_template(as<Template>(*d));
    const QualType type = u.type_trees.ofDecl(cx, d);
    if (!type)
      return cx.failTo(locOf(cx, tree), "expected the name of a template");
    a = TemplateArg::ofType(type);
    a.is_injected_name = d->kind == DeclKind::Record;
    return true;
  }
  if (tree.type) {
    const QualType type = u.type_trees.of(cx, *tree.type);
    if (!type)
      return false;
    // Not "Name<>".
    if (type->kind == TypeKind::TemplateId && type->args.empty() &&
        (tree.type->kind == TypeTreeKind::Name || tree.type->kind == TypeTreeKind::Deduced) &&
        !tree.type->name->has_args)
      return of_template(as<Template>(*type->decl));
    a = TemplateArg::ofType(type);
    a.is_injected_name = own && !own->has_args && own->symbol && own->symbol->is_injected;
    return true;
  }
  if (Expressions::isDependent(cx, tree.value->mask)) {
    a = u.encoding.of(cx, *tree.value);
    return a.kind != TemplateArg::None;
  }
  // decltype(x)::A: the parser does not know the types of local variables. A name that depends on parameters is a value
  // without "typename"; looking it up twice would take exponential time for V<V<N>::v>::v.
  const NameTree *const n = tree.value->kind == ExprKind::Name ? tree.value->name : nullptr;
  if (n && !n->symbol && !(n->mask & ~UsesFrame) && (n->scope_type() || (n->isQualified() && n->mask)) &&
      u.lookup.isType(cx, *n)) {
    const QualType type = u.type_trees.ofName(cx, *n);
    a = type ? TemplateArg::ofType(type) : a;
    return bool(type);
  }
  // template <class T, int (*)(T, T)>: with an open T the function cannot be selected yet.
  const ExprTree &value = *tree.value;
  const bool is_address = value.kind == ExprKind::Unary && value.op == Tok::Amp && value.a()->kind == ExprKind::Name;
  const Symbol *named = is_address ? value.a()->name->symbol : n ? n->symbol : nullptr;
  while (named && named->kind == SymbolKind::Using && named->target())
    named = named->target();
  if (p && p->kind == TemplateParam::Value && p->type->is_dependent && !u.init.containsAuto(p->type) &&
      !Initialization::isDeducedClass(p->type) && named &&
      (named->kind == SymbolKind::Function ||
       (named->kind == SymbolKind::Template && as<TemplateTree>(named->tree)->pattern &&
        as<TemplateTree>(named->tree)->pattern->kind == DeclTreeKind::Function))) {
    a = u.encoding.of(cx, *tree.value);
    return a.kind != TemplateArg::None;
  }
  return valueArg(cx, *tree.value, p, a);
}

static bool namesPack(QualType type) {
  while (type.element() && type->kind != TypeKind::PackExpansion)
    type = type.element();
  return type->kind == TypeKind::TemplateParam && type->is_variadic;
}

bool Templates::argsOf(const Cx &cx, std::span<const ArgTree> args, ArgList &out, Tmpl *t) {
  if (t && !u.decls.typed(*t))
    return false;
  TemplateParam known;
  // What the next argument is for, or null.
  auto param = [&]() -> const TemplateParam * {
    if (!t || t->params.empty())
      return nullptr;
    size_t index = out.size(), i = 0;
    for (; i != t->params.size() && index; ++i) {
      const TemplateParam &p = t->params[i];
      if (p.is_fixed && index < p.elements.size())
        return &p.elements[index];
      // f<a, b> for template <E... C, int... I>: C takes all of them.
      if (p.is_pack && !p.is_fixed)
        break;
      index -= p.is_fixed ? p.elements.size() : 1;
    }
    while (i != t->params.size() && t->params[i].is_fixed && t->params[i].elements.empty())
      ++i;
    if (i == t->params.size())
      return t->params.back().is_pack ? &t->params.back() : nullptr;
    const TemplateParam &p = t->params[i].is_fixed ? t->params[i].elements[0] : t->params[i];
    // template <class T, T V>: the first argument is the type of the second.
    if (p.kind != TemplateParam::Value || !p.type->is_dependent || p.is_pack || isAnyDependent(out) ||
        Initialization::isDeducedClass(p.type))
      return &p;
    known = p;
    known.type = typeOfValueParam(cx, *t, i, out);
    return known.type ? &known : nullptr;
  };
  out.reserve(out.size() + args.size());
  for (const ArgTree &tree : args) {
    if ((tree.type ? tree.type->mask : tree.value ? tree.value->mask : tree.tmpl->mask) & HasError)
      return cx.errors->silence(), false;
    TemplateArg a;
    if (!tree.is_expansion) {
      const TemplateParam *p = param();
      if (cx.failed() || !argOf(cx, tree, p, a))
        return false;
      // The type of a later parameter can name it. complete() reports what does not fit.
      if (TemplateArg own = a; p && p->kind == TemplateParam::Value && !p->type->is_dependent && !p->is_pack &&
                               convertArgument(cx, *p, p->type, own))
        a = own;
      out.push_back(a);
      continue;
    }
    PackShape shape;
    if (!shapeOf(cx, tree, shape, locOf(cx, tree)))
      return false;
    auto expansion_of = [&](const Cx &c) {
      if (!argOf(c, tree, nullptr, a))
        return false;
      a.is_expansion = true;
      if (a.kind == TemplateArg::Type && a.type->kind != TypeKind::PackExpansion)
        a.type = u.types.packExpansion(a.type);
      return true;
    };
    if (shape.is_open && shape.has_known) {
      // Some of the packs have elements already: they are read with the others, when all have them.
      const DepthMask mask = tree.type ? tree.type->mask : tree.value ? tree.value->mask : tree.tmpl->mask;
      const Extent &extent = tree.type ? tree.type->extent : tree.value ? tree.value->extent : tree.tmpl->extent;
      a = u.encoding.unknown(cx, extent, mask);
      a.is_expansion = true;
      out.push_back(a);
    } else if (shape.is_open) {
      if (!expansion_of(cx.withPack(-1)))
        return false;
      out.push_back(a);
    } else {
      for (size_t i = 0; i != shape.expansions.size(); ++i) {
        const Cx element = cx.withPack(i);
        const TemplateParam *p = shape.expansions[i] ? nullptr : param();
        if (cx.failed() || !(shape.expansions[i] ? expansion_of(element) : argOf(element, tree, p, a)))
          return false;
        out.push_back(a);
      }
    }
  }
  return true;
}

// The explicit arguments for one of `found`. Only the types of parameters say what an overloaded function or {} is, or
// that a value makes an object: then each of several templates takes the arguments from the trees, see expandArgs.
bool Templates::explicitArgs(const Cx &cx, std::span<Decl *const> found, std::span<const ArgTree> trees,
                             ArgList &out) {
  if (found.size() > 1 && std::ranges::none_of(trees, [](const ArgTree &a) { return a.value; }))
    return argsOf(cx, trees, out);
  Tmpl *only = nullptr;
  bool needs_type = false;
  for (Decl *d : found) {
    d = targetOf(d);
    if (d->kind != DeclKind::Template || !u.decls.typed(as<Tmpl>(*d)))
      continue;
    for (const TemplateParam &p : as<Tmpl>(*d).params)
      if (p.kind == TemplateParam::Value) {
        only = as<Tmpl>(d);
        // A reference parameter binds the variable that is named, not its value.
        needs_type |= p.type->is_dependent || p.type->isRecord() || p.type->isReference() ||
                      Initialization::isDeducedClass(p.type);
      }
  }
  if (found.size() < 2 || !only)
    return argsOf(cx, trees, out, found.size() < 2 ? only : nullptr);
  if (!needs_type) {
    Attempt attempt(cx);
    if (argsOf(attempt.cx, trees, out) && attempt.keep())
      return true;
    out.clear();
  }
  TemplateArg &a = out.emplace_back();
  a.kind = TemplateArg::Trees, a.trees = trees.data(), a.count = trees.size();
  return true;
}

// `args` of explicitArgs() as those for `t`. False if they do not fit.
bool Templates::expandArgs(const Cx &cx, Tmpl &t, std::span<const TemplateArg> &args, ArgList &own) {
  if (args.empty() || args[0].kind != TemplateArg::Trees)
    return true;
  Attempt attempt(cx);
  if (!argsOf(attempt.cx, {static_cast<const ArgTree *>(args[0].trees), args[0].count}, own, &t) || attempt.failed())
    return false;
  args = own;
  return true;
}

// `element`: the index if its type names a pack, or -1. `is_empty`: the parameter is a pack without elements, whose type
// can be void.
QualType Templates::typeOfValueParam(const Cx &outer, const Tmpl &t, size_t param, std::span<const TemplateArg> args,
                                     int32_t element, bool is_empty) {
  const QualType type = t.params[param].type;
  if (!t.tree)
    return type;
  Cx cx;
  if (!enter(outer, t, bind(t.env, depthOf(t), args), cx))
    return {};
  cx.pack_index = element;
  const QualType known = u.type_trees.of(cx, *t.tree->params[param]->type);
  if (!known)
    return {};
  const QualType own = u.type_trees.adjustParameter(known).unqualified();
  return is_empty || checkValueParam(cx, own, t.params[param].loc) ? own : QualType();
}

// Makes `a` an argument for the parameter, whose type is `type` if it is a value. Returns false if it cannot be one.
bool Templates::convertArgument(const Cx &outer, const TemplateParam &p, QualType type, TemplateArg &a) {
  if ((a.kind == TemplateArg::Tokens && a.is_expansion) || a.kind == TemplateArg::Invalid)
    return true;
  const bool is_injected_name = std::exchange(a.is_injected_name, false);
  if (p.kind == TemplateParam::Type)
    return a.kind == TemplateArg::Type && canBeTypeArgument(a.type);
  if (p.kind == TemplateParam::Template) {
    if (is_injected_name && a.type->isRecord() && a.type->record->instance && a.type->record->instance->from)
      a = TemplateArg::ofTemplate(a.type->record->instance->from);
    else if (a.kind == TemplateArg::Type && a.type->kind == TypeKind::DependentName && a.type->args.empty())
      a = TemplateArg::ofTemplate(&dependentTemplate(a.type)), a.value = 1;
    return a.kind == TemplateArg::Template;
  }
  if (a.kind == TemplateArg::Tokens) {
    if (!a.type)
      a.type = type;
    return true;
  }
  const bool is_value =
      a.kind == TemplateArg::Integer || a.kind == TemplateArg::Address || a.kind == TemplateArg::Object;
  // An integer that has no expression, as that of a structured binding, deduces the class as one does. No class for
  // "0" removes get<fixed_string S>() from the candidates.
  if (a.kind == TemplateArg::Integer && Initialization::isDeducedClass(type)) {
    Scratch scratch;
    Cx cx = outer.unevaluated();
    cx.state = &scratch.state;
    Attempt attempt(cx);
    TemplateArg converted;
    if (!valueArg(attempt.cx, valueOf(attempt.cx, a, 0), &p, converted, 0) || attempt.failed())
      return false;
    a = converted;
    return true;
  }
  if (!is_value || type->is_dependent)
    return is_value;
  if (const Decl *object = a.kind == TemplateArg::Integer ? std::exchange(a.decl, nullptr) : nullptr;
      object && type->isReference())
    a.kind = TemplateArg::Address, a.decl = object, a.value = 0, a.type = u.types.referenceTo(object->type, false);
  if (const QualType object = a.type->isReference() ? a.type.element() : QualType();
      a.kind == TemplateArg::Address && object && !type->isReference() && type->kind != TypeKind::DecltypeAuto) {
    if (object->isFunction())
      a.type = u.types.pointerTo(object);
    else if (object->isArray())
      a.type = u.types.pointerTo(object.element());
    else if (u.init.containsAuto(type))
      // An object that is no constant.
      return false;
  }
  if (u.init.containsAuto(type)) {
    const QualType own = type->isAuto() ? a.type : u.init.typeOfParameter(type, a.type);
    a.type = own ? own : a.type;
    return own && (u.since(LangOptions::CXX20) || !(own->isRecord() || own->isFloat()));
  }
  if (a.kind == TemplateArg::Object && a.type->isRecord() && !type->isRecord() && type->kind != TypeKind::TemplateId) {
    // A constant of a class whose conversion function gives the value.
    Scratch scratch;
    Cx cx = outer.unevaluated();
    cx.state = &scratch.state;
    Attempt attempt(cx);
    const NodeId object = u.nodes.reference(attempt.cx, a.decl, 0);
    // The operand need not have been const.
    attempt.cx.node(object).type = attempt.cx.typeOf(object).unqualified();
    TemplateArg converted;
    const NodeId value = u.init.convertCopy(attempt.cx, type, object, "converting a template argument to", 0);
    if (!argumentOf(attempt.cx, value, type, converted) || attempt.failed())
      return false;
    a = converted;
    return true;
  }
  if (a.kind == TemplateArg::Object)
    return a.type->canonical == type->canonical ||
           (Initialization::isDeducedClass(type) &&
            (as<Template>(type->decl)->template_kind == Template::Alias ||
             (a.type->record->instance && a.type->record->instance->from == type->decl)));
  if (a.kind == TemplateArg::Address) {
    if (type->isReference()
            ? !a.type->isReference() || !u.overloading.isReferenceCompatible(type.element(), a.type.element())
            : !u.overloading.isSimilar(type, a.type) ||
                  !u.overloading.addsQualifiers(a.type.unqualified(), type.with(QualType::Const)))
      return false;
    a.type = type;
    return true;
  }
  if (a.type->canonical == type->canonical)
    return true;
  if (type->isPointer() || type->isMemberPointer() || type->kind == TypeKind::NullPtr) {
    if (a.type->kind != TypeKind::NullPtr)
      return false;
    a.value = type->isMemberPointer() && !type.element()->isFunction() ? -1 : 0;
    a.type = type;
    return true;
  }
  if (!type->isInteger() || !a.type->isInteger() || type->isEnum() ||
      (a.type->isEnum() && a.type->enumeration->is_scoped))
    return false;
  const __int128 value = type->isBool() ? a.value != 0 : __int128(wrap(a.value, type));
  if (value != a.value)
    return false;
  a.value = value, a.type = type.unqualified();
  return true;
}

// `before`: the arguments of the parameters in front of it.
bool Templates::defaultArg(const Cx &outer, const Tmpl &t, size_t param, QualType type,
                           std::span<const TemplateArg> before, TemplateArg &a) {
  const TemplateParamTree &tree = *defaultOf(t, param);
  Cx cx;
  if (!enter(outer, t, bind(t.env, depthOf(t), before), cx))
    return false;
  cx.base = &u.tokens[tree.base];
  TemplateParam known = t.params[param];
  known.type = type;
  return argOf(cx, tree.default_arg, &known, a);
}

// template <template <class T, class = T *> class A> ... A<int> has the default arguments of A, not of what it stands
// for. If that is not known, the arguments for the pack of A become one, as those of a class template.
bool Templates::completeForParam(const Cx &outer, const Symbol &param, const Tmpl &t, ArgList &args) {
  const TemplateParamTrees params = as<TemplateParamTree>(param.tree)->params;
  const bool has_pack = !params.empty() && params.back()->is_pack;
  const size_t num_single = params.size() - has_pack;
  const Env *const env = u.lookup.envOf(outer.env, param);
  if (!env || std::ranges::any_of(args | std::views::take(num_single), &TemplateArg::is_expansion))
    return true;
  Cx cx = outer;
  TemplateParam p;
  // Sets `p` to a parameter of A that has the arguments `known` before it. Returns false if its type is invalid.
  auto set_param = [&](const TemplateParamTree &tree, std::span<const TemplateArg> known) {
    cx.env = bind(env, env->depth + 1, known), cx.base = &u.tokens[tree.base];
    p = {};
    p.kind = tree.param_kind == SymbolKind::TypeParam    ? TemplateParam::Type
             : tree.param_kind == SymbolKind::ValueParam ? TemplateParam::Value
                                                         : TemplateParam::Template;
    if (p.kind == TemplateParam::Value) {
      const QualType type = u.type_trees.of(cx, *tree.type);
      if (!type)
        return false;
      p.type = u.type_trees.adjustParameter(type).unqualified();
    }
    return true;
  };
  // template <template <class, unsigned long> class A> void f(A<int, 3>): 3 has the type unsigned long.
  // The type is unknown if it names a pack: template <T> class... A.
  for (size_t i = 0; t.template_kind == Template::Param && i != args.size() && !params.empty(); ++i) {
    const TemplateParamTree &tree = *params[std::min(i, params.size() - 1)];
    if ((args[i].kind != TemplateArg::Integer && args[i].kind != TemplateArg::Address) ||
        tree.param_kind != SymbolKind::ValueParam)
      continue;
    Errors quiet(u);
    const Restore<Errors *> errors(cx.errors, &quiet);
    TemplateArg a = args[i];
    if (!set_param(tree, std::span(args).first(std::min(i, num_single))))
      continue;
    if (p.type->kind == TypeKind::PackExpansion)
      p.type = p.type.element();
    if (convertArgument(cx, p, p.type, a))
      args[i] = a;
  }
  for (size_t i = args.size(); i < params.size() && params[i]->has_default; ++i) {
    const TemplateParamTree &tree = *params[i];
    if (!set_param(tree, args))
      return false;
    TemplateArg a;
    if (!argOf(cx, tree.default_arg, &p, a))
      return false;
    if (!convertArgument(cx, p, p.type, a))
      return cx.failed() ? false : cx.failTo(cx.loc(tree.extent), "the default argument does not fit the parameter");
    args.push_back(a);
  }
  if (has_pack && t.template_kind == Template::Param && args.size() >= num_single) {
    const TemplateArg pack = packOf(std::span(args).subspan(num_single));
    args.resize(num_single);
    args.push_back(pack);
  }
  return true;
}

static std::string kindOf(const Template &t) {
  static constexpr const char *names[] = {"class template",    "function template", "alias template",
                                          "variable template", "concept",           "template template parameter"};
  return names[t.template_kind];
}

// Those with errors are missing in the parameters.
static bool failNumber(const Cx &cx, const Tmpl &t, bool is_few, SourceLoc loc) {
  std::string message = std::string(is_few ? "too few" : "too many") + " template arguments for " + kindOf(t) + " '" +
                        std::string(t.name->name) + "'";
  return is_few ? cx.followTo(loc, std::move(message), {t.name}) : cx.failTo(loc, std::move(message));
}

bool Templates::usesPackForOne(std::span<const TemplateParam> params, std::span<const TemplateArg> args) {
  for (size_t i = 0; i != std::min(params.size(), args.size()); ++i) {
    if (params[i].kind != TemplateParam::Template || args[i].kind != TemplateArg::Template)
      continue;
    const std::span<const TemplateParam> given = as<Template>(args[i].decl)->params;
    size_t next = 0;
    for (const TemplateParam &p : params[i].params) {
      if (p.is_pack || next == given.size())
        break;
      if (given[next++].is_pack)
        return true;
    }
  }
  return false;
}

Tmpl &Templates::templateLike(const TemplateParam &p, const Tmpl &t) {
  Tmpl &r = *u.create<Tmpl>(DeclKind::Template, p.loc, p.name, {});
  r.template_kind = Template::Class;
  r.params = p.params, r.scope = t.scope, r.typed = State::Known;
  return r;
}

bool Templates::checkTemplateArgument(const Cx &cx, const Tmpl &t, const TemplateParam &p, Tmpl &a, SourceLoc loc) {
  if (a.template_kind == Template::Param || !u.decls.typed(a) || a.params.empty() || p.params.empty())
    return true;
  auto check_value = [&](const TemplateParam &given, const TemplateParam &target) {
    const QualType from = given.type, to = target.type;
    // template <class T, T V> does not fit template <class, int>, as T is not known. The same for T * and int *.
    QualType own = to, other = from;
    while (own.element() && other.element() && own->kind == other->kind)
      own = own.element(), other = other.element();
    // In template <class B, template <template <B> class> class C>, B is a parameter of another template: the argument
    // made for template <B> class has no tree.
    if (a.tree && !from->is_dependent && own->kind == TypeKind::TemplateParam && own->count >> 32 == levelOf(a.env))
      return cx.failTo(target.loc, "conflicting deduction of a type against '" + u.print(other) + "' for parameter");
    if (from->is_dependent || to->is_dependent || u.init.containsAuto(from) || u.init.containsAuto(to) ||
        u.overloading.isSame(from, to) || from->isRecord() || to->isRecord())
      return true;
    const bool to_bool = to->isBool(), from_scoped = from->isEnum() && from->enumeration->is_scoped;
    const bool fits =
        to->isInteger() && from->isInteger() &&
        (isSigned(from) == isSigned(to) ? widthOf(from) <= widthOf(to) : isSigned(to) && widthOf(from) < widthOf(to));
    const std::string types_text = "'" + u.print(from) + "' to '" + u.print(to) + "'";
    if (to->isInteger() && !to->isEnum() && from->isInteger() && !from_scoped) {
      if (!from->isBool() && !from->isEnum() && (to_bool || !fits))
        return cx.failTo(given.loc, "non-type parameter of template template parameter cannot be narrowed from type " +
                                        types_text);
      return true;
    }
    if ((to->isPointer() && from->isInteger() && !from->isEnum()) || (to_bool && from->isPointer()))
      return cx.failTo(given.loc,
                       "conversion from " + types_text + " is not allowed in a converted constant expression");
    const QualType object = from->isReference() ? from.element() : from;
    if (to->isReference() ? from->isReference() && u.overloading.isSimilar(to.element(), object) &&
                                u.overloading.addsQualifiers(object, to.element())
                          : u.overloading.isSimilar(to, object) &&
                                u.overloading.addsQualifiers(object.unqualified(), to.with(QualType::Const)))
      return true;
    // A pointer to a noexcept function.
    if (from->kind == to->kind && from.element() && from.element()->isFunction() &&
        u.overloading.isSame(to.element(), u.types.withoutNoexcept(from.element())))
      return true;
    return cx.failTo(given.loc,
                     "value of type '" + u.print(from) + "' is not implicitly convertible to '" + u.print(to) + "'");
  };
  auto check_one = [&](const TemplateParam &given, const TemplateParam &to) {
    if (given.kind == TemplateParam::Template && to.kind == TemplateParam::Template) {
      return checkTemplateArgument(cx, a, to, templateLike(given, t), given.loc);
    }
    if (given.kind == to.kind)
      return to.kind == TemplateParam::Type || check_value(given, to);
    if (to.kind == TemplateParam::Type && given.kind == TemplateParam::Template)
      return cx.failTo(given.loc, "use of template template parameter '" +
                                      std::string(given.name ? given.name->name : "template-parameter-0-0") +
                                      "' requires template arguments");
    return cx.failTo(given.loc,
                     to.kind == TemplateParam::Type ? "template argument for template type parameter must be a type"
                     : to.kind == TemplateParam::Value
                         ? "template argument for non-type template parameter must be an expression"
                         : "template argument for template template parameter must be a class template or type alias "
                           "template");
  };
  size_t next = 0;
  for (const TemplateParam &given : p.params) {
    if (next == a.params.size() && !given.is_pack)
      return failNumber(cx, a, /*is_few=*/false, loc);
    // A pack can be for any number of them.
    do {
      if (next < a.params.size() && !check_one(given, a.params[next]))
        return false;
      if (next < a.params.size() && a.params[next].is_pack)
        break;
      ++next;
    } while (given.is_pack && next < a.params.size());
    next = std::min(next, a.params.size());
  }
  if (next < a.params.size() && !a.params[next].is_pack && !hasDefault(a, next))
    return failNumber(cx, a, /*is_few=*/true, loc);
  // Nothing is demanded of the argument if the parameter has no constraints.
  const bool is_constrained =
      p.has_requires_clause || std::ranges::any_of(p.params, std::identity(), &TemplateParam::concept_decl);
  const size_t index = &p - t.params.data();
  if (!is_constrained || (!a.has_constraint && !a.has_requires_clause) || !t.tree || index >= t.params.size())
    return true;
  Env *own = const_cast<Env *>(open(t.own, depthOf(t) + 1));
  ArgList self;
  for (const TemplateParam &q : p.params)
    self.push_back(dependentArg(q, 0, self.size()));
  own->args = u.arena.copy(std::span<const TemplateArg>(self));
  if (u.deduction.isAtLeastAsConstrained(*t.tree->params[index], own, a))
    return true;
  return cx.failTo(loc, "template template argument '" + std::string(a.name->name) +
                            "' is more constrained than template template parameter '" +
                            std::string(p.name ? p.name->name : "") + "'");
}

// One argument for each parameter, with those that are not given. None in `given`: not known.
bool Templates::complete(const Cx &cx, Tmpl &t, std::span<const TemplateArg> given, ArgList &out, SourceLoc loc,
                         size_t num) {
  if (!u.decls.typed(t))
    return cx.failed() ? false : cx.failTo(loc, "the parameters of the template have an error");
  auto invalid = [&](const TemplateParam &p, QualType type, const TemplateArg &a) {
    if (cx.failed())
      return false;
    if (p.kind == TemplateParam::Type)
      return cx.failTo(loc,
                       a.kind == TemplateArg::Type
                           ? "variably modified type '" + u.print(a.type) + "' cannot be used as a template argument"
                           : "template argument for template type parameter must be a type");
    if (p.kind == TemplateParam::Template)
      return cx.failTo(loc, "template argument for template template parameter must be a class template or type alias "
                            "template");
    if (a.kind == TemplateArg::Type || a.kind == TemplateArg::Template)
      return cx.failTo(loc, "template argument for non-type template parameter must be an expression");
    if (a.kind == TemplateArg::Integer && type->isBuiltinInteger() && a.type->isInteger())
      return cx.failTo(loc, "non-type template argument evaluates to " + std::to_string((long long)a.value) +
                                ", which cannot be narrowed to type '" + u.print(type) + "'");
    return cx.failTo(loc, "value of type '" + u.print(a.type) + "' is not implicitly convertible to '" + u.print(type) +
                              "'");
  };
  auto is_match = [&](const TemplateParam &p, const TemplateArg &a) {
    return p.kind != TemplateParam::Template || a.kind != TemplateArg::Template ||
           checkTemplateArgument(cx, t, p, templateOf(*a.decl), loc);
  };
  // Of typedefs: instances are the same for all of these.
  auto drop_attributes = [&](TemplateArg &a) {
    if (a.kind == TemplateArg::Type && t.template_kind != Template::Alias)
      a.type = {a.type.raw()->canonical, a.type.quals()};
  };
  size_t next_given = 0;
  out.reserve(t.params.size());
  for (size_t i = 0; i != std::min(t.params.size(), num); ++i) {
    const TemplateParam &p = t.params[i];
    QualType type = p.type;
    // template <class... T, T... N>: each element has its own type.
    const bool has_types = p.is_pack && !p.is_fixed && p.kind == TemplateParam::Value && namesPack(type);
    const bool needs_type = p.kind == TemplateParam::Value && !p.is_fixed && type->is_dependent && !has_types &&
                            !Initialization::isDeducedClass(type);
    if (needs_type && !p.is_pack) {
      type = typeOfValueParam(cx, t, i, out);
      if (!type)
        return false;
    }
    if (p.is_pack) {
      ArgList elements;
      if (next_given < given.size() && given[next_given].kind == TemplateArg::Pack) {
        const auto known = given[next_given++].elements();
        elements.assign(known.begin(), known.end());
      } else {
        for (; next_given < given.size() && !(p.is_fixed && elements.size() == p.elements.size()); ++next_given)
          if (given[next_given].kind != TemplateArg::None)
            elements.push_back(given[next_given]);
      }
      const bool is_open = elements.size() < p.elements.size() &&
                           std::ranges::any_of(elements, [](const TemplateArg &e) { return e.is_expansion; });
      if (p.is_fixed && elements.size() != p.elements.size() && !is_open)
        return failNumber(cx, t, elements.size() < p.elements.size(), loc);
      // Without elements, only a function template needs the type: a failed substitution removes it from the candidates.
      if (needs_type && (!elements.empty() || t.template_kind == Template::Function)) {
        type = typeOfValueParam(cx, t, i, out, -1, elements.empty());
        if (!type)
          return false;
      }
      for (size_t k = 0; k != elements.size(); ++k) {
        TemplateArg &e = elements[k];
        const TemplateParam &own = p.is_fixed ? p.elements[k] : p;
        if (p.is_fixed)
          type = own.type;
        if (has_types && !e.is_expansion) {
          type = typeOfValueParam(cx, t, i, out, k);
          if (!type)
            return false;
        }
        if (!convertArgument(cx, own, type, e))
          return invalid(own, type, e);
        drop_attributes(e);
        if (!is_match(own, e))
          return false;
      }
      out.push_back(packOf(elements));
      continue;
    }
    const size_t index = next_given++;
    TemplateArg a;
    const bool is_given = index < given.size() && given[index].kind != TemplateArg::None;
    if (is_given)
      a = given[index];
    else if (!hasDefault(t, i))
      return failNumber(cx, t, /*is_few=*/true, loc);
    else if (!defaultArg(cx, t, i, type, out, a))
      return false;
    if (!convertArgument(cx, p, type, a))
      return invalid(p, type, a);
    drop_attributes(a);
    if (!is_match(p, a))
      return false;
    a.is_defaulted = !is_given;
    out.push_back(a);
  }
  return next_given >= given.size() || failNumber(cx, t, /*is_few=*/false, loc);
}

NodeId Templates::valueOf(const Cx &cx, const TemplateArg &a, SourceLoc loc) {
  if (a.kind == TemplateArg::Object) {
    if (a.type->isRecord())
      return u.nodes.reference(cx, a.decl, loc);
    ConstantObject *const o = u.constants.interpreter.constantVariable(as<Variable>(*a.decl));
    if (a.type->isVector())
      return o ? u.constants.objectNode(cx, *o, a.type, loc) : Bad;
    ConstantValue number;
    return o && u.constants.interpreter.read(*o, 0, a.type, number) ? u.constants.constantNode(cx, number, a.type, loc)
                                                                    : Bad;
  }
  if (a.kind == TemplateArg::Integer) {
    if (a.type->isInteger())
      return u.nodes.constant(cx, a.value, a.type, loc);
    if (a.type->isFloat())
      return u.nodes.floatConstant(cx, (unsigned __int128)a.value, a.type, loc);
    return u.init.zeroValue(cx, a.type, loc);
  }
  if (a.kind != TemplateArg::Address)
    return cx.fail(loc, "a value that depends on a parameter is used");
  Decl *d = const_cast<Decl *>(a.decl);
  if (a.type->isMemberPointer())
    return u.nodes.memberConstant(cx, a.type, d, int32_t(a.value), loc);
  if (d->kind == DeclKind::Function) {
    // Whoever wrote the argument had access.
    Fn &f = as<Fn>(*d);
    if (!u.decls.result(f, cx, loc))
      return Bad;
    if (!cx.is_unevaluated)
      u.decls.isNoexcept(f);
    const NodeId e = u.nodes.reference(cx, &f, loc);
    return a.type->isReference() ? e : u.nodes.rvalue(cx, e);
  }
  const NodeId object = u.operators.nameVariable(cx, as<Variable>(*d), loc);
  if (object == Bad)
    return Bad;
  if (const QualType to = a.type->isReference() ? a.type.element() : QualType(), from = cx.typeOf(object);
      to && !a.value && to->canonical == from->canonical && to.quals() == from.quals())
    return object;
  NodeId pointer = u.init.addressOfObject(cx, object, loc);
  if (a.value) {
    pointer = u.nodes.cast(cx, pointer, u.types.pointerTo(u.types.charType()), false);
    pointer =
        u.nodes.pointerAdd(cx, pointer, u.nodes.constant(cx, a.value, u.types.get(TypeKind::Long), loc), false, loc);
  }
  pointer = u.nodes.cast(cx, pointer, u.types.pointerTo(a.type.element()), false);
  return a.type->isReference() ? u.nodes.dereference(cx, pointer, loc) : pointer;
}

//===----------------------------------------------------------------------===//
// Instances
//===----------------------------------------------------------------------===//

Instance *Templates::createInstance(const Cx &cx, const Tmpl *from, std::span<const TemplateArg> args) {
  auto *i = u.arena.create<Instance>();
  i->from = from, i->args = args;
  i->depth = cx.instance_depth + 1;
  return i;
}

static std::string unsatisfied(const Tmpl &t, std::span<const TemplateArg> args) {
  return "constraints not satisfied for '" + std::string(t.name->name) + print(args) + "'";
}

QualType Templates::targetOfAlias(QualType t) {
  while (t && t->kind == TypeKind::TemplateId && as<Template>(t->decl)->template_kind == Template::Alias && t.element())
    t = t.element().with(t.quals());
  return t;
}

QualType Templates::typeOf(const Cx &cx, Tmpl &t, std::span<const TemplateArg> given, SourceLoc loc) {
  if (t.template_kind == Template::Param)
    return u.types.templateId(&t, given);
  if (!u.decls.typed(t))
    return cx.failTo(loc, "the parameters of the template have an error"), QualType();
  // An expansion for a parameter that is no pack: it is not known which one has what.
  const bool has_last_pack = !t.params.empty() && t.params.back().is_pack;
  for (size_t i = 0; i != given.size(); ++i)
    if (given[i].is_expansion && (i < t.params.size() ? !t.params[i].is_pack : !has_last_pack)) {
      // CWG1430: the target cannot show it.
      if (t.template_kind == Template::Alias && i < t.params.size())
        return cx.fail(loc, "pack expansion used as argument for non-pack parameter of alias template"), QualType();
      return u.types.templateId(&t, given);
    }
  ArgList all;
  if (!complete(cx, t, given, all, loc))
    return {};
  const bool is_dependent = isAnyDependent(all);
  if (t.builtin)
    return is_dependent ? u.types.templateId(&t, all) : typeOfBuiltinTemplate(cx, t, all, loc);
  if (!is_dependent && (t.has_requires_clause || t.has_constraint) && !satisfiesParams(cx, t, all)) {
    if (!cx.failed()) {
      const Notes notes = cx.errors->isQuiet() ? Notes() : whyUnsatisfied([&] { satisfiesParams(cx, t, all); });
      cx.fail(loc, unsatisfied(t, all));
      u.addNotes(notes);
    }
    return {};
  }
  // One of a class with open parameters is open, too.
  if (t.template_kind == Template::Class) {
    if (is_dependent || (t.env && t.env->open))
      return u.types.templateId(&t, all);
    Class *const c = classOf(cx, t, all, loc);
    if (u.references)
      u.references->nameClass(cx, loc, *c);
    return c->type;
  }
  if (t.template_kind != Template::Alias)
    return cx.failTo(loc, "'" + std::string(t.name->name) + "' does not name a type"), QualType();
  // Another typedef of an argument would have the same entry.
  const bool has_attributes = std::ranges::any_of(
      all, [](const TemplateArg &a) { return a.kind == TemplateArg::Type && a.type.raw() != a.type.raw()->canonical; });
  if (auto it = t.values.find({all}); it != t.values.end() && !has_attributes)
    return it->second.type;
  Cx own;
  const Env *env = bind(t.env, depthOf(t), all);
  if (!enter(cx, t, env, own))
    return {};
  own.alias_class = cx.access_class ? cx.access_class : cx.alias_class;
  const auto &tree = *as<TypedefTree>(t.tree->pattern);
  QualType type = u.type_trees.of(own, *tree.type);
  if (type && !tree.attributes().empty()) {
    Attributes attrs;
    type = u.type_trees.withAttributes(own, type, tree.attributes(), attrs);
  }
  if (!type)
    return {};
  // Whether the arguments exist is part of the declaration although the type does not show them.
  if (is_dependent && !type->is_dependent)
    type = u.types.templateId(&t, all, type);
  if (!has_attributes)
    t.values[{env->args}] = TemplateArg::ofType(type);
  return type;
}

QualType Templates::typeOfBuiltinTemplate(const Cx &cx, const Tmpl &t, std::span<const TemplateArg> args,
                                          SourceLoc loc) {
  if (t.builtin == Template::TypePackElement) {
    if (uint64_t(args[0].value) < args[1].count)
      return args[1].pack[uint64_t(args[0].value)].type;
    return cx.fail(loc, "a parameter pack may not be accessed at an out of bounds index"), QualType();
  }
  if (t.builtin == Template::CommonType) {
    const QualType type = commonType(cx, templateOf(*args[0].decl), {args[3].pack, args[3].count}, loc);
    if (!type)
      return cx.failed() ? QualType() : args[2].type;
    const TemplateArg arg = TemplateArg::ofType(type);
    return typeOf(cx, templateOf(*args[1].decl), {&arg, 1}, loc);
  }
  if (args[2].value < 0 || args[2].value > 1 << 20)
    return cx.fail(loc, "invalid length of an integer sequence"), QualType();
  ArgList all{args[1]};
  for (int64_t i = 0; i != args[2].value; ++i)
    all.push_back(TemplateArg::ofInteger(args[1].type, i));
  return typeOf(cx, templateOf(*args[0].decl), all, loc);
}

QualType Templates::commonType(const Cx &outer, Tmpl &base, std::span<const TemplateArg> types, SourceLoc loc) {
  Scratch scratch;
  Cx global;
  global.state = &scratch.state, global.errors = outer.errors, global.base = outer.base;
  global.instance_depth = outer.instance_depth;
  auto of_two = [&](QualType a, QualType b) {
    const TemplateArg both[] = {TemplateArg::ofType(a), TemplateArg::ofType(b)};
    // There can be no specializations for these.
    auto is_fundamental = [](QualType t) {
      return (t->isArithmetic() && !t->isEnum()) || t->isVoid() || t->isNullPtr();
    };
    if (is_fundamental(a) && is_fundamental(b))
      return commonType(outer, base, both, loc);
    Attempt attempt(global);
    const QualType type = typeOf(attempt.cx, base, both, loc);
    return attempt.failed() ? QualType() : type;
  };
  if (types.empty())
    return {};
  if (types.size() != 2) {
    QualType type = types[0].type;
    for (const TemplateArg &next : types.subspan(types.size() > 1))
      if (type = of_two(type, next.type); !type)
        break;
    return type;
  }
  QualType a = u.traits.decay(types[0].type), b = u.traits.decay(types[1].type);
  if (a != types[0].type || b != types[1].type)
    return of_two(a, b);
  auto of_conditional = [&]() -> QualType {
    Attempt attempt(global);
    const UnevaluatedOperand operand(u.operators, attempt.cx);
    const Cx &cx = operand.cx;
    const NodeId e =
        u.operators.conditionalCXX(cx, u.nodes.opaque(cx, u.types.get(TypeKind::Bool), loc),
                                   u.traits.valueOfType(cx, a, loc), u.traits.valueOfType(cx, b, loc), loc);
    return e == Bad || cx.failed() ? QualType() : u.traits.decay(cx.typeOf(e));
  };
  QualType type = of_conditional();
  if (!type && u.since(LangOptions::CXX20) && !a->isVoid() && !b->isVoid()) {
    a = u.types.referenceTo(a.with(QualType::Const), false), b = u.types.referenceTo(b.with(QualType::Const), false);
    type = of_conditional();
  }
  return type;
}

QualType Templates::initializerListOf(const Cx &cx, QualType element, SourceLoc loc) {
  Decl *d = targetOf(u.lookup.inStd("initializer_list"));
  if (!d || d->kind != DeclKind::Template) {
    cx.fail(loc, "cannot deduce type of initializer list because std::initializer_list was not found; include "
                 "<initializer_list>");
    return {};
  }
  const TemplateArg arg = TemplateArg::ofType(element);
  return typeOf(cx, templateOf(*d), {&arg, 1}, loc);
}

void Templates::setTree(Class &c, ClassTree &tree, const Env *env) {
  c.tree = &tree, c.env = env;
  if (tree.tmpl && tree.tmpl->is_specialization && tree.tmpl->params.empty() && !tree.is_templated)
    tree.specialized = &c;
  Env inner{Env::OfClass};
  inner.outer = env, inner.cls = &c, inner.open = env ? env->open : 0;
  c.inner = &u.envs.emplace_back(inner);
  c.slots = u.arena.array<Decl *>(tree.num_slots);
}

Class *Templates::classOf(const Cx &outer, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc) {
  if (auto it = t.instances.find({args}); it != t.instances.end())
    return as<Class>(it->second);
  Cx cx;
  cx.instance_depth = outer.instance_depth;
  cx.errors = &u.loud, cx.base = &u.tokens[t.tree->base];
  const Env *env = bind(t.env, depthOf(t), args);
  auto *c = as<Class>(u.decls.create(cx, *t.tree->pattern, env, t.scope));
  if (!c)
    return nullptr;
  // The definition is chosen when somebody needs more than the name.
  c->instance = createInstance(cx, &t, env->args), c->tmpl = &t;
  c->name = t.name, c->loc = t.loc ? t.loc : loc;
  u.setRequest(c->request, loc);
  c->is_union = t.is_union;
  c->access = t.access, c->abi_tags = t.abi_tags;
  if (t.visibility.type)
    c->visibility = t.visibility;
  c->is_open = false, c->type = u.types.record(c);
  if (!hasExternalName(*c))
    c->linkage = Linkage::Internal;
  t.instances[{env->args}] = c;
  return c;
}

Class &Templates::patternClass(Tmpl &t, const Env *env, QualType type) {
  Cx cx;
  cx.errors = &u.loud, cx.base = &u.tokens[t.tree->base], cx.env = env;
  auto &c = as<Class>(*u.decls.create(cx, *t.tree->pattern, env, t.scope));
  TemplateTree *definition = definitionOf(t);
  setTree(c, *as<ClassTree>((definition ? definition : t.tree)->pattern), env);
  c.tmpl = &t, c.name = t.name, c.type = type;
  return c;
}

// Of a partial specialization the type inside of it has its arguments.
Class &Templates::openClass(Tmpl &t) {
  if (!t.open_class) {
    u.decls.typed(t);
    const QualType type = t.primary ? u.types.templateId(t.primary, t.pattern) : u.types.templateId(&t, ownArgs(t));
    Class &c = patternClass(t, t.own, type);
    c.is_open = true;
    t.open_class = &c;
  }
  return *t.open_class;
}

bool Templates::chooseDefinition(Class &c) {
  auto *i = const_cast<Instance *>(c.instance);
  if (i && i->pattern)
    return true;
  // A specialization can wait even if the template is defined.
  if (!c.tree || !c.tree->definition || (i && i->from && !i->is_explicit_specialization))
    u.readDefinitions(c.tree), i = const_cast<Instance *>(c.instance);
  if (c.is_open || !i || !i->from || i->is_explicit_specialization || i->pattern)
    return true;
  Tmpl &t = templateOf(*i->from);
  ArgList own;
  if (c.is_choosing)
    return false;
  c.is_choosing = true;
  Tmpl *p = choosePattern(t, i->args, i->depth, own, c.request.loc ? c.request.loc : c.loc, &c);
  c.is_choosing = false;
  if (!p)
    return false;
  TemplateTree *definition = definitionOf(*p);
  if (!definition) {
    // Until a definition follows, the class is incomplete, whatever the primary template has.
    if (auto &pattern = *as<ClassTree>(p->tree->pattern); p != &t && c.tree != &pattern)
      setTree(c, pattern, bind(p->env, depthOf(*p), own));
    return true;
  }
  const Env *env = bind(p->env, depthOf(*p), own);
  i->pattern = p;
  setTree(c, *as<ClassTree>(definition->pattern), env);
  return true;
}

Tmpl *Templates::choosePattern(Tmpl &t, std::span<const TemplateArg> args, uint32_t depth,
                               ArgList &pattern_args, SourceLoc loc, const Record *self) {
  addPartials(t);
  std::vector<std::pair<Tmpl *, ArgList>> matches, worse;
  // By index: matching can make other instances, and these find more of them.
  for (size_t i = t.partials.size(); i--;)
    if (ArgList own; u.deduction.pattern(*t.partials[i], args, own, depth, self))
      (t.template_kind == Template::Class && usesPackForOne(t.partials[i]->params, own) ? worse : matches)
          .push_back({t.partials[i], std::move(own)});
  if (matches.empty() && !worse.empty() && usesPackForOne(t.params, args))
    matches = std::move(worse);
  if (matches.empty()) {
    pattern_args.assign(args.begin(), args.end());
    return &t;
  }
  auto is_better = [&](Tmpl &a, Tmpl &b) {
    return u.deduction.isMoreSpecializedPattern(a, b) && !u.deduction.isMoreSpecializedPattern(b, a);
  };
  Tmpl *best = nullptr;
  for (auto &[p, own] : matches)
    if (!best || is_better(*p, *best))
      best = p, pattern_args = own;
  for (auto &[p, own] : matches)
    if (p != best && !is_better(*best, *p)) {
      u.loud.report(loc, "ambiguous partial specializations of '" + std::string(t.name->name) + print(args) + "'");
      return nullptr;
    }
  return best;
}

Fn *Templates::declareInstance(const Cx &cx, Tmpl &t, const Env *env, const Cx &outer) {
  Fn *f = as<Fn>(u.decls.create(cx, *t.tree->pattern, env, t.scope));
  if (!f)
    return nullptr;
  f->instance = createInstance(outer, &t, env->args);
  f->tmpl = &t;
  f->access = t.access, f->order = t.order;
  return u.decls.typed(*f) && !cx.failed() && f->type->isFunction() ? f : nullptr;
}

Fn *Templates::patternWith(Tmpl &t, std::span<const TemplateArg> args) {
  if (!t.tree || t.inherited)
    return nullptr;
  Errors quiet(u);
  Cx start, cx;
  start.errors = &quiet;
  const Env *env = bind(t.env, depthOf(t), args);
  return enter(start, t, env, cx) ? declareInstance(cx, t, env, start) : nullptr;
}

Fn *Templates::functionOf(const Cx &outer, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc) {
  // A failure is remembered without its reason.
  if (auto it = t.instances.find({args});
      it != t.instances.end() && (it->second || !std::exchange(u.rejection.may_retry, false)))
    return as<Fn>(it->second);
  // An unevaluated operand needs no definition. Looking for one reads the later overloads of the name, which may need
  // what the operand is the type of.
  if (!outer.is_unevaluated && u.readDefinitions(t.tree))
    return functionOf(outer, t, args, loc);
  const Env *env = bind(t.env, depthOf(t), args);
  // Whoever needs it now, to make it, finds nothing.
  t.instances[{env->args}] = nullptr;
  const uint32_t num_unfinished = u.decls.num_unfinished;
  Fn *const f = makeFunction(outer, t, env);
  // A declaration that makes no sense while a class is being completed can make sense after that:
  //   template <class T> Any(T t, enable_if_t<!is_convertible<T, Any>::value> = {});
  // is no candidate for the conversion that decides on is_convertible<T, Any>.
  if (!f && u.decls.num_unfinished != num_unfinished)
    t.instances.erase({env->args});
  return f;
}

Fn *Templates::makeFunction(const Cx &outer, Tmpl &t, const Env *env) {
  const std::span<const TemplateArg> own = env->args;
  Fn *f = nullptr;
  if (t.inherited) {
    Fn *g = functionOf(outer, templateOf(*t.inherited), own, t.loc);
    f = g ? u.classes.inheritConstructor(*classAround(t.scope), *g, t.loc) : nullptr;
    if (f)
      f->instance = createInstance(outer, &t, own);
    for (auto [it, end] = u.also_inherited_templates.equal_range(&t); f && it != end; ++it)
      if (Fn *const also = functionOf(outer, *it->second, own, t.loc))
        u.also_inherited.emplace(f, also);
    if (f && f->parent->is_complete)
      u.classes.finishDefaulted(outer, *f);
    return as<Fn>(t.instances[{own}] = f);
  }
  Errors quiet(u);
  Cx start = outer, cx;
  start.errors = &quiet;
  if (!enter(start, t, env, cx))
    return nullptr;
  if ((t.has_requires_clause || t.has_constraint) && !satisfiesParams(start, t, own))
    return rejectUnsatisfied(true, [&] { satisfiesParams(start, t, own); }), nullptr;
  f = declareInstance(cx, t, env, outer);
  if (!f)
    return nullptr;
  if (const Fn *const g = t.with_defaults ? functionOf(outer, *t.with_defaults, own, t.loc) : nullptr)
    f->ownRare(u.arena).primary = g, f->num_required = g->num_required;
  f->special = SpecialMember::None;
  f->is_extern_c = false;
  if (const Specifiers *s = f->tree->specifiers; s && s->explicit_value) {
    Scratch scratch;
    cx.state = &scratch.state;
    const std::optional<bool> value = u.exprs.explicitValue(cx, *s->explicit_value);
    if (!value)
      return nullptr;
    f->is_explicit = *value;
  }
  if (!hasExternalName(*f))
    f->linkage = Linkage::Internal;
  f->is_linkonce = f->linkage == Linkage::External;
  t.instances[{own}] = f;
  return f;
}

Var *Templates::variableOf(const Cx &cx, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc) {
  ArgList all, own;
  if (!complete(cx, t, args, all, loc))
    return nullptr;
  u.readDefinitions(t.tree);
  if (auto it = t.instances.find({all}); it != t.instances.end())
    return as<Var>(it->second);
  if ((t.has_requires_clause || t.has_constraint) && !satisfiesParams(cx, t, all)) {
    if (!cx.failed()) {
      const Notes notes = cx.errors->isQuiet() ? Notes() : whyUnsatisfied([&] { satisfiesParams(cx, t, all); });
      cx.fail(loc, unsatisfied(t, all));
      u.addNotes(notes);
    }
    return nullptr;
  }
  Tmpl *p = choosePattern(t, all, cx.instance_depth, own, loc);
  Cx inner;
  if (!p)
    return cx.fail(loc, "ambiguous partial specializations of '" + std::string(t.name->name) + "'"), nullptr;
  const Env *env = bind(p->env, depthOf(*p), own);
  if (!enter(cx, *p, env, inner))
    return nullptr;
  auto *v = as<Var>(u.decls.create(inner, *p->tree->pattern, env, t.scope));
  if (!v)
    return nullptr;
  const std::span<const TemplateArg> known = u.arena.copy(std::span<const TemplateArg>(all));
  Instance *i = createInstance(cx, &t, known);
  i->pattern = p;
  v->instance = i, v->tmpl = &t;
  v->name = t.name, v->loc = t.loc, v->access = t.access;
  u.setRequest(v->request, loc);
  // Its initializer can name it.
  t.instances[{known}] = v;
  if (!u.decls.typed(*v, cx.errors->isQuiet())) {
    t.instances.erase({known});
    return cx.failed() || u.hasErrors() ? (cx.errors->silence(), nullptr)
                                        : (cx.fail(loc, "the type of the variable has an error"), nullptr);
  }
  const Specifiers *s = v->tree->specifiers;
  v->is_static_member = classAround(t.scope) != nullptr;
  v->is_inline = s && (s->is_inline || s->is_constexpr);
  const bool is_internal =
      (!v->is_static_member && s && s->storage == Storage::Static) || Classes::isInternalScope(t.scope);
  v->linkage = is_internal || !hasExternalName(*v) ? Linkage::Internal : Linkage::External;
  v->is_linkonce = v->linkage == Linkage::External;
  return v;
}

Tmpl &Templates::inheritTemplate(Class &c, Tmpl &from) {
  u.decls.typed(from);
  Tmpl &t = *u.create<Tmpl>(DeclKind::Template, from.loc, from.name, {});
  as<Template>(t) = from;
  t.scope = &c.members, t.inherited = &from;
  t.tree = from.tree, t.env = from.env, t.own = from.own, t.typed = from.typed;
  return t;
}

//===----------------------------------------------------------------------===//
// Explicit specializations and instantiations
//===----------------------------------------------------------------------===//

// Whether `t` defines `v`, which is made from a variable template. A static member has an initializer in an explicit
// specialization, and is defined behind its class otherwise.
bool Templates::defines(const VariableTree &t, const Var &v) {
  const bool has_init = t.style != InitStyle::None;
  const bool is_enough = v.is_static_member && !v.is_inline
                             ? (v.instance->is_explicit_specialization ? has_init : t.qualified() != nullptr)
                             : true;
  return is_enough && (has_init || t.specifiers->storage != Storage::Extern);
}

// The function of a template, or the member of a class made from one, whose type is that of `wanted`.
Fn *Templates::findSpecialized(const Cx &cx, const NameTree *name, Symbol *primary, Fn &wanted, SourceLoc loc) {
  Lookup::Found names;
  if (name ? !u.lookup.find(cx, *name, names) : !primary)
    return nullptr;
  if (!name)
    u.lookup.add(cx, primary, nullptr, names, /*with_hidden=*/true);
  // Not what a using-declaration in the class names.
  erase_if(names, [](Decl *d) { return targetOf(d) != d && d->scope && d->scope->kind == DeclScope::Class; });
  SmallVector<Decl *> found;
  u.overloading.collectOverloads(names, found);
  Fn *best = nullptr;
  const bool has_args = name && name->has_args;
  if (!has_args) {
    // A member of an instance: the one that a call would take.
    for (Decl *d : found)
      if (auto *f = d->kind == DeclKind::Function ? as<Fn>(d) : nullptr;
          f && f->tree && u.decls.typed(*f) && f->parent && f->type->method_quals == wanted.type->method_quals &&
          f->type->ref_qualifier == wanted.type->ref_qualifier &&
          std::ranges::equal(f->type->params, wanted.type->params,
                             [&](QualType a, QualType b) { return a->canonical == b->canonical; }) &&
          (f->function_kind != FunctionKind::Conversion ||
           u.overloading.isSame(f->type.element(), wanted.type.element())) &&
          u.deduction.satisfiesConstraints(*f) && (!best || u.deduction.compareConstraints(*f, *best) > 0))
        best = f;
    if (best)
      return best;
  }
  ArgList args;
  if (has_args && !explicitArgs(cx, found, name->args(), args))
    return nullptr;
  std::vector<Fn *> fitting;
  auto find_fitting = [&] {
    for (Decl *d : found) {
      if (d->kind != DeclKind::Template)
        continue;
      Fn *f = u.deduction.fromType(cx, templateOf(*d), args, wanted.type, /*is_declaration=*/true);
      if (!f || !u.decls.hasSameResult(*f, wanted))
        continue;
      fitting.push_back(f);
      if (!best || u.overloading.compareInstances(*f, *best, args.size()) > 0)
        best = f;
    }
  };
  find_fitting();
  if (!best) {
    // What failed before can name a class that is specialized since.
    size_t num_failed = 0;
    for (Decl *d : found)
      if (d->kind == DeclKind::Template)
        num_failed += std::erase_if(templateOf(*d).instances, [](const auto &i) { return !i.second; });
    if (num_failed)
      find_fitting();
  }
  for (Fn *f : fitting)
    if (f != best && u.overloading.compareInstances(*best, *f, args.size()) <= 0) {
      cx.fail(loc, "'" + u.operators.nameOf(*f) +
                       "' ambiguously refers to more than one function template; explicitly specify additional "
                       "template arguments to identify a particular function template");
      return nullptr;
    }
  return best;
}

// Of a member of an instance that is declared outside of it.
static bool failMember(const Cx &cx, const TemplateTree &tree, const Record &in, SourceLoc loc) {
  const auto *const f = tree.pattern->kind == DeclTreeKind::Function ? as<FunctionTree>(tree.pattern) : nullptr;
  return cx.followTo(loc,
                     std::string("out-of-line ") + (f && !f->is_definition ? "declaration" : "definition") + " of '" +
                         std::string(tree.pattern->name->name) + "' does not match any declaration in '" +
                         print(in.type, /*is_cxx=*/true) + "'",
                     {tree.pattern->name, in.type});
}

void Templates::specializeMember(const Cx &cx, TemplateTree &tree) {
  const NameTree *name = tree.pattern->kind == DeclTreeKind::Class      ? as<ClassTree>(tree.pattern)->qualified()
                         : tree.pattern->kind == DeclTreeKind::Function ? as<FunctionTree>(tree.pattern)->qualified()
                         : tree.pattern->kind == DeclTreeKind::Variable ? as<VariableTree>(tree.pattern)->qualified()
                                                                        : nullptr;
  QualType owner;
  if (!name || !u.lookup.scopeType(cx, *name, owner))
    return;
  Lookup::Found found;
  if (!owner || !owner->isRecord() || !chooseDefinition(as<Class>(*owner->record)) || !u.lookup.find(cx, *name, found))
    return;
  auto &c = as<Class>(*owner->record);
  if (tree.pattern->kind == DeclTreeKind::Function)
    for (Decl *d : found)
      if (auto *t = d->kind == DeclKind::Template ? as<Tmpl>(d) : nullptr;
          t && u.decls.typed(*t) && t->function && t->function->is_static_member)
        as<FunctionTree>(tree.pattern)->is_static = true;
  Tmpl &own = templateFor(cx, tree, c.inner, &c.members);
  for (Decl *d : found) {
    d = targetOf(d);
    if (d->kind != DeclKind::Template)
      continue;
    auto &t = as<Tmpl>(*d);
    if (t.template_kind != own.template_kind || (own.template_kind == Template::Function && !u.decls.isSame(t, own)))
      continue;
    // The first condition can name the parameters of the class, for which there are arguments here.
    if (const auto *f = as<Fn>(t.function))
      if (const ExprTree *const value = f->tree->type->function->noexcept_value;
          !(value && value->mask & listsBelow(t.tree->depth)) &&
          !u.decls.checkExceptions(*f, as<Fn>(*own.function), *cx.errors))
        return;
    if (tree.is_specialization) {
      addPartials(t);
      addPartial(t, tree);
    } else {
      const Function *const f = t.function;
      const uint32_t num_required = f ? f->num_required : 0;
      if (f && num_required != f->type->params.size())
        t.with_defaults = &templateFor(cx, *t.tree, t.env, t.scope);
      replaceTree(t, tree);
      t.env = c.inner, t.is_defined = hasBody(tree);
      if (t.with_defaults && u.decls.typed(t) && u.decls.typed(*t.with_defaults))
        t.function->num_required = num_required;
    }
    tree.symbol->entity = tree.pattern->kind == DeclTreeKind::Class ? &t : tree.symbol->entity;
    return;
  }
  failMember(cx, tree, c, cx.loc(tree.extent));
}

// A member of an instance is read in its class.
bool Templates::enterOwner(const Cx &cx, const FunctionTree &f, const Env *&env, DeclScope *&scope) {
  QualType owner;
  if (f.owner && f.qualified() && f.qualified()->isQualified() && !u.lookup.scopeType(cx, *f.qualified(), owner))
    return false;
  if (!owner || !owner->isRecord())
    return true;
  auto &c = as<Class>(*owner->record);
  if (!chooseDefinition(c))
    return false;
  env = c.inner, scope = &c.members;
  return true;
}

static std::string nameOf(Unit &u, const Fn &f) {
  return u.operators.nameOf(f) +
         (f.function_kind != FunctionKind::Conversion && f.instance && f.instance->from ? print(f.instance->args) : "");
}

// Whether a variable of type `known` can be declared again with `type`: the same type, or an array type of which one
// has no bound.
static bool canRedeclare(Unit &u, QualType known, QualType type) {
  return u.types.composite(known, type) && u.overloading.isSame(elementOf(known), elementOf(type));
}

Decl *Templates::declareSpecialization(const Cx &outer, TemplateTree &tree, DeclScope *scope) {
  Cx cx = outer;
  cx.ignores_access = true;
  const SourceLoc loc = cx.loc(tree.extent);
  auto fail = [&](std::string message) -> Decl * {
    if (!cx.failed())
      cx.fail(loc, std::move(message));
    return nullptr;
  };
  // The first thing that the name finds: a template, or a member of an instance.
  auto find = [&](const NameTree *name) -> Decl * {
    Lookup::Found found;
    if (name && name->isQualified())
      return u.lookup.find(cx, *name, found) && !found.empty() ? targetOf(found[0]) : nullptr;
    return tree.primary ? targetOf(u.lookup.entityOf(cx, *tree.primary)) : nullptr;
  };
  auto specialized = [&](const Instance *&instance, bool has_visibility = false) {
    if (!instance)
      instance = createInstance(cx, nullptr, {});
    auto &i = const_cast<Instance &>(*instance);
    i.is_explicit_specialization = true;
    i.has_visibility |= has_visibility;
  };
  if (!tree.pattern || tree.pattern->kind == DeclTreeKind::Template) {
    cx.unsupported(loc, "explicit specialization of a member template");
    return nullptr;
  }
  if (tree.pattern->kind == DeclTreeKind::Class) {
    ClassTree &c = *as<ClassTree>(tree.pattern);
    Decl *d = find(c.qualified());
    Class *r = nullptr;
    if (d && d->kind == DeclKind::Template && as<Tmpl>(d)->template_kind == Template::Class) {
      Tmpl &t = as<Tmpl>(*d);
      ArgList given, all;
      if (!argsOf(cx, tree.args, given, &t) || !complete(cx, t, given, all, loc))
        return nullptr;
      r = classOf(cx, t, all, loc);
    } else if (d && d->kind == DeclKind::Record) {
      r = as<Class>(d);
    }
    if (!r)
      return fail("expected the name of a class template");
    const bool is_known = r->bases_known != State::Unknown || r->completed != State::Unknown;
    if (is_known && !(r->instance && r->instance->is_explicit_specialization)) {
      const bool is_member = !r->instance || !r->instance->from;
      specialized(r->instance);
      return fail("explicit specialization of '" + (is_member ? std::string(r->name->name) : u.print(r->type)) +
                  "' after instantiation");
    }
    if (r->instance && r->instance->is_explicit_specialization && r->tree != &c && r->tree->is_definition &&
        c.is_definition)
      return fail("redefinition of '" + std::string(r->name->name) +
                  (r->instance->from ? print(r->instance->args) : "") + "'");
    if (!r->instance)
      r->instance = createInstance(cx, nullptr, {});
    // Not a declaration behind the definition, and not again if a friend in the class has asked for it already.
    if (r->tree != &c && (c.is_definition || !r->instance->is_explicit_specialization))
      setTree(*r, c, cx.env);
    specialized(r->instance);
    r->is_union = c.key == Tok::Union;
    return r;
  }
  if (tree.pattern->kind == DeclTreeKind::Function) {
    FunctionTree &g = *as<FunctionTree>(tree.pattern);
    const Env *env = cx.env;
    if (!enterOwner(cx, g, env, scope))
      return nullptr;
    auto *own = as<Fn>(u.decls.create(cx, g, env, scope));
    if (own)
      own->ignores_access = true;
    if (!own || !u.decls.typed(*own))
      return nullptr;
    Fn *f = findSpecialized(cx, g.qualified(), tree.primary, *own, loc);
    if (!f || (tree.is_member && f->instance && f->instance->from))
      return tree.is_member && scope && scope->kind == DeclScope::Class
                 ? (failMember(cx, tree, *as<Record>(scope->owner), loc), nullptr)
                 : fail("no function template matches function template specialization '" +
                        std::string(g.name ? g.name->name : "") + "'");
    if (f->instance && f->instance->is_explicit_specialization && own->is_deleted && !f->is_deleted)
      return fail("deleted definition must be first declaration");
    if (!f->instance || !f->instance->is_explicit_specialization) {
      // One that waited was declared before the use.
      if ((f->is_used && !u.num_readers) || f->checked != State::Unknown ||
          (f->instance && f->instance->is_explicit_instantiation))
        return fail("explicit specialization of '" + u.operators.nameOf(*f) + "' after instantiation");
      f->first_loc = own->loc;
      if (!u.decls.typed(*f) || !u.decls.update(*f))
        return nullptr;
      const Fn *const before = u.arena.create<Fn>(*f);
      f->ownRare(u.arena).primary = before;
      if (f->parent && !(f->instance && f->instance->from) && !u.decls.hasSameResult(*f, *own))
        return cx.failTo(own->loc, "return type of out-of-line definition of '" + u.print(f->parent->type) +
                                       "::" + u.operators.nameOf(*f) + "' differs from that in the declaration"),
               nullptr;
      if (!u.decls.checkConvention(cx, *f, own->type->convention, own->loc) ||
          !u.decls.checkExceptions(*f, *own, *cx.errors))
        return nullptr;
    } else if (f->is_defined && f->tree != own->tree) {
      return own->is_defined ? fail("redefinition of '" + nameOf(u, *f) + "'") : f;
    }
    if (!u.decls.specializeAttributes(cx, *f, *own, g.attributes(), loc))
      return nullptr;
    specialized(f->instance, f->attrs.own_visibility);
    f->tree = own->tree, f->merged = own->merged, f->env = own->env, f->frame = own->frame;
    if (f->frame)
      f->frame->function = f;
    f->setPacks(own->packs(), u.arena);
    f->params = own->params, f->has_no_variables = own->has_no_variables;
    // The default arguments are those of the template.
    f->num_required = f->primary()->num_required;
    const bool is_noexcept = own->type.isNoexcept() || (f->function_kind == FunctionKind::Destructor &&
                                                        !own->is_exception_known && u.decls.isNoexcept(*f));
    const QualType type = u.types.withConvention(own->type, f->type->convention);
    f->type = u.types.method(type, type->method_quals, type->ref_qualifier, is_noexcept);
    f->is_exception_known = own->is_exception_known;
    f->has_deduced_result = own->has_deduced_result;
    f->declared_result = own->declared_result;
    f->is_defined = own->is_defined, f->is_deleted = own->is_deleted, f->is_defaulted = own->is_defaulted;
    f->is_defaulted_later = own->is_defaulted_later;
    f->is_inline = own->is_inline || own->is_constexpr || own->is_consteval;
    f->is_constexpr = own->is_constexpr || own->is_consteval, f->is_consteval = own->is_consteval;
    f->is_linkonce = f->is_inline && f->linkage == Linkage::External;
    f->typed = State::Known, f->checked = State::Unknown;
    return f;
  }
  if (tree.pattern->kind != DeclTreeKind::Variable && tree.pattern->kind != DeclTreeKind::Field)
    return fail("an explicit specialization of something that is no template");
  VariableTree &g = *as<VariableTree>(tree.pattern);
  Decl *d = find(g.qualified());
  auto *own = as<Var>(u.decls.create(cx, g, cx.env, scope));
  if (own)
    own->ignores_access = true;
  if (!d || !own || !u.decls.typed(*own))
    return fail("expected the name of a variable template");
  if (d->kind == DeclKind::Variable) {
    // A static member of an instance.
    auto *v = as<Var>(d);
    if (v->instance && v->instance->is_explicit_specialization && v->tree != &g && v->tree->style != InitStyle::None &&
        g.style != InitStyle::None)
      return fail("redefinition of '" + std::string(v->name->name) + "'");
    if (v->instance && v->instance->is_explicit_instantiation && !v->instance->is_explicit_specialization)
      return fail("explicit specialization of '" + std::string(v->name->name) + "' after instantiation");
    if (!u.decls.typed(*v))
      return nullptr;
    QualType known = v->type;
    if (known->isArray() && !known->is_unbounded) {
      // The bound can be that of the definition of the template, which the specialization replaces.
      Cx there = cx;
      there.env = v->env, there.base = &u.tokens[v->tree->base];
      const QualType in_class = u.type_trees.of(there, *v->tree->type);
      if (!in_class)
        return nullptr;
      if (in_class->isArray() && in_class->is_unbounded)
        known = u.types.unboundedArrayOf(known.element());
    }
    if (!u.init.containsAuto(known) && !u.init.containsAuto(own->type) && !canRedeclare(u, known, own->type))
      return fail("redeclaration of '" + std::string(v->name->name) + "' with a different type: '" +
                  u.print(own->type) + "' vs '" + u.print(known) + "'");
    if (!u.decls.checkThread(cx, *v, own->tls != TLSKind::None, loc) ||
        !u.decls.specializeAttributes(cx, *v, *own, g.attributes(), loc))
      return nullptr;
    specialized(v->instance, v->attrs.own_visibility);
    v->tree = &g, v->merged = nullptr, v->env = cx.env, v->type = own->type;
    // Its initializer is in the class.
    if (const Class *c = classAround(v->scope))
      v->linkage = c->linkage, v->env = c->inner;
    v->is_inline = own->is_inline, v->is_defined = own->is_defined;
    v->is_linkonce = v->is_inline && v->linkage == Linkage::External;
    v->typed = State::Known, v->initialized = State::Unknown;
    return v;
  }
  if (d->kind != DeclKind::Template || as<Tmpl>(d)->template_kind != Template::Variable)
    return fail("expected the name of a variable template");
  Tmpl &t = as<Tmpl>(*d);
  ArgList given, all;
  if (!argsOf(cx, tree.args, given, &t) || !complete(cx, t, given, all, loc))
    return nullptr;
  if (const auto it = t.instances.find({all}); it != t.instances.end()) {
    auto *v = as<Var>(it->second);
    if (!v || !v->instance->is_explicit_specialization)
      return fail("explicit specialization of '" + std::string(t.name->name) + "' after instantiation");
    if (!u.decls.specializeAttributes(cx, *v, *own, g.attributes(), loc))
      return nullptr;
    if (!defines(g, *v))
      return v;
    if (defines(*v->tree, *v))
      return fail("redefinition of '" + std::string(t.name->name) + print(all) + "'");
    v->tree = &g, v->merged = nullptr, v->env = own->env, v->type = own->type;
    v->is_inline = own->is_inline, v->is_linkonce = v->is_inline && v->linkage == Linkage::External;
    v->initialized = State::Unknown;
    return v;
  }
  const std::span<const TemplateArg> known = u.arena.copy(std::span<const TemplateArg>(all));
  if (t.tree && !own->attrs.own_visibility) {
    const VariableTree &pattern = *as<VariableTree>(t.tree->pattern);
    Cx there = cx;
    there.base = &u.tokens[pattern.base];
    Attributes attrs;
    u.type_trees.tagsOf(there, pattern.attributes(), attrs);
    if (attrs.visibility)
      own->attrs.visibility = attrs.visibility;
  }
  own->instance = createInstance(cx, &t, known);
  specialized(own->instance, own->attrs.own_visibility);
  own->tmpl = &t, own->name = t.name, own->scope = t.scope, own->access = t.access;
  own->is_static_member = classAround(t.scope) != nullptr;
  const bool is_internal = !own->is_static_member && g.specifiers && g.specifiers->storage == Storage::Static;
  // Not internal like other constants.
  own->linkage = Linkage::External;
  own->linkage = is_internal || Classes::isInternalScope(t.scope) || !hasExternalName(*own) ? Linkage::Internal
                                                                                            : Linkage::External;
  own->is_linkonce = own->is_inline && own->linkage == Linkage::External;
  t.instances[{known}] = own;
  return own;
}

void Templates::noteExplicitInstantiation(Entity &e, bool is_extern, uint8_t visibility) {
  if (e.instance && e.instance->is_explicit_specialization)
    return;
  if (!e.instance)
    e.instance = u.arena.create<Instance>();
  auto &i = const_cast<Instance &>(*e.instance);
  if (visibility)
    e.attrs.visibility = e.attrs.own_visibility = visibility, i.has_visibility = true;
  i.is_explicit_instantiation = true;
  i.is_extern = is_extern;
  if (!is_extern) {
    // A variable has its definition even if nothing here uses it.
    e.is_used |= e.kind == DeclKind::Variable;
    u.client.first_uses.push_back(&e);
  }
}

void Templates::noteOtherFile(Entity &e) {
  if (e.instance)
    return;
  const Class *c = classAround(e.scope);
  while (c && !c->function && !c->is_lambda && !c->instance && !c->is_not_instantiated)
    c = classAround(c->scope);
  // What is implicit or defaulted in the class is made where it is needed.
  const auto *f = e.kind == DeclKind::Function ? as<Fn>(&e) : nullptr;
  const bool is_excluded = f ? f->attrs.is_not_instantiated || !f->tree || (f->is_defaulted && !f->is_defaulted_later)
                             : as<Var>(e).attrs.is_not_instantiated;
  if (c && c->instance && c->instance->is_extern && !c->is_not_instantiated && !is_excluded)
    noteExplicitInstantiation(e, /*is_extern=*/true);
}

// All members that have a definition here, not behind the instantiation, also of classes in it.
bool Templates::instantiateMembers(Class &c) {
  if (c.is_dynamic)
    u.client.defineVirtualTable(c);
  if (!u.decls.checkInstance(c))
    return false;
  ClassTree &tree = *(c.tree->definition ? c.tree->definition : c.tree);
  u.readMembers(tree);
  SmallVector<Decl *> members;
  for (DeclTree *m : tree.members)
    if (m->symbol && (m->kind == DeclTreeKind::Function || m->kind == DeclTreeKind::Variable ||
                      (m->kind == DeclTreeKind::Class && as<ClassTree>(m)->definition)))
      if (Decl *d = u.lookup.memberAt(c, *m->symbol); d && std::ranges::find(members, d) == members.end())
        members.push_back(d);
  for (DeclTree *m : tree.members) {
    if (!m->symbol || !((m->kind == DeclTreeKind::Enum && as<EnumTree>(m)->is_scoped) ||
                        (m->kind == DeclTreeKind::Template && !as<TemplateTree>(m)->is_specialization)))
      continue;
    Decl *const d = u.lookup.memberAt(c, *m->symbol);
    const bool is_valid = !d                              ? true
                          : d->kind == DeclKind::Enum     ? u.decls.complete(as<EnumDecl>(*d))
                          : d->kind == DeclKind::Template ? u.decls.typed(as<Tmpl>(*d))
                                                          : true;
    if (!is_valid && u.hasErrors())
      return false;
  }
  for (Decl *d : members) {
    if (d->kind == DeclKind::Function) {
      auto &f = as<Fn>(*d);
      if (!u.decls.typed(f))
        return false;
      // Nothing has to name a member that has its definition outside of the class.
      u.readDefinitions(f.tree);
      // One that is defaulted in the class is made where something uses it.
      if (!f.is_deleted && (!f.is_defaulted || f.is_defaulted_later) && !f.attrs.is_not_instantiated &&
          definitionOf(f).tree && u.deduction.satisfiesConstraints(f))
        u.setRequest(f.request, c.request.loc), noteExplicitInstantiation(f, /*is_extern=*/false);
    } else if (d->kind == DeclKind::Variable) {
      auto &v = as<Var>(*d);
      u.readDefinitions(v.tree);
      if (!v.attrs.is_not_instantiated && (v.is_inline || (v.tree->definition && v.tree->definition != v.tree)))
        noteExplicitInstantiation(v, /*is_extern=*/false);
    } else if (d->kind == DeclKind::Record && d != &c) {
      auto &inner = as<Class>(*d);
      if (!(inner.instance && inner.instance->is_explicit_specialization) && u.decls.complete(inner) &&
          !inner.is_not_instantiated && !instantiateMembers(inner))
        return false;
    }
  }
  return true;
}

// Whether one more declaration can instantiate `i`.
bool Templates::checkAgain(const Cx &cx, const Instance *i, const std::string &name, bool is_extern, SourceLoc loc) {
  if (!i || i->is_explicit_specialization || !i->is_explicit_instantiation || i->is_extern)
    return true;
  return cx.failTo(loc, is_extern ? "explicit instantiation declaration (with 'extern') follows explicit instantiation "
                                    "definition (without 'extern')"
                                  : "duplicate explicit instantiation of '" + name + "'");
}

uint8_t Templates::visibilityIn(const Cx &cx, const DeclTree &d) {
  Attributes attrs;
  u.type_trees.tagsOf(cx, d.attributes(), attrs);
  return attrs.visibility;
}

void Templates::setVisibility(Class &c, const Attributes &attrs, bool is_explicit) {
  if (!attrs.visibility && !attrs.type_visibility)
    return;
  c.visibility = attrs.visibilitiesIn(c.visibility);
  c.member_limits = c.visibility_limits = 0;
  if (is_explicit) {
    auto &i = const_cast<Instance &>(*c.instance);
    i.has_type_visibility = true;
    i.has_visibility |= attrs.visibility != 0;
  }
}

bool Templates::instantiate(const Cx &outer, InstantiationTree &tree) {
  // The names of what is instantiated can be private.
  Cx cx = outer;
  cx.ignores_access = cx.ignores_base_access = true;
  const SourceLoc loc = cx.loc(tree.extent);
  if (tree.class_name) {
    const QualType type = u.type_trees.ofName(cx, *tree.class_name);
    if (!type)
      return false;
    if (!type->isRecord())
      return cx.failTo(loc, "explicit instantiation of something that is no class made from a template");
    Class &c = as<Class>(*type->record);
    if (!c.instance)
      c.instance = createInstance(cx, nullptr, {});
    auto &i = const_cast<Instance &>(*c.instance);
    if (i.is_explicit_specialization)
      return true;
    if (!checkAgain(cx, &i, std::string(c.name->name) + (i.from ? print(i.args) : ""), tree.is_extern, loc))
      return false;
    // That of a second declaration does not count.
    if (!i.is_explicit_instantiation) {
      Attributes attrs;
      u.type_trees.tagsOf(cx, tree.attributes(), attrs);
      setVisibility(c, attrs, /*is_explicit=*/true);
    }
    i.is_explicit_instantiation = true;
    i.is_extern = tree.is_extern;
    // What is read late can be in the middle of a class that this one needs.
    if (i.is_extern && u.num_readers)
      return true;
    const Record *const of = i.from ? nullptr : classAround(c.scope);
    u.setRequest(c.request, loc);
    if (!u.decls.complete(c))
      return cx.failed() ? false
             : of ? cx.failTo(cx.base[tree.extent.first].loc, "explicit instantiation of undefined member class '" +
                                                                  std::string(c.name->name) + "' of class template '" +
                                                                  u.print(of->type) + "'")
                  : cx.failTo(loc, "explicit instantiation of undefined template '" + u.print(type) + "'");
    return i.is_extern || instantiateMembers(c);
  }
  DeclTree *d = tree.decl;
  const NameTree *name =
      d->kind == DeclTreeKind::Function ? as<FunctionTree>(d)->qualified() : as<VariableTree>(d)->qualified();
  if (d->kind == DeclTreeKind::Function) {
    const Env *env = cx.env;
    DeclScope *scope = &u.global_names;
    if (!enterOwner(cx, *as<FunctionTree>(d), env, scope))
      return false;
    auto *own = as<Fn>(u.decls.create(cx, *d, env, scope));
    if (own)
      own->ignores_access = true;
    if (!own || !u.decls.typed(*own))
      return false;
    Symbol *symbol = nullptr;
    if (!name && d->scope)
      for (Scope *s = d->scope; s && !symbol; s = s->parent)
        symbol = s->find(d->name);
    Fn *f = findSpecialized(cx, name, symbol, *own, loc);
    if (!f)
      return cx.failed() ? false
                         : cx.followTo(loc,
                                       "explicit instantiation of '" + std::string(d->name->name) +
                                           "' does not refer to a function template, variable template, member "
                                           "function, member class, or static data member",
                                       {d->name});
    // Local arguments do not matter; clang does not see the attribute of a function template.
    const bool is_internal = f->parent ? f->attrs.is_internal && !(f->instance && f->instance->from) : f->tree->is_static;
    if (tree.is_extern && is_internal && !u.diags.sources.isSystem(loc))
      return cx.failTo(loc,
                       "explicit instantiation declaration of '" + u.operators.nameOf(*f) + "' with internal linkage");
    if (!checkAgain(cx, f->instance, nameOf(u, *f), tree.is_extern, loc))
      return false;
    // template <class T> struct S { T &r; S &operator=(const S &) = default; }; can be instantiated although it is
    // deleted. The complete class tells.
    if (f->parent && f->is_defaulted && !f->is_defaulted_later) {
      if (!u.decls.complete(as<Class>(*f->parent)))
        return false;
      if (u.classes.isDefaultedComparison(*f)) {
        u.classes.checkDefaultedComparison(cx, *f, f->loc);
        if (cx.failed())
          return false;
        u.classes.comparesMembers(*f);
      }
    }
    if (!f->is_deleted)
      noteExplicitInstantiation(*f, tree.is_extern, visibilityIn(cx, *d));
    if (!f->is_deleted && !tree.is_extern)
      u.setRequest(f->request, loc), u.instantiated.push({f, loc});
    return true;
  }
  Lookup::Found found;
  Var *v = nullptr;
  if (name && u.lookup.find(cx, *name, found) && !found.empty()) {
    Decl *first = targetOf(found[0]);
    ArgList args;
    if (first->kind == DeclKind::Variable)
      v = as<Var>(first);
    else if (first->kind == DeclKind::Template && as<Tmpl>(first)->template_kind == Template::Variable &&
             argsOf(cx, name->args(), args, as<Tmpl>(first)))
      v = variableOf(cx, as<Tmpl>(*first), args, loc);
  }
  if (!v)
    return cx.failed() ? false
                       : cx.failTo(loc, "explicit instantiation of something that is no variable of a template");
  // Its linkage and its instance are needed below, and nothing may have asked for them.
  if (!u.decls.typed(*v))
    return false;
  if (const auto &t = *as<VariableTree>(d); t.type) {
    QualType type = u.type_trees.of(cx, *t.type);
    if (!type)
      return false;
    if (t.specifiers && t.specifiers->is_constexpr)
      type = u.types.qualified(type, QualType::Const);
    // The initializer tells what auto is.
    const bool is_known = !u.init.containsAuto(v->type) || (u.decls.initialize(*v) && !u.init.containsAuto(v->type));
    if (is_known && !u.init.containsAuto(type) && !type->is_dependent && !canRedeclare(u, v->type, type))
      return cx.failTo(loc, "type '" + u.print(type) + "' of explicit instantiation of '" + std::string(v->name->name) +
                                "' does not match expected type '" + u.print(v->type) + "'");
  }
  if (!checkAgain(cx, v->instance,
                  std::string(v->name->name) + (v->instance && v->instance->from ? print(v->instance->args) : ""),
                  tree.is_extern, loc))
    return false;
  noteExplicitInstantiation(*v, tree.is_extern, visibilityIn(cx, *d));
  if (!tree.is_extern)
    u.setRequest(v->request, loc), u.instantiated.push({v, loc});
  return true;
}

// False if there is no more to look for after an error.
bool Templates::checkInstantiated() {
  for (const auto &[e, loc] : u.instantiated) {
    const auto *f = e->kind == DeclKind::Function ? as<Fn>(e) : nullptr;
    const auto *v = f ? nullptr : as<Var>(e);
    if ((e->instance && e->instance->is_explicit_specialization) ||
        (f ? f->is_defined || f->is_defaulted || f->is_deleted || f->is_implicit || definitionOf(*f).tree
           : u.emission.hasDefinition(*v)))
      continue;
    const Record *const c = classAround(e->scope);
    const bool is_member = c && !(e->instance && e->instance->from);
    std::string name = "'" + (f ? u.operators.nameOf(*f) : std::string(v->name->name)) + "'";
    if (!f && !is_member)
      name = "'" + (c ? u.print(c->type) + "::" : "") + std::string(v->name->name) + print(v->instance->args) + "'";
    u.loud.report(loc, std::string("explicit instantiation of undefined ") +
                           (is_member ? f ? "member function " : "static data member "
                            : f       ? "function template "
                                      : "variable template ") +
                           name + (is_member ? " of class template '" + u.print(c->type) + "'" : ""));
    if (!u.loud.goOn())
      return false;
  }
  return true;
}
} // namespace lamvil::front
