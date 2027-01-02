//===- Declarations.cpp - Entities, and what is known of them -------------===//
#include "Front/References.h"
#include "Front/Unit.h"
#include "Front/Walk.h"

namespace lamvil::front {
//===----------------------------------------------------------------------===//
// Contexts
//===----------------------------------------------------------------------===//

// Of a declaration in an Env.
static Cx contextIn(Unit &u, const DeclTree &t, const Env *env, BodyState *state, Errors &errors) {
  Cx cx;
  cx.env = env, cx.state = state, cx.errors = &errors;
  cx.base = &u.tokens[t.base];
  cx.is_instance = t.is_templated;
  cx.ignores_access = std::ranges::any_of(
      t.attributes(), [](const AttributeTree &a) { return a.rule && a.rule->name == "unavailable"; });
  // "this" in a lambda is that of the function or class around it.
  const Class *lambda = nullptr;
  bool has_this = false;
  for (const Env *e = env; e; e = e->outer) {
    if (e->kind != Env::OfClass && e->kind != Env::OfFrame)
      continue;
    const Fn *f = e->kind == Env::OfFrame ? e->frame->function : nullptr;
    const Instance *i = f ? f->instance : e->kind == Env::OfClass ? e->cls->instance : nullptr;
    if (i && !cx.instance_depth)
      cx.instance_depth = i->depth;
    if (f && !cx.access_function)
      cx.access_function = f;
    if (e->kind == Env::OfClass && e->cls->is_lambda) {
      lambda = e->cls;
    } else if (f && !has_this && !(f->parent && f->parent->is_lambda)) {
      has_this = true;
      if (f->parent && !f->is_static_member && f->type)
        cx.this_type = u.types.pointerTo(f->parent->type.with(f->type->method_quals));
    } else if (e->kind == Env::OfClass && lambda && !has_this) {
      has_this = true;
      if (lambda->is_with_this)
        cx.this_type = u.types.pointerTo(e->cls->type);
    }
    if (e->kind == Env::OfClass && !cx.access_class)
      cx.access_class = e->cls;
    if (e->kind == Env::OfClass && cx.pack_index < 0)
      cx.pack_index = e->cls->pack_index;
  }
  return cx;
}

Cx Declarations::contextOf(const Fn &f, const FunctionTree *tree, const Env *env, Frame *frame, BodyState &s,
                           Errors &errors) {
  if (frame) {
    Env own{Env::OfFrame};
    own.outer = env, own.frame = frame, own.open = env ? env->open : 0;
    env = &u.envs.emplace_back(own);
  }
  // Implicit functions are where their class is.
  const ClassTree *const cls = f.parent ? as<Class>(f.parent)->tree : nullptr;
  Cx cx;
  if (tree)
    cx = contextIn(u, *tree, env, &s, errors);
  else if (cls)
    cx = contextIn(u, *cls, as<Class>(f.parent)->inner, &s, errors);
  cx.state = &s, cx.errors = &errors;
  if (f.instance)
    cx.instance_depth = f.instance->depth;
  cx.is_instance |= f.instance != nullptr;
  cx.ignores_access = false, cx.access_class = f.parent, cx.access_function = &f;
  cx.is_immediate = f.is_consteval;
  cx.accepts_extensions = true;
  return cx;
}

Cx Declarations::contextOf(const Fn &f, BodyState &s, Errors &errors) {
  return contextOf(f, f.tree, f.env, f.frame, s, errors);
}

Cx Declarations::contextOf(const Class &c, BodyState &s, Errors &errors) {
  if (!c.tree) {
    Cx cx;
    cx.state = &s, cx.errors = &errors, cx.access_class = &c;
    return cx;
  }
  Cx cx = contextIn(u, c.tree->definition ? *c.tree->definition : *c.tree, c.inner, &s, errors);
  cx.ignores_access = false, cx.access_class = &c;
  cx.accepts_extensions = true;
  return cx;
}

static bool isOpen(const Env *env) { return env && env->open; }

// Returns the entries of Unit::unseen with the name, as a copy: comparing their signatures can complete a class, whose
// friend declarations add entries and invalidate the iterators.
static SmallVector<Decl *> unseenNamed(Unit &u, const Identifier *name) {
  SmallVector<Decl *> found;
  for (auto [it, last] = u.unseen.equal_range(name); it != last; ++it)
    found.push_back(it->second);
  return found;
}

static Frame *createFrame(Unit &u, const FunctionTree &t, Fn *f) {
  return u.arena.create<Frame>(Frame{&t, f, u.arena.array<Decl *>(t.num_slots)});
}

//===----------------------------------------------------------------------===//
// Entities
//===----------------------------------------------------------------------===//

// The type of a member class or enumeration of an open class.
static QualType openMember(Unit &u, const Decl &d, const Class &outer, Identifier *name, uint32_t local_number) {
  const QualType t =
      u.types.dependentName(outer.type, name ? name : u.lookup.special("{unnamed}" + std::to_string(local_number)), {});
  bool is_partial = false;
  for (const Class *c = &outer; c; c = c->scope ? Templates::classAround(c->scope) : nullptr)
    is_partial |= c->tmpl && c->tmpl->primary;
  if (!is_partial)
    t->member = &d;
  return t;
}

static Class *createClass(Unit &u, const Cx &cx, ClassTree &t, const Env *env, DeclScope *scope) {
  auto *c = u.create<Class>(DeclKind::Record, cx.loc(t.extent), t.name, {});
  c->is_union = t.key == Tok::Union, c->is_class_keyword = t.key == Tok::Class;
  c->members.kind = DeclScope::Class, c->members.owner = c;
  if (scope) {
    c->scope = c->members.parent = scope;
    if (Class *outer = Templates::classAround(scope)) {
      c->is_local = outer->is_local, c->linkage = outer->linkage;
      if (Classes::isInTemplate(*outer))
        c->member_of = c;
      if (!t.name && !t.is_lambda)
        c->local_number = outer->num_unnamed++;
    } else {
      c->visibility = t.visibility;
      if (Classes::isInternalScope(scope))
        c->linkage = Linkage::Internal;
      if (!t.name && !t.is_lambda)
        c->local_number = u.num_unnamed++;
    }
  } else {
    const Fn *f = cx.state ? cx.function() : nullptr;
    c->is_local = true, c->function = f;
    // Its members can name constants of the function.
    if (f) {
      cx.function()->keeps_body = true;
      // A local class or closure type can be in the name of another entity, as a template argument or a parameter type.
      // That name has the clauses of this function, but lowering only prepares the functions around the named entity.
      u.encoding.constraintsOf(*f);
    }
    c->members.parent = !f ? &u.global_names : f->parent ? &f->parent->members : f->scope;
    if (!t.is_lambda)
      c->local_number = u.emission.nextLocalNumber(f, t.name ? t.name : u.lookup.special("{unnamed}"));
    c->linkage = f && f->linkage == Linkage::External && (f->is_inline || f->is_linkonce) ? Linkage::External
                                                                                          : Linkage::Internal;
  }
  // The tree of a local class does not outlive the function.
  if (u.unit.written && !u.options.lang.isCXX() && !c->is_local)
    u.described.push(c);
  c->is_open = isOpen(env);
  const Class *const outer = scope ? Templates::classAround(scope) : nullptr;
  if (c->is_open && outer && outer->is_open && !t.is_lambda)
    c->type = openMember(u, *c, *outer, t.name, c->local_number);
  else
    c->type = u.types.record(c);
  u.templates.setTree(*c, t, env);
  Attributes attrs;
  u.type_trees.tagsOf(cx, t.attributes(), attrs);
  u.operators.noteUnavailable(*c, attrs);
  c->abi_tags = attrs.abi_tags;
  c->visibility = attrs.visibilitiesIn(c->visibility);
  if (attrs.is_internal)
    c->linkage = Linkage::Internal;
  return c;
}

static EnumDecl *createEnum(Unit &u, const Cx &cx, EnumTree &t, const Env *env, DeclScope *scope) {
  auto *e = u.create<EnumDecl>(DeclKind::Enum, cx.loc(t.extent), t.name, {});
  e->tree = &t, e->env = env;
  e->is_scoped = t.is_scoped;
  e->members.kind = DeclScope::Enum, e->members.owner = e;
  Class *const outer = scope ? Templates::classAround(scope) : nullptr;
  Attributes attrs;
  u.type_trees.tagsOf(cx, t.attributes(), attrs);
  e->visibility = attrs.visibilitiesIn(outer ? Visibilities{} : t.visibility);
  if (scope) {
    e->scope = e->members.parent = scope;
    // A position and not a count: headers have many such enumerations, and how many are read must not change names.
    if (!t.name)
      e->local_number = outer ? outer->num_unnamed++ : t.base + t.extent.at;
  } else {
    const Fn *f = cx.state ? cx.function() : nullptr;
    e->function = f;
    // As for local classes.
    if (f)
      u.encoding.constraintsOf(*f);
    e->members.parent = !f ? &u.global_names : f->parent ? &f->parent->members : f->scope;
    e->local_number = u.emission.nextLocalNumber(f, t.name ? t.name : u.lookup.special("{unnamed}"));
  }
  if (isOpen(env) && outer && outer->is_open)
    e->type = openMember(u, *e, *outer, t.name, e->local_number);
  else
    e->type = u.types.enumeration(e);
  QualType fixed = t.is_scoped ? u.types.intType() : QualType();
  if (t.underlying) {
    Cx inside = cx;
    inside.instance_depth = std::max(cx.instance_depth, Templates::depthIn(scope));
    fixed = u.templates.checkDepth(inside, e->loc) ? u.type_trees.of(inside, *t.underlying) : QualType();
    // Without qualifiers and the alignment of a typedef.
    if (fixed)
      fixed = QualType(fixed->canonical);
    if (const std::string message = u.decls.underlyingError(fixed, fixed); !message.empty())
      cx.fail(cx.base[t.underlying->extent.first].loc, message), fixed = {};
    // Behind an error it goes on, like clang.
    if (!fixed && !u.hasErrors())
      return nullptr;
    if (!fixed)
      fixed = u.types.intType();
  }
  e->underlying = fixed ? fixed : u.types.get(TypeKind::UInt);
  e->is_complete = e->is_fixed = bool(fixed);
  if (!t.attributes().empty()) {
    Attributes attrs;
    u.type_trees.tagsOf(cx, t.attributes(), attrs);
    u.operators.noteUnavailable(*e, attrs);
  }
  return e;
}

// With its type: whoever finds a field needs that.
static FieldDecl *createField(Unit &u, const Cx &outer, VariableTree &t, const Env *env) {
  Scratch scratch;
  Cx cx = contextIn(u, t, env, &scratch.state, *outer.errors);
  cx.instance_depth = std::max(cx.instance_depth, outer.instance_depth);
  const SourceLoc loc = cx.loc(t.extent);
  auto fail = [&](std::string message) { return cx.fail(loc, std::move(message)), nullptr; };
  if (!u.templates.checkDepth(cx, loc))
    return nullptr;
  Attributes attrs;
  u.type_trees.attributesOf(cx, t.attributes(), attrs);
  u.type_trees.checkPlaces(cx, t.attributes(), t.bit_width ? AttributePlaces::OnBitField : AttributePlaces::OnField);
  QualType type = u.type_trees.of(cx, *t.type);
  if (type)
    type = u.type_trees.applyAttributes(cx, type, attrs, loc);
  if (!type || cx.failed())
    return nullptr;
  if (t.specifiers && t.specifiers->is_constexpr)
    return fail("non-static data member cannot be constexpr; did you intend to make it " +
                std::string(t.style != InitStyle::None ? "static?" : "const?"));
  if (type->isFunction())
    return fail("data member instantiated with function type '" + u.print(type) + "'");
  if (type->isVoid())
    return fail("field has incomplete type 'void'");
  if (isVariablyModified(type->isReference() ? type.element() : type))
    return fail("fields must have a constant size: 'variable length array in structure' extension will never be "
                "supported");
  if (const bool is_class = Nodes::isTemplateName(type);
      is_class || (u.init.containsAuto(type) && !type->is_dependent)) {
    cx.fail(cx.locOfType(*t.type), (is_class ? "use of class template '" + std::string(type->decl->name->name) +
                                                   "' requires template arguments; argument deduction"
                                             : std::string("'auto'")) +
                                       " not allowed in non-static struct member");
    return nullptr;
  }
  if (t.specifiers && t.specifiers->is_mutable && (type->isReference() || type.isConst()))
    return fail(type->isReference() ? "'mutable' cannot be applied to references"
                                    : "'mutable' and 'const' cannot be mixed");
  if (!u.type_trees.checkAlignas(cx, attrs, type))
    return nullptr;
  auto *f = u.create<FieldDecl>(DeclKind::Field, loc, t.name, type);
  f->tree = &t;
  if (u.unit.written)
    u.type_trees.noteWritten(cx, *f, *t.type, type);
  u.operators.noteUnavailable(*f, attrs);
  f->align = attrs.align, f->is_packed = attrs.packed, f->is_no_unique_address = attrs.no_unique_address;
  f->counted_by = attrs.counted_by, f->counted_by_or_null = attrs.counted_by_or_null;
  f->is_mutable = t.specifiers && t.specifiers->is_mutable;
  f->is_anonymous = !t.name && !t.bit_width && type->isRecord();
  if (t.bit_width && !Expressions::isDependent(cx, t.bit_width->mask)) {
    const std::string what = t.name ? "bit-field '" + std::string(t.name->name) + "'" : "anonymous bit-field";
    __int128 width = 0;
    if (!u.exprs.constant(cx, *t.bit_width, width, "the width of a bit-field", /*may_fold=*/true))
      return nullptr;
    if (!type->isInteger() && !type->is_dependent)
      return fail(what + " has non-integral type '" + u.print(type) + "'");
    if (width < 0)
      return fail(what + " has negative width (" + std::to_string(int64_t(width)) + ")");
    if (!width && t.name)
      return fail("named " + what + " has zero width");
    if (width > UINT32_MAX)
      return fail(what + " is too wide");
    f->is_bit_field = true, f->bit_width = width;
  }
  return f;
}

static Fn *createFunction(Unit &u, const Cx &cx, FunctionTree &t, const Env *env, DeclScope *scope) {
  Fn *f = u.create<Fn>(DeclKind::Function, cx.loc(t.extent), t.name, {});
  f->tree = &t, f->env = env, f->scope = scope;
  f->first_loc = f->loc;
  f->function_kind = t.function_kind, f->op = t.op, f->is_array_operator = t.is_array_operator;
  f->has_inline_keyword = t.specifiers && t.specifiers->is_inline;
  if (Class *c = t.is_guide ? nullptr : Templates::classAround(scope)) {
    f->parent = c;
    f->linkage = c->linkage;
    f->is_static_member = t.isStaticMember();
    return f;
  }
  const bool is_extern_c = t.specifiers && t.specifiers->is_extern_c && !t.is_overloadable;
  const bool is_internal = t.is_static || (Classes::isInternalScope(scope) && !is_extern_c);
  f->linkage = is_internal ? Linkage::Internal : Linkage::External;
  f->attrs.visibility = is_internal ? 0 : t.visibility.symbols;
  f->is_extern_c = is_extern_c && !is_internal;
  f->is_main = u.options.hosted && scope == &u.global_names && t.name && t.name->name == "main";
  return f;
}

static Var *createVariable(Unit &u, const Cx &cx, VariableTree &t, const Env *env, DeclScope *scope) {
  Var *v = u.create<Var>(DeclKind::Variable, cx.loc(t.extent), t.name, {});
  v->tree = &t, v->env = env, v->scope = scope;
  v->storage = t.specifiers ? t.specifiers->storage : Storage::None;
  v->is_static_member = Templates::classAround(scope) != nullptr;
  return v;
}

bool Declarations::sameParams(QualType a, QualType b, bool skips_a, bool skips_b) {
  return a->is_variadic == b->is_variadic &&
         std::ranges::equal(a->params.subspan(skips_a), b->params.subspan(skips_b),
                            [](QualType p, QualType q) { return p->canonical == q->canonical; });
}

Decl *Declarations::createExternalC(const Cx &cx, DeclTree &t) {
  const DeclKind kind = t.kind == DeclTreeKind::Function ? DeclKind::Function : DeclKind::Variable;
  const std::string name(t.name->name);
  Decl *known = nullptr;
  if (Symbol *s = u.global.find(t.name))
    known = u.lookup.entityOf(cx, *s);
  else if (auto it = u.unseen.find(t.name); it != u.unseen.end())
    known = it->second;
  if (known && known->kind != kind)
    return cx.fail(cx.loc(t.extent), "redefinition of '" + name + "' as different kind of symbol"), nullptr;
  if (known && kind == DeclKind::Function) {
    auto &f = as<Fn>(*known);
    const auto &tree = *as<FunctionTree>(&t);
    if (!typed(f) || !update(f))
      return nullptr;
    const QualType before = f.type;
    if (!mergeType(f, tree, cx.env, u.loud))
      return nullptr;
    // Outside of the block it has no other type, which matters if the parameters are only known here.
    if (f.frame && f.tree->definition)
      f.type = before;
    const FunctionTree *const last = f.merged;
    const bool is_valid = merge(f, tree, f.env, u.loud);
    f.merged = last;
    return is_valid ? &f : nullptr;
  }
  if (known) {
    auto &v = as<Var>(*known);
    const auto &tree = *as<VariableTree>(&t);
    if (!typed(v) || !update(v))
      return nullptr;
    const QualType before = v.type;
    if (!mergeType(v, tree, cx.env, u.loud))
      return nullptr;
    if (v.type != before && v.type->isArray())
      cx.state->outside_bounds.push_back({&v, before}), u.inner_types[&v] = v.type;
    const VariableTree *const last = v.merged;
    const bool is_valid = merge(v, tree, u.loud);
    v.merged = last;
    return is_valid ? &v : nullptr;
  }
  Entity *made;
  if (kind == DeclKind::Function) {
    Fn *f = createFunction(u, cx, *as<FunctionTree>(&t), cx.env, &u.global_names);
    if (!typed(*f))
      return nullptr;
    made = f;
  } else {
    Var *v = createVariable(u, cx, *as<VariableTree>(&t), cx.env, &u.global_names);
    if (!typed(*v))
      return nullptr;
    if (v->type->isArray() && !v->type->is_unbounded)
      cx.state->outside_bounds.push_back({v, u.types.unboundedArrayOf(v->type.element())}), u.inner_types[v] = v->type;
    made = v;
  }
  made->is_hidden = true;
  made->order = u.num_orders;
  u.unseen.emplace(t.name, made);
  return made;
}

static bool checkStatic(const Cx &cx, const Entity &e, bool is_static, SourceLoc loc) {
  return !is_static || e.linkage == Linkage::Internal ||
         cx.failTo(loc, "static declaration of '" + std::string(e.name->name) + "' follows non-static declaration");
}

// [dcl.stc]/1: thread_local has to be in all declarations of a variable or in none.
bool Declarations::checkThread(const Cx &cx, const Variable &v, bool is_thread, SourceLoc loc) {
  const bool was_thread = v.tls != TLSKind::None;
  return is_thread == was_thread ||
         cx.failTo(loc, std::string(is_thread ? "thread-local" : "non-thread-local") + " declaration of '" +
                            std::string(v.name->name) + "' follows " +
                            (was_thread ? "thread-local" : "non-thread-local") + " declaration");
}

// The block sees the array type of its own declaration `made` of `v`, which can be the same.
static bool mergeInBlock(Unit &u, const Cx &cx, Var &v, const Var &made) {
  if (u.init.containsAuto(v.type) || v.type->is_dependent || made.type->is_dependent)
    return true;
  const QualType known = v.block_type() ? v.block_type() : v.type;
  const QualType composite = u.types.composite(known, made.type);
  if (!composite || !u.overloading.isSame(elementOf(known), elementOf(made.type)))
    return cx.failTo(made.loc, "redeclaration of '" + std::string(made.name->name) + "' with a different type: '" +
                                   u.print(made.type) + "' vs '" + u.print(known) + "'");
  if (!u.decls.checkThread(cx, v, made.tls != TLSKind::None, made.loc))
    return false;
  if (!made.type->isArray() || made.type->is_unbounded)
    return true;
  v.ownRare(u.arena).block_type = composite;
  cx.state->outside_bounds.push_back({&v, &v == &made ? u.types.unboundedArrayOf(v.type.element()) : v.type});
  v.type = composite;
  return true;
}

// What a block declares belongs to the namespace around it.
Decl *Declarations::createExternal(const Cx &cx, DeclTree &t) {
  const Scope *s = t.scope;
  while (s->kind != Scope::Namespace)
    s = s->parent;
  DeclScope *const scope = u.lookup.scopeOf(s);
  Entity *made;
  if (t.kind == DeclTreeKind::Function) {
    Fn *f = createFunction(u, cx, *as<FunctionTree>(&t), cx.env, scope);
    if (!typed(*f))
      return nullptr;
    made = f;
  } else {
    Var *v = createVariable(u, cx, *as<VariableTree>(&t), cx.env, scope);
    if (!typed(*v))
      return nullptr;
    made = v;
  }
  auto is_same = [&](const Decl &d) {
    return d.kind == made->kind && d.scope == scope && d.type &&
           (d.kind == DeclKind::Variable || sameParams(d.type, made->type));
  };
  Lookup::Found found;
  if (Symbol *newest = s->find(t.name))
    u.lookup.add(cx, newest, nullptr, found, /*with_hidden=*/true);
  auto merged = [&](Decl *d) -> Decl * {
    if (d->kind == DeclKind::Variable)
      return mergeInBlock(u, cx, as<Var>(*d), as<Var>(*made)) ? d : nullptr;
    auto &f = as<Fn>(*made);
    if (d == &f)
      return d;
    if (!checkSameResult(cx, *d, f) || !checkConvention(cx, as<Fn>(*d), f.type->convention, f.loc) ||
        !checkExceptions(as<Fn>(*d), f, *cx.errors) || !checkConstexpr(cx, as<Fn>(*d), *f.tree))
      return nullptr;
    // The declaration in front of it in the block.
    for (const Symbol *s = t.symbol ? t.symbol->prev : nullptr; s && !f.primary(); s = s->prev)
      if (const Decl *o = s->kind == SymbolKind::Function ? u.lookup.entityOf(cx, const_cast<Symbol &>(*s)) : nullptr;
          o && o->kind == DeclKind::Function && &as<Fn>(o)->entity() == d)
        f.ownRare(u.arena).primary = as<Fn>(o);
    if (f.primary())
      f.num_required = std::min(f.num_required, f.primary()->num_required);
    if (f.num_required == f.type->params.size())
      return d;
    f.is_in_block = true;
    if (!f.primary())
      f.ownRare(u.arena).primary = as<Fn>(d);
    return &f;
  };
  for (Decl *d : found) {
    d = targetOf(d);
    if ((d->kind == DeclKind::Function && typed(as<Fn>(*d)) && is_same(*d)) ||
        (d->kind == DeclKind::Variable && typed(as<Var>(*d)) && is_same(*d)))
      return merged(d);
  }
  for (Decl *d : unseenNamed(u, t.name))
    if (is_same(*d))
      return merged(d);
  if (auto it = u.block_externals.find(t.name); it != u.block_externals.end() && is_same(*it->second))
    return it->second;
  if (!merged(made))
    return nullptr;
  made->is_hidden = true;
  made->order = u.num_orders;
  u.unseen.emplace(t.name, made);
  return made;
}

// The function or variable of a namespace, if a block or a friend declaration in a template has declared it before.
Decl *Declarations::findUnseen(Decl &e) {
  if (!e.scope || e.scope->kind != DeclScope::Namespace || (e.kind != DeclKind::Template && as<Entity>(e).instance))
    return nullptr;
  for (Decl *d : unseenNamed(u, e.name)) {
    Decl &o = *d;
    if (o.kind != e.kind || o.scope != e.scope)
      continue;
    if (e.kind == DeclKind::Template) {
      if (isSame(as<Tmpl>(o), as<Tmpl>(e)))
        return &o;
      continue;
    }
    if (e.kind == DeclKind::Variable)
      return &o;
    if (isSame(as<Fn>(o), as<Fn>(e)))
      return &o;
  }
  return nullptr;
}

Decl *Declarations::create(const Cx &cx, DeclTree &t, const Env *env, DeclScope *scope) {
  switch (t.kind) {
  case DeclTreeKind::Class:
    return createClass(u, cx, *as<ClassTree>(&t), env, scope);
  case DeclTreeKind::Enum:
    return createEnum(u, cx, *as<EnumTree>(&t), env, scope);
  case DeclTreeKind::Field:
    return createField(u, cx, *as<VariableTree>(&t), env);
  case DeclTreeKind::Variable:
  case DeclTreeKind::Function: {
    if (!scope)
      return u.options.lang.isCXX() ? createExternal(cx, t) : createExternalC(cx, t);
    Entity *e;
    if (t.kind == DeclTreeKind::Function)
      e = createFunction(u, cx, *as<FunctionTree>(&t), env, scope);
    else
      e = createVariable(u, cx, *as<VariableTree>(&t), env, scope);
    if (t.is_templated || !u.unseen.contains(t.name))
      return e;
    if (!u.options.lang.isCXX()) {
      // A block has declared it before.
      Decl &known = *u.unseen.find(t.name)->second;
      if (known.kind != e->kind) {
        u.loud.report(e->loc, "redefinition of '" + std::string(t.name->name) + "' as different kind of symbol");
        return e;
      }
      if (known.kind == DeclKind::Function) {
        auto &f = as<Fn>(known);
        f.tree = as<FunctionTree>(&t), f.env = env, f.merged = nullptr;
        return mergeType(f, *f.tree, env, u.loud) && update(f) ? &f : nullptr;
      }
      auto &v = as<Var>(known);
      v.tree = as<VariableTree>(&t), v.env = env, v.merged = nullptr;
      return mergeType(v, *v.tree, env, u.loud) && update(v) ? &v : nullptr;
    }
    auto *const known = as<Entity>(findUnseen(*e));
    if (!known) {
      // int f() { int v(); return v(); }   int v;
      const auto [first, last] = u.unseen.equal_range(t.name);
      const bool is_variable = e->kind == DeclKind::Variable;
      if (std::any_of(first, last, [&](const auto &o) {
            return o.second->scope == scope && (o.second->kind == DeclKind::Variable) != is_variable;
          }))
        u.loud.report(e->loc, "redefinition of '" + std::string(t.name->name) + "' as different kind of symbol");
      return e;
    }
    if (known->kind == DeclKind::Function) {
      const auto &old = as<Fn>(*known), &own = as<Fn>(*e);
      Scratch scratch;
      const Cx in = contextOf(own, scratch.state, u.loud);
      if (!checkSameResult(in, old, own) || !checkStatic(in, old, own.tree->is_static, own.loc) ||
          !checkExceptions(in, old, *own.tree))
        return e;
    } else if (!checkStatic(cx, *known, as<VariableTree>(&t)->specifiers->storage == Storage::Static, e->loc)) {
      return e;
    }
    // The declaration that was not seen is one more of this.
    if (known->kind == DeclKind::Function) {
      auto &f = as<Fn>(*known);
      if (f.is_defined)
        return known;
      f.tree = as<FunctionTree>(&t), f.env = env, f.merged = nullptr;
      f.frame = as<Fn>(e)->frame, f.params = as<Fn>(e)->params;
      f.has_no_variables = as<Fn>(e)->has_no_variables;
      if (f.frame)
        f.frame->function = &f;
      update(f);
    } else {
      auto &v = as<Var>(*known);
      v.tree = as<VariableTree>(&t), v.env = env, v.merged = nullptr;
      update(v);
    }
    return known;
  }
  case DeclTreeKind::Typedef: {
    auto *a = u.create<Alias>(DeclKind::Typedef, cx.loc(t.extent), t.name, {});
    a->tree = as<TypedefTree>(&t), a->env = env;
    return a;
  }
  case DeclTreeKind::Template: {
    Tmpl &made = u.templates.templateFor(cx, *as<TemplateTree>(&t), env, scope);
    if (t.is_templated || !scope || scope->kind != DeclScope::Namespace || !u.unseen.contains(made.name) ||
        made.template_kind != Template::Function)
      return &made;
    // A friend of an instance is this one.
    auto *const known = as<Tmpl>(findUnseen(made));
    if (!known)
      return &made;
    checkExceptions(as<Fn>(*made.function), as<Fn>(*known->function), u.loud);
    if (u.templates.definitionOf(*known)) {
      made.tree = known->tree, made.env = known->env;
      u.friend_definitions.emplace(known, &made);
    }
    u.templates.replaceTree(*known, *as<TemplateTree>(&t));
    return known;
  }
  default:
    return nullptr;
  }
}

//===----------------------------------------------------------------------===//
// Merging declarations
//===----------------------------------------------------------------------===//

// The tags are a part of the name, and all declarations have to agree on it.
static bool checkTags(const Cx &cx, std::span<const std::string_view> known, std::span<const std::string_view> later,
                      SourceLoc loc) {
  for (const std::string_view tag : later)
    if (std::ranges::find(known, tag) == known.end())
      return cx.failTo(loc, known.empty() ? "cannot add 'abi_tag' attribute in a redeclaration"
                                          : "'abi_tag' " + std::string(tag) + " missing in original declaration");
  return true;
}

// `is_again`: `to` was declared before.
static bool mergeAttributes(Unit &u, const Cx &cx, Entity &to, const Attributes &a, AttributeTrees trees, SourceLoc loc,
                            bool is_again) {
  to.attrs.weak |= to.is_extern_c && u.options.lang.isCXX() && contains(u.weak_names, to.name);
  if (a.asm_name.empty())
    u.redefineName(to);
  if (trees.empty() && a.asm_name.empty())
    return true;
  if (!trees.empty()) {
    if (!u.type_trees.checkPlaces(cx, trees, placeOf(to)))
      return false;
    if (const std::string error = checkAttributesOf(to, a); !error.empty())
      return cx.failTo(loc, error);
    if (is_again && !checkTags(cx, to.attrs.rare->abi_tags, a.abi_tags, loc))
      return false;
    if (a.is_internal && to.linkage == Linkage::External) {
      if (is_again)
        return cx.failTo(loc, "'internal_linkage' attribute does not appear on the first declaration");
      to.linkage = Linkage::Internal;
    }
    if (!a.alias.empty() && to.is_defined && !(to.kind == DeclKind::Variable && as<Variable>(to).is_tentative))
      return cx.failTo(loc, "redefinition of '" + std::string(to.name->name) + "'");
    if (a.is_weakref) {
      const std::string name = "weakref declaration of '" + std::string(to.name->name) + "' must ";
      if (Templates::classAround(to.scope))
        return cx.failTo(loc, name + "be in a global context");
      if (to.linkage != Linkage::Internal)
        return cx.failTo(loc, "weakref declaration must have internal linkage");
      if (a.alias.empty())
        return cx.failTo(loc, name + "also have an alias attribute");
      to.attrs.weak = true;
    }
  }
  to.attrs.merge(a, u.arena);
  u.operators.noteUnavailable(to, a);
  return true;
}

bool Declarations::specializeAttributes(const Cx &cx, Entity &to, const Entity &own, AttributeTrees trees,
                                        SourceLoc loc) {
  if (!to.instance || !to.instance->is_explicit_specialization) {
    // Promises about the body of the template are none about this one.
    EntityAttributes &a = to.attrs;
    a.is_noreturn = a.is_const = a.is_pure = a.is_malloc = a.nothrow = false;
    a.always_inline = a.no_inline = false;
    a.own_visibility = 0;
  }
  Attributes attrs;
  u.type_trees.attributesOf(cx, trees, attrs);
  if (cx.failed() || !mergeAttributes(u, cx, to, attrs, trees, loc, /*is_again=*/true))
    return false;
  if (!to.attrs.visibility)
    to.attrs.visibility = own.attrs.visibility;
  return true;
}

QualType Declarations::typeInC(const Cx &cx, const FunctionTree &t, Frame &frame, std::vector<Variable *> &params) {
  std::vector<PackDecl *> packs;
  const QualType type = u.type_trees.ofFunction(cx, *t.type, frame, /*is_declaration=*/true, params, packs);
  if (!type)
    return {};
  Attributes attrs;
  u.type_trees.attributesOf(cx, t.attributes(), attrs);
  return u.type_trees.applyAttributes(cx, type.unqualified(), attrs, cx.loc(t.extent));
}

void Declarations::checkAsmName(const Cx &cx, const Entity &e, const Attributes &a, SourceLoc loc) {
  const std::string_view old = e.attrs.rare->asm_name;
  if (!a.asm_name.empty() && a.asm_name != old && (!old.empty() || e.is_used))
    cx.errors->note(loc, !old.empty()
                             ? "conflicting asm label"
                             : std::string("cannot apply asm label to ") +
                                   (e.kind == DeclKind::Variable ? "variable" : "function") + " after its first use");
}

// Whether the function computes the bound of an array that `t` has.
static bool hasBound(const TypeTree *t) {
  for (; t; t = t->element)
    if (t->kind == TypeTreeKind::Array && t->value && t->value->kind != ExprKind::Number)
      return true;
  return false;
}

// Whether an old-style definition with `params` agrees with a prototype. The arguments are promoted; as in clang, the
// prototype can also have the types that the definition gives.
static bool fitsPrototype(TypeTable &types, QualType prototype, std::span<Variable *const> params) {
  return std::ranges::equal(prototype->params, params, [&](QualType p, const Variable *v) {
    QualType own = v->type;
    if ((own->isBuiltinInteger() && widthOf(own) < 32 && types.areCompatible(p, types.intType())) ||
        (own->kind == TypeKind::Float && types.areCompatible(p, types.get(TypeKind::Double))))
      return true;
    // Without the qualifiers of what they point to.
    for (; p->isPointer() && own->isPointer(); p = p.element())
      own = own.element();
    return types.areCompatible(p, own);
  });
}

bool Declarations::mergeType(Fn &f, const FunctionTree &t, const Env *env, Errors &errors) {
  const Cx cx = contextIn(u, t, env, nullptr, errors);
  const SourceLoc loc = cx.loc(t.extent);
  const std::string name(f.name->name);
  std::vector<Variable *> params;
  Frame *const frame = createFrame(u, t, &f);
  QualType type = typeInC(cx, t, *frame, params);
  if (!type || errors.has_failed || !checkConvention(cx, f, type->convention, loc))
    return false;
  type = u.types.withConvention(type, f.type->convention);
  // Whether a union is a transparent one is known with its members.
  for (const QualType of : {f.type, type})
    for (const QualType p : of->params)
      if (p->isRecord())
        u.nodes.tryComplete(p);
  QualType composite = u.types.composite(f.type, type);
  // "float rintf(); float rintf() { }" does not have the parameters of the builtin function.
  if (t.is_definition && f.builtin && params.empty() && !f.tree->type->function->has_prototype)
    composite = type;
  const bool is_old_style = t.is_definition && !type->has_prototype,
             was_old_style = !f.type->has_prototype && !f.params.empty();
  // GNU: "int f(char); int f(c) char c; { }"
  if (!composite && is_old_style && f.type->has_prototype && u.types.areCompatible(f.type.element(), type.element()))
    composite = f.type;
  if (!composite || (is_old_style && composite->has_prototype && !fitsPrototype(u.types, composite, params)) ||
      (was_old_style && type->has_prototype && !fitsPrototype(u.types, type, f.params)))
    return cx.failTo(loc,
                     "conflicting types for '" + name + "': '" + u.print(type) + "' and '" + u.print(f.type) + "'");
  // GNU: a static function can replace an "extern inline" one.
  if (t.is_static && f.is_inline && !f.is_gnu_external && (u.options.gnu89_inline || f.attrs.gnu_inline))
    f.linkage = Linkage::Internal;
  if (!checkStatic(cx, f, t.is_static, loc))
    return false;
  // composite() keeps noreturn only if both have it; a function has it if one of its declarations does.
  f.type = f.type->is_noreturn || type->is_noreturn ? u.types.withNoReturn(composite) : composite;
  if (!t.is_definition)
    return true;
  f.params = u.arena.copy(std::span<Variable *const>(params));
  f.has_no_variables = false;
  f.frame = frame;
  return true;
}

bool Declarations::mergeType(Var &v, const VariableTree &t, const Env *env, Errors &errors) {
  Scratch scratch;
  const Cx cx = contextIn(u, t, env, &scratch.state, errors);
  const SourceLoc loc = cx.loc(t.extent);
  const std::string name(v.name->name);
  Attributes attrs;
  QualType type = u.type_trees.of(cx, *t.type);
  if (type)
    u.type_trees.attributesOf(cx, t.attributes(), attrs), type = u.type_trees.applyAttributes(cx, type, attrs, loc);
  if (!type || errors.has_failed)
    return false;
  const Specifiers &spec = *t.specifiers;
  if (spec.is_constexpr)
    type = u.types.qualified(type, QualType::Const);
  const QualType composite = u.types.composite(v.type, type);
  // The previous declaration can be in a block.
  const auto inner = u.inner_types.find(&v);
  const bool fits_inner = inner == u.inner_types.end() || u.types.composite(inner->second, type);
  if (!composite || !fits_inner)
    return cx.failTo(loc, (spec.storage != Storage::Extern ? "redefinition of '" : "redeclaration of '") + name +
                              "' with a different type: '" + u.print(type) + "' vs '" +
                              u.print(fits_inner ? v.type : inner->second) + "'");
  u.inner_types.erase(&v);
  if (!checkThread(cx, v, spec.is_thread, loc))
    return false;
  if (!checkStatic(cx, v, spec.storage == Storage::Static, loc))
    return false;
  if (spec.storage == Storage::None && v.linkage == Linkage::Internal)
    return cx.failTo(loc, "non-static declaration of '" + name + "' follows static declaration");
  v.type = composite;
  return true;
}

bool Declarations::parametersInC(const Cx &cx, Fn &f, const FunctionTree &t, Frame &frame) {
  f.is_old_style = !t.type->function->has_prototype && !t.params.empty();
  for (const ParamTree *p : t.params)
    for (const TypeTree *x = p->type; x && x->kind == TypeTreeKind::Array; x = x->element)
      if (x->is_star)
        return cx.failTo(cx.loc(x->extent), "variable length array must be bound in function definition");
  // The bounds of arrays are read when the function begins.
  if (f.frame && f.frame->tree == &t &&
      std::ranges::none_of(t.params, [](const ParamTree *p) { return hasBound(p->type); }) &&
      std::ranges::none_of(f.params, [](const Variable *p) { return isVariablyModified(p->type); })) {
    std::ranges::copy(f.frame->slots, frame.slots.begin());
    return true;
  }
  std::vector<Variable *> params;
  if (!typeInC(cx, t, frame, params))
    return false;
  f.params = u.arena.copy(std::span<Variable *const>(params));
  f.has_no_variables = false;
  return true;
}

// It is defined in the class, as a member or a friend.
static bool isInClass(const FunctionTree &t) {
  return t.specifiers && t.owner && !(t.qualified() && t.qualified()->isQualified()) && t.is_definition;
}

// The names and places of the definition count: a parameter without one is not stored.
void Declarations::nameParameters(Fn &f, const FunctionTree &t) {
  size_t at = 0, num_packs = 0;
  for (size_t i = 0; i != t.params.size(); ++i) {
    const ParamTree *const p = t.params[i];
    size_t count = 1;
    if (p->is_pack && num_packs < f.packs().size())
      count = f.packs()[num_packs++]->elements.size();
    // void f(const int a); void f(int a) { ++a; }
    const unsigned quals = qualsOf(*p), old_quals = i < f.tree->params.size() ? qualsOf(*f.tree->params[i]) : 0;
    for (; count-- && at < f.params.size(); ++at) {
      Variable &v = *f.params[at];
      v.name = p->name;
      v.loc = u.tokens[t.base + p->extent.at].loc;
      if (quals != old_quals)
        v.type = u.types.qualified(v.type.unqualified(), (v.type.quals() & ~old_quals) | quals);
    }
  }
}

void Declarations::makeParameters(Fn &f) {
  if (!f.has_no_variables)
    return;
  f.has_no_variables = false;
  if (!f.tree)
    return u.classes.createOther(f);
  const FunctionTree &t = *f.tree;
  const Cx cx = contextIn(u, t, f.env, nullptr, u.loud);
  const std::span<const QualType> types = f.type.raw()->params;
  SmallVector<Variable *> params;
  for (size_t i = 0; i != types.size(); ++i) {
    const ParamTree &p = *t.params[i];
    Var *const v = u.type_trees.parameter(cx, p, types[i].with(qualsOf(p)), i);
    v->function = &f;
    // The frame can be older than a symbol that only the body needs.
    if (p.symbol && f.frame && f.frame->tree == &t && p.symbol->slot < f.frame->slots.size())
      f.frame->slots[p.symbol->slot] = v;
    params.push_back(v);
  }
  f.params = u.arena.copy(std::span<Variable *const>(params));
  for (const FunctionTree *d = f.merged ? &t : nullptr; d; d = d == f.merged ? nullptr : d->next_declaration())
    if (d->is_definition && !d->is_deleted && !d->is_defaulted)
      nameParameters(f, *d);
}

bool Declarations::enterOutline(Cx &cx, const FunctionTree &t) {
  if (t.owner && t.owner->function) {
    if (!enterOutline(cx, *t.owner->function))
      return false;
    // int a; struct S { char (&f())[sizeof(a)]; }; names variables of the function, but has another *this.
    if (!t.owner->is_lambda) {
      cx.this_type = QualType();
    } else {
      // Copies can be const: then the parser knows neither the variables around the lambda nor *this.
      const LambdaTree &l = *t.owner->lambda;
      if (std::ranges::any_of(l.captures, &CaptureTree::is_star_this))
        return false;
      // Completion takes their types without that const.
      if (!u.cursor && (l.captures_by_copy || std::ranges::any_of(l.captures, [](const CaptureTree &c) {
                          return c.name && !c.by_reference;
                        })))
        for (const Env *e = cx.env; e && e->kind == Env::OfFrame; e = e->outer)
          e->frame->is_hidden = true;
      // [x = f()]
      if (u.cursor && l.own) {
        Env *const env = u.arena.create<Env>(Env::OfFrame);
        env->outer = cx.env, env->frame = createFrame(u, *l.own, nullptr);
        env->frame->is_outline = true;
        cx.env = env;
      }
    }
  } else if (t.owner) {
    Class *const owner = u.lookup.classOfTree(cx, *t.owner);
    if (!owner)
      return false;
    if (!t.is_templated)
      cx.env = owner->inner;
    // Nothing may have needed the bases yet, whose members the body names.
    if (u.cursor && !t.is_templated)
      completeBases(*owner);
    // The type is still null while its parameters are read.
    if (t.type && !t.isStaticMember())
      cx.this_type = u.types.pointerTo(owner->type.with(t.type->function->quals));
  }
  Env *const env = u.arena.create<Env>(Env::OfFrame);
  env->outer = cx.env, env->frame = createFrame(u, t, nullptr);
  env->frame->is_outline = true;
  cx.env = env;
  return true;
}

void Declarations::outlined(const Cx &cx, Symbol &s, Decl *&slot) {
  if (s.kind == SymbolKind::Using) {
    slot = s.target() ? u.lookup.entityOf(cx, *s.target(), s.target_class()) : nullptr;
    return;
  }
  if (!s.tree || s.is_pack || s.is_broken)
    return;
  Cx own = cx.unevaluated();
  own.base = &u.tokens[s.tree->base];
  // Variables refer to their initializers in the body, but that of `cx` can be the one of an operand.
  if (u.cursor)
    own.state = &u.outline_bodies.emplace_back().state;
  // The parser does without them, but completion wants their types.
  if (s.tree->kind == DeclTreeKind::Binding && u.cursor) {
    // In a lambda: the frame of the function around it.
    while (own.env->kind != Env::OfFrame || !own.env->frame->has(s))
      own.env = own.env->outer;
    SmallVector<NodeId> out;
    u.stmts.bind(own, *as<BindingTree>(s.tree), NodeId::None, &out);
    return;
  }
  if (s.tree->kind == DeclTreeKind::Typedef) {
    QualType type = u.type_trees.of(own, *as<TypedefTree>(s.tree)->type);
    Attributes attrs;
    if (type)
      type = u.type_trees.withAttributes(own, type, s.tree->attributes(), attrs);
    if (type) {
      Alias *const a = u.create<Alias>(DeclKind::Typedef, 0, s.name, type);
      a->typed = State::Known;
      slot = a;
    }
    return;
  }
  const bool is_param = s.tree->kind == DeclTreeKind::Param;
  if (!is_param && s.tree->kind != DeclTreeKind::Variable)
    return;
  const auto &t = *as<ValueTree>(s.tree);
  const Specifiers *const spec = t.specifiers;
  // Completion wants the types of static variables, too.
  const bool is_static = spec && (spec->storage == Storage::Static || spec->is_thread);
  bool declares = !is_param && (!spec || (is_static ? !u.cursor : spec->storage != Storage::None));
  NameWalker walker;
  walker.name = [](const NameTree &) {};
  walker.expression = [&](const ExprTree &e) {
    return !(declares |= (e.kind == ExprKind::Lambda && !u.cursor) || e.kind == ExprKind::Statement);
  };
  walker.walk(t.type), walker.walk(t.init);
  Attributes attrs;
  if (spec)
    u.type_trees.attributesOf(own, spec->attributes, attrs);
  u.type_trees.attributesOf(own, t.attributes(), attrs);
  QualType type = declares ? QualType() : u.type_trees.of(own, *t.type);
  if (type)
    type = u.type_trees.applyAttributes(own, type, attrs, 0);
  if (type && is_param)
    type = u.type_trees.adjustParameter(type);
  if (!type || isVariablyModified(type))
    return;
  if (spec && spec->is_constexpr)
    type = u.types.qualified(type, QualType::Const);
  Var *const v = u.create<Var>(DeclKind::Variable, 0, s.name, type);
  v->is_local = true, v->typed = State::Known;
  v->is_constexpr = spec && spec->is_constexpr;
  slot = v;
  const bool is_deduced =
      u.init.containsAuto(type) || u.init.isDeducedClass(type) || (type->isArray() && type->is_unbounded);
  if (is_param || (!is_deduced && !Classes::isTopConst(type)))
    return;
  Errors quiet(u);
  Cx init = own;
  if (u.cursor)
    init.errors = &quiet;
  const NodeId value = t.init.empty() ? Bad : u.exprs.initializer(init, type, t.style, t.init, 0, t.type);
  // Completion: auto a = b; of a class that cannot be copied.
  if (value == Bad && is_deduced && u.cursor && v->type->kind == TypeKind::Auto && t.init.size() == 1) {
    const ExprTree *e = t.init[0];
    if (e->kind == ExprKind::BracedList && e->list().size() == 1)
      e = e->list()[0];
    Errors again(u);
    init.errors = &again;
    if (const QualType of = u.exprs.typeOf(init, *e, /*as_decltype=*/false)) {
      v->type = u.traits.decay(of).unqualified().with(v->type.quals());
      return;
    }
  }
  if (value == Bad && is_deduced) {
    slot = nullptr;
    if (u.cursor)
      own.errors->silence();
  }
  if (value == Bad)
    return;
  v->type = type;
  v->init = value, v->body = &own.body(), v->initialized = State::Known;
}

bool Declarations::checkConvention(const Cx &cx, const Function &f, CallConv convention, SourceLoc loc,
                                   bool is_explicit) {
  const CallConv before = f.type->convention;
  return convention == before || (convention == CallConv::Default && !is_explicit) ||
         cx.failTo(loc, "function declared '" + std::string(nameOf(convention)) + "' here was previously declared " +
                            (before == CallConv::Default ? "without calling convention"
                                                         : "'" + std::string(nameOf(before)) + "'"));
}

// What one more declaration says about the function, whose type is known.
bool Declarations::merge(Fn &f, const FunctionTree &t, const Env *env, Errors &errors) {
  Scratch scratch;
  const Cx cx = contextIn(u, t, env, &scratch.state, errors);
  Attributes attrs;
  u.type_trees.attributesOf(cx, t.attributes(), attrs);
  if (!t.asm_name().empty())
    attrs.asm_name = t.asm_name();
  const SourceLoc loc = cx.loc(t.extent);
  checkAsmName(cx, f, attrs, loc);
  const bool is_standard = attrs.is_noreturn && std::ranges::any_of(t.attributes(), [](const AttributeTree &a) {
                             return a.in_brackets && !a.scope && a.name->name == "noreturn";
                           });
  if (is_standard && &t != f.tree && u.options.lang.isCXX() && !f.attrs.is_noreturn)
    return cx.failTo(loc, "'noreturn' attribute does not appear on the first declaration");
  if (&t != f.tree && attrs.convention && !checkConvention(cx, f, *attrs.convention, loc, /*is_explicit=*/true))
    return false;
  if (attrs.no_cf_check && !f.type->no_cf_check)
    return cx.failTo(loc, "conflicting types for '" + u.operators.nameOf(f) + "'");
  if (!mergeAttributes(u, cx, f, attrs, t.attributes(), loc, &t != f.tree))
    return false;
  // "#pragma GCC visibility" is about a later declaration, too, if none before has said it.
  if (!f.attrs.visibility && !f.parent && f.linkage == Linkage::External)
    f.attrs.visibility = t.visibility.symbols;
  const Specifiers *const own = &t != f.tree && u.options.lang.isCXX() ? t.specifiers : nullptr;
  if (own && own->is_extern_c && !own->is_friend && !t.is_static && !f.is_extern_c && !f.parent &&
      f.linkage == Linkage::External)
    return cx.failTo(loc, "declaration of '" + u.operators.nameOf(f) + "' has a different language linkage");
  if (own && !f.parent && !f.instance && !checkStatic(cx, f, t.is_static, loc))
    return false;
  if (const Specifiers *s = t.specifiers) {
    f.is_inline |= s->is_inline || s->is_constexpr || s->is_consteval;
    f.is_constexpr |= s->is_constexpr || s->is_consteval || (f.parent && f.parent->is_lambda);
    f.is_consteval |= s->is_consteval;
    const bool is_open = s->explicit_value && (Expressions::isDependent(cx, s->explicit_value->mask) ||
                                               (f.parent && Classes::isSpecialized(*f.parent)));
    f.is_explicit |= s->is_explicit && !is_open;
    if (s->explicit_value && !is_open && !(f.instance && f.instance->from)) {
      const std::optional<bool> value = u.exprs.explicitValue(cx, *s->explicit_value);
      if (!value)
        return false;
      f.is_explicit = *value;
    }
    f.is_virtual |= s->is_virtual;
  }
  if (!u.options.lang.isCXX()) {
    // C99: one declaration without inline or with extern makes the definition external. GNU: a definition that is not
    // "extern inline" is external, and so it is by a declaration with inline and without extern.
    const bool has_inline = t.specifiers && t.specifiers->is_inline;
    const bool has_extern = t.specifiers && t.specifiers->storage == Storage::Extern;
    f.is_extern_inline |= !has_inline || has_extern;
    f.is_gnu_external |= has_inline ? !has_extern : t.is_definition;
    f.has_inline_keyword |= has_inline;
  }
  f.is_override |= t.is_override, f.is_final |= t.is_final, f.is_pure |= t.is_pure;
  f.is_inline |= isInClass(t) || t.is_deleted;
  f.is_deleted |= t.is_deleted, f.is_defaulted |= t.is_defaulted;
  f.is_defaulted_later |= t.is_defaulted && f.tree && !f.tree->is_defaulted;
  f.is_defined |= t.is_deleted || t.is_defaulted;
  // Behind the class only the entity knows whose friend it is; see define.
  if (t.is_defaulted && f.function_kind == FunctionKind::Operator && f.op != Tok::Equal &&
      (f.parent || t.specifiers->is_friend)) {
    u.classes.checkDefaultedComparison(cx, f, cx.loc(t.extent));
    if (cx.failed())
      return false;
  }
  // Other files have the instances, too.
  const bool is_instance = (f.instance && !f.instance->is_explicit_specialization) ||
                           (f.parent && Classes::isInTemplate(*f.parent) && !f.instance);
  f.is_linkonce =
      u.options.lang.isCXX() && (f.is_inline || (is_instance && t.is_definition)) && f.linkage == Linkage::External;
  if (const FunctionTypeTree &type = *t.type->function; type.isNoexcept() && !f.type.isNoexcept())
    f.type = u.types.method(f.type, f.type->method_quals, f.type->ref_qualifier, true);

  // Default arguments come from all declarations; packs have none.
  const uint32_t num_required = f.num_required;
  size_t index = 0, num_packs = 0;
  for (const ParamTree *p : t.params) {
    if (p->is_pack && num_packs < f.packs().size()) {
      index += f.packs()[num_packs++]->elements.size();
      continue;
    }
    if (p->style != InitStyle::None) {
      f.num_required = std::min<uint32_t>(f.num_required, index);
      break;
    }
    ++index;
  }
  // [dcl.fct.default]/4: the class is complete without the constructor that this would make.
  if (&t != f.tree && f.num_required < num_required && f.function_kind == FunctionKind::Constructor)
    if (const SpecialMember kind = f.num_required ? Classes::specialMember(f) : SpecialMember::DefaultConstructor;
        kind != f.special && kind != SpecialMember::None)
      return cx.failTo(cx.loc(t.extent),
                       std::string("addition of default argument on redeclaration makes this constructor a ") +
                           (kind == SpecialMember::DefaultConstructor ? "default"
                            : kind == SpecialMember::CopyConstructor  ? "copy"
                                                                      : "move") +
                           " constructor");
  if (u.options.lang.isCXX() && &t != f.tree && !f.tmpl && !f.instance && !is_instance && t.specifiers &&
      !errors.isQuiet() &&
      (!checkExceptions(cx, f, t) || !checkConstexpr(cx, f, t) || (t.is_defaulted && !checkDefaulted(cx, f))))
    return false;
  if (t.is_definition && !t.is_deleted && !t.is_defaulted) {
    f.loc = cx.loc(t.extent);
    f.is_defined = true;
    if (!f.has_no_variables && u.options.lang.isCXX())
      nameParameters(f, t);
  }
  f.merged = &t;
  return !errors.has_failed;
}

// The declaration with the body is none of those that `f` has.
bool Declarations::addDefinition(Fn &f, const FunctionTree &t, const Env *env) {
  const FunctionTree *const merged = f.merged;
  makeParameters(f);
  if (!merge(f, t, env, u.loud))
    return false;
  f.merged = merged;
  return true;
}

bool Declarations::update(Fn &f) {
  for (;;) {
    const FunctionTree *next = f.merged ? f.merged->next_declaration() : f.tree;
    if (!next)
      return true;
    // typeof(f) f;
    f.merged = next;
    if (!u.options.lang.isCXX() && next != f.tree && !mergeType(f, *next, f.env, u.loud))
      return false;
    if (!merge(f, *next, f.env, u.loud))
      return false;
  }
}

//===----------------------------------------------------------------------===//
// Types of declarations
//===----------------------------------------------------------------------===//

namespace {
// Enters a member in Unit::members_in_progress while its type in the class is computed: a definition outside of the
// class sees all members. `parent`: null if it is no member, or an instance of a member template, which also sees them.
class TypingMember {
  Unit &u;
  const bool is_member;

public:
  TypingMember(Unit &u, const Class *parent, const Symbol *symbol) : u(u), is_member(parent && symbol) {
    if (is_member)
      u.members_in_progress.push({parent, symbol});
  }
  ~TypingMember() {
    if (is_member)
      u.members_in_progress.pop();
  }
  TypingMember(const TypingMember &) = delete;
  TypingMember &operator=(const TypingMember &) = delete;
};
} // namespace

bool Declarations::typed(Fn &f) {
  if (f.typed == State::Known || !f.tree)
    return f.typed = State::Known, true;
  if (f.typed != State::Unknown)
    return false;
  f.typed = State::InProgress;
  // An instance whose declaration makes no sense is none.
  Errors quiet(u);
  const auto *const cls = as<Class>(f.parent);
  Errors &errors =
      (f.instance && f.instance->from) || (cls && cls->made_by_guide) || f.is_typed_quietly ? quiet : u.loud;
  const FunctionTree &t = *f.tree;
  Cx cx = contextIn(u, t, f.env, nullptr, errors);
  cx.ignores_access |= f.ignores_access;
  if (!cx.access_function)
    cx.access_function = &f;
  if (f.instance)
    cx.instance_depth = std::max(cx.instance_depth, f.instance->depth);
  auto fail = [&] {
    if (!errors.isQuiet() && f.function_kind != FunctionKind::Constructor && f.name)
      u.broken_classes.insert(f.name->name);
    return f.typed = State::Failed, false;
  };
  if (!u.templates.checkDepth(cx, f.loc))
    return fail();
  f.frame = createFrame(u, t, &f);
  std::vector<Variable *> params;
  std::vector<PackDecl *> packs;
  const Restore typing(num_typing_members, num_typing_members + (f.parent != nullptr));
  QualType type;
  {
    const TypingMember in_progress(u, f.instance && f.instance->from ? nullptr : cls, t.symbol);
    type = u.options.lang.isCXX()
               ? u.type_trees.ofFunction(cx, *t.type, *f.frame, /*is_declaration=*/true, params, packs)
               : typeInC(cx, t, *f.frame, params);
  }
  if (type && t.converted()) {
    const QualType result = u.type_trees.of(cx, *t.converted());
    if (result && (result->isArray() || result->isFunction()))
      return cx.fail(f.loc, std::string("conversion function cannot convert to ") +
                                (result->isArray() ? "an array type" : "a function type")),
             fail();
    if (result && isVariablyModified(result))
      return cx.fail(f.loc, "function declaration cannot have variably modified type"), fail();
    type = result ? u.types.functionLike(type, result, type.raw()->params) : QualType();
  }
  if (type && u.options.lang.isCXX() && !t.attributes().empty()) {
    Attributes attrs;
    u.type_trees.attributesOf(cx, t.attributes(), attrs), type = u.type_trees.applyAttributes(cx, type, attrs, f.loc);
  }
  if (!type || errors.has_failed)
    return fail();
  if (f.function_kind == FunctionKind::Destructor && !f.parent && !t.qualified()) {
    errors.report(f.loc, "destructor must be a non-static member function");
    return fail();
  }
  // [except.spec]
  if (f.function_kind == FunctionKind::Operator && f.op == Tok::Delete && !t.type->function->has_noexcept &&
      !t.type->function->may_throw)
    type = u.types.method(type, type->method_quals, type->ref_qualifier, true);
  f.type = type;
  if (u.unit.written)
    u.type_trees.noteWritten(cx, f, *t.type, type);
  f.params = u.arena.copy(std::span<Variable *const>(params));
  f.setPacks(u.arena.copy(std::span<PackDecl *const>(packs)), u.arena);
  f.has_no_variables = params.empty() && !type->params.empty();
  while (f.num_required != type->params.size() - f.numSizes() &&
         type->params[f.num_required]->kind != TypeKind::PackExpansion)
    ++f.num_required;
  f.has_requires_clause = t.type->function->requires_clause;
  f.is_exception_known = t.type->function->may_throw;
  f.has_deduced_result = u.init.containsAuto(type.element());
  if (f.has_deduced_result)
    f.declared_result = type.element();
  f.typed = State::Known;
  if (!merge(f, t, f.env, errors) ||
      (u.options.lang.isCXX() && !(f.instance && f.instance->from ? checkInstance(cx, f) : checkFunction(cx, f))))
    return fail();
  if (t.is_overloadable && !u.options.lang.isCXX())
    f.attrs.ownRare(u.arena).asm_name = u.identifiers.get(mangle(f, Variant::Complete)).name;
  f.special = Classes::specialMember(f);
  if (f.function_kind == FunctionKind::Constructor && f.num_required <= 1 && !type->params.empty() &&
      type->params[0]->isRecord() && type->params[0]->record == f.parent && !(f.instance && f.instance->from)) {
    errors.report(f.loc, "copy constructor must pass its first argument by reference");
    return fail();
  }
  if (f.name)
    if (const uint16_t id = f.name->builtin;
        id && u.options.builtin && f.is_extern_c && builtinInfo(id).name == f.name->name && *builtinInfo(id).type &&
        u.options.not_builtin.find(" " + std::string(f.name->name) + " ") == std::string::npos &&
        u.builtins.isCompatibleBuiltin(f.type, id)) {
      f.builtin = id;
      f.attrs.is_noreturn |= isNoReturn(Builtin(id));
      if (!u.options.lang.isCXX() && isNoReturn(Builtin(id)))
        f.type = u.types.withNoReturn(f.type);
      // "double ceil();" declares it with the parameters that are known, a definition has its own.
      if (!f.type->has_prototype && !t.is_definition)
        if (const QualType own = u.builtins.builtinType(builtinInfo(id));
            !own->is_variadic && u.types.areCompatible(own.element(), f.type.element()))
          f.type = own;
    }
  if (!update(f))
    return fail();
  if (f.parent)
    u.templates.noteOtherFile(f);
  return true;
}

bool Declarations::typed(Var &v, bool is_quiet) {
  if (v.typed == State::Known || !v.tree)
    return v.typed = State::Known, true;
  if (v.typed != State::Unknown)
    return false;
  v.typed = State::InProgress;
  Errors quiet(u);
  Errors &errors = is_quiet && v.instance && v.instance->from ? quiet : u.loud;
  const VariableTree &t = *v.tree;
  const Specifiers &spec = *t.specifiers;
  Scratch scratch;
  Cx cx = contextIn(u, t, v.env, &scratch.state, errors);
  cx.ignores_access |= v.ignores_access;
  auto fail = [&] { return v.typed = State::Failed, false; };
  if (!u.templates.checkDepth(cx, v.loc))
    return fail();
  QualType type;
  {
    const TypingMember in_progress(u, v.instance ? nullptr : Templates::classAround(v.scope), t.symbol);
    type = u.type_trees.of(cx, *t.type);
  }
  Attributes attrs;
  if (type)
    u.type_trees.attributesOf(cx, t.attributes(), attrs), type = u.type_trees.applyAttributes(cx, type, attrs, v.loc);
  if (!type || errors.has_failed)
    return fail();
  if (spec.is_constexpr)
    type = u.types.qualified(type, QualType::Const);
  if (const Class *const c =
          spec.is_constexpr && !v.instance && !t.qualified() ? Templates::classAround(v.scope) : nullptr;
      c && !c->instance && !c->is_open && elementOf(type)->record == c) {
    cx.fail(v.loc, "constexpr variable cannot have non-literal type '" + u.print(type) + "'");
    return fail();
  }
  if (type->isVoid() && (u.options.lang.isCXX() || spec.storage != Storage::Extern)) {
    if (hasError(t.init))
      cx.errors->silence();
    else
      cx.fail(v.loc, "variable has incomplete type 'void'");
    return fail();
  }
  if (t.style == InitStyle::None && !v.instance &&
      (!u.options.lang.isCXX() || spec.storage == Storage::Extern || Templates::classAround(v.scope)) &&
      !t.qualified() && (Nodes::isTemplateName(type) || u.init.containsAuto(type))) {
    std::string words = u.print(type);
    if (words.ends_with("<>"))
      words.resize(words.size() - 2);
    cx.fail(v.loc, "declaration of variable '" + std::string(v.name->name) + "' with deduced type '" + words +
                       "' requires an initializer");
    return fail();
  }
  v.type = type;
  if (u.unit.written)
    u.type_trees.noteWritten(cx, v, *t.type, type);
  if (!u.type_trees.checkAlignas(cx, attrs, type))
    return fail();
  if (const Class *c = Templates::classAround(v.scope)) {
    v.linkage = c->linkage;
  } else {
    const bool is_const = !type->isReference() && Classes::isTopConst(type) && !type.isVolatile();
    const bool is_internal =
        spec.storage == Storage::Static || (Classes::isInternalScope(v.scope) && !spec.is_extern_c) ||
        (spec.is_constexpr && !u.options.lang.isCXX()) ||
        (u.options.lang.isCXX() && is_const && !v.tmpl && spec.storage != Storage::Extern && !spec.is_inline);
    v.linkage = is_internal ? Linkage::Internal : Linkage::External;
    v.attrs.visibility = is_internal ? 0 : t.visibility.symbols;
    v.is_extern_c = spec.is_extern_c && !is_internal;
  }
  v.typed = State::Known;
  u.emission.setThread(v, spec);
  if ((v.is_static_member && !v.instance && !checkStaticMember(cx, v)) || !merge(v, t, errors))
    return fail();
  // The type in the definition of a static member can need the complete class.
  if (Class *const c = Templates::classAround(v.scope); !(c && c->is_being_defined)) {
    completeInstance(c);
    if (!update(v))
      return fail();
  }
  // The initializer in the class has the rest of the type.
  if (v.is_static_member && !v.instance && t.style != InitStyle::None && !isOpen(v.env) &&
      (u.init.containsAuto(type) || (type->isArray() && type->is_unbounded)))
    return initialize(v) || fail();
  return true;
}

bool Declarations::merge(Var &v, const VariableTree &t, Errors &errors) {
  Scratch scratch;
  const Cx cx = contextIn(u, t, v.env, &scratch.state, errors);
  const Specifiers &spec = *t.specifiers;
  Attributes attrs;
  u.type_trees.attributesOf(cx, t.attributes(), attrs);
  if (!t.asm_name().empty())
    attrs.asm_name = t.asm_name();
  // The type of a hidden one is from a block.
  if ((&t != v.tree || v.is_hidden) && u.options.lang.isCXX()) {
    QualType type = u.type_trees.of(cx, *t.type);
    if (type)
      type = u.type_trees.applyAttributes(cx, type, attrs, v.loc);
    if (!type || errors.has_failed)
      return false;
    if (spec.is_constexpr)
      type = u.types.qualified(type, QualType::Const);
    if (&t != v.tree && t.style == InitStyle::None && !t.is_templated && u.init.containsAuto(type))
      return cx.failTo(cx.loc(t.extent), "declaration of variable '" + std::string(t.name->name) +
                                             "' with deduced type '" + u.print(type) + "' requires an initializer");
    if (u.init.containsAuto(v.type)) {
      if (!u.init.containsAuto(type))
        v.type = type;
    } else if (!u.init.containsAuto(type)) {
      const QualType composite = u.types.composite(v.type, type);
      const QualType in_block =
          v.block_type() && !u.types.composite(v.block_type(), type) ? v.block_type() : QualType();
      if (!composite || in_block || !u.overloading.isSame(elementOf(v.type), elementOf(type)))
        return cx.failTo(cx.loc(t.extent),
                         (spec.storage != Storage::Extern ? "redefinition of '" : "redeclaration of '") +
                             std::string(t.name->name) + "' with a different type: '" + u.print(type) + "' vs '" +
                             u.print(in_block ? in_block : v.type) + "'");
      v.type = composite;
    }
    if (!checkThread(cx, v, spec.is_thread, cx.loc(t.extent)))
      return false;
    if (&t != v.tree && !v.is_static_member && !v.is_hidden) {
      const SourceLoc loc = cx.loc(t.extent);
      const std::string name(t.name->name);
      if (spec.storage == Storage::None && v.tree->specifiers->storage == Storage::Static)
        return cx.failTo(loc, "non-static declaration of '" + name + "' follows static declaration");
      if (!checkStatic(cx, v, spec.storage == Storage::Static, loc))
        return false;
      if (v.linkage == Linkage::External && spec.is_extern_c && !v.is_extern_c)
        return cx.failTo(loc, "declaration of '" + name + "' has a different language linkage");
    }
  }
  attrs.align = std::max(attrs.align, v.attrs.align);
  const SourceLoc loc = cx.loc(t.extent);
  checkAsmName(cx, v, attrs, loc);
  if (!mergeAttributes(u, cx, v, attrs, t.attributes(), loc, &t != v.tree))
    return false;
  if (!v.attrs.visibility && !v.is_static_member && v.linkage == Linkage::External)
    v.attrs.visibility = t.visibility.symbols;
  v.is_inline |= spec.is_inline || (v.is_static_member && spec.is_constexpr && u.since(LangOptions::CXX17));
  v.is_constexpr |= spec.is_constexpr;
  const Class *const c = Templates::classAround(v.scope);
  // The definition of a member of a class template.
  const bool is_of_instance =
      c && t.qualified() && !(v.instance && v.instance->is_explicit_specialization) && Classes::isInTemplate(*c);
  v.is_linkonce |= (v.is_inline || is_of_instance) && v.linkage == Linkage::External;
  // Other files may use the member, as the constexpr can be missing in the class, or they are C++14.
  if (t.qualified() && v.is_static_member && v.is_constexpr && v.is_linkonce && !spec.is_inline && !is_of_instance)
    v.is_used = true;
  v.merged = &t;
  return !errors.has_failed;
}

bool Declarations::update(Var &v) {
  for (;;) {
    const VariableTree *next = v.merged ? v.merged->next_declaration() : v.tree;
    if (!next)
      return true;
    v.merged = next;
    if (!u.options.lang.isCXX() && next != v.tree && !mergeType(v, *next, v.env, u.loud))
      return false;
    if (!merge(v, *next, u.loud))
      return false;
  }
}

bool Declarations::typed(Alias &a, QualType type) {
  if (a.typed == State::Known || !a.tree)
    return a.typed = State::Known, true;
  if (a.typed != State::Unknown)
    return false;
  a.typed = State::InProgress;
  const TypedefTree &t = *a.tree;
  Errors quiet(u);
  const Class *const around = Templates::classAround(a.scope);
  const Restore typing(num_typing_members, num_typing_members + (around != nullptr));
  const TypingMember in_progress(u, around, t.symbol);
  Cx cx = contextIn(u, t, a.env, nullptr, around && around->made_by_guide ? quiet : u.loud);
  // One in a function that needs no frame: its statement checks the access, which the parser cannot yet.
  cx.ignores_access |= !a.env && t.symbol && t.symbol->scope && t.symbol->scope->kind == Scope::Block;
  if (!u.templates.checkDepth(cx, cx.loc(t.type->extent)))
    return a.typed = State::Failed, false;
  Attributes attrs;
  if (!type)
    type = u.type_trees.of(cx, *t.type);
  if (type && !u.type_trees.checkLocalVLA(cx, type, a.loc))
    return a.typed = State::Failed, false;
  if (type && !t.attributes().empty())
    type = u.type_trees.withAttributes(cx, type, t.attributes(), attrs);
  u.operators.noteUnavailable(a, attrs);
  if (type && Initialization::isDeducedClass(type))
    type = u.type_trees.failDeduced(cx, type, cx.locOfType(*t.type), " not allowed in typedef");
  // While the alias is not known: in "using A = typename X::A;" the second A is that of a base.
  if (type && u.unit.written)
    u.type_trees.noteWritten(cx, a, *t.type, type);
  a.type = type;
  a.typed = type ? State::Known : State::Failed;
  if (type && t.symbol && t.symbol->prev && !checkTypedef(cx, a))
    return a.typed = State::Failed, false;
  // typedef struct { } X; gives the class its name.
  if (type && t.unnamed && u.options.lang.isCXX() && !type.quals() && type.raw() == type->canonical) {
    auto name = [&](auto &tag) { tag.name = t.name, tag.local_number = 0; };
    if (type->isRecord() && !type->record->name && !type->record->is_lambda) {
      // The next one without a name gets its number.
      Record &r = *type->record;
      if (r.scope && !Templates::classAround(r.scope) && r.local_number + 1 == u.num_unnamed)
        --u.num_unnamed;
      name(r);
    } else if (type->isEnum() && !type->enumeration->name) {
      name(*type->enumeration);
    }
  }
  return bool(type);
}

bool Declarations::typed(Tmpl &t) { return u.templates.typed(t); }

//===----------------------------------------------------------------------===//
// Whether two declarations are of the same function
//===----------------------------------------------------------------------===//

bool Declarations::isSame(Fn &a, Fn &b) {
  if (!typed(a) || !typed(b) || !sameParams(a.type, b.type) || a.numSizes() != b.numSizes() ||
      a.attrs.rare->enable_if_hash != b.attrs.rare->enable_if_hash)
    return false;
  if (a.parent && (a.type->method_quals != b.type->method_quals || a.type->ref_qualifier != b.type->ref_qualifier))
    return false;
  if (a.function_kind == FunctionKind::Conversion && !u.overloading.isSame(a.type.element(), b.type.element()))
    return false;
  return isSameClause(a, b);
}

bool Declarations::isSameClause(Fn &a, Fn &b) {
  const ExprTree *const x = a.tree ? a.tree->type->function->requires_clause : nullptr;
  const ExprTree *const y = b.tree ? b.tree->type->function->requires_clause : nullptr;
  if (!x && !y)
    return true;
  Scratch s, r;
  Errors quiet(u);
  return u.templates.isSameConstraint(contextOf(a, s.state, quiet), x, contextOf(b, r.state, quiet), y);
}

bool Declarations::isSame(Tmpl &a, Tmpl &b) {
  return typed(a) && typed(b) && a.function && b.function && isSame(as<Fn>(*a.function), as<Fn>(*b.function)) &&
         u.overloading.isSame(a.function->type.element(), b.function->type.element()) && u.templates.isSameParams(a, b);
}

bool Declarations::isSameFunction(const FunctionTree &a, const Env *a_env, const FunctionTree &b, const Env *b_env,
                                  bool skips_a, bool skips_b) {
  auto type_of = [&](const FunctionTree &t, const Env *env) {
    Errors quiet(u);
    const Cx cx = contextIn(u, t, env, nullptr, quiet);
    std::vector<Variable *> params;
    std::vector<PackDecl *> packs;
    Fn own;
    return u.type_trees.ofFunction(cx, *t.type, *createFrame(u, t, &own), /*is_declaration=*/true, params, packs);
  };
  const QualType x = type_of(a, a_env), y = type_of(b, b_env);
  return x && y && sameParams(x, y, skips_a, skips_b);
}

static const FunctionTree *patternOf(const DeclTree *t) {
  if (t && t->kind == DeclTreeKind::Template)
    t = as<TemplateTree>(t)->pattern;
  return t && t->kind == DeclTreeKind::Function ? as<FunctionTree>(t) : nullptr;
}

static bool mayBeSame(const FunctionTree &a, const FunctionTree &b) {
  return a.function_kind == b.function_kind && a.op == b.op && a.is_array_operator == b.is_array_operator &&
         mayHaveSameParams(a, b);
}

static bool hasObject(const FunctionTree &t) { return !t.params.empty() && t.params[0]->is_object; }

// `s`: the symbol of the member function template `t` of `c`. Returns false if an earlier one corresponds to it.
bool Declarations::checkOverload(const Cx &cx, Class &c, Tmpl &t, const Symbol &s) {
  const FunctionTree *const own = patternOf(s.tree);
  for (Symbol *o = own ? s.prev : nullptr; o; o = o->prev) {
    const FunctionTree *const old = o->tree && o->tree->kind == DeclTreeKind::Template ? patternOf(o->tree) : nullptr;
    if (!old || o->is_hidden)
      continue;
    // An explicit object is one parameter more.
    if (const bool has_object = hasObject(*own);
        has_object == hasObject(*old)
            ? !mayBeSame(*old, *own)
            : old->op != own->op || old->params.size() + has_object != own->params.size() + !has_object)
      continue;
    Decl *const d = u.lookup.memberAt(c, *o);
    if (!d || d->kind != DeclKind::Template || !typed(as<Tmpl>(*d)) || !typed(t) || !t.function ||
        !as<Tmpl>(*d).function)
      continue;
    Fn &f = as<Fn>(*t.function), &g = as<Fn>(*as<Tmpl>(*d).function);
    // [basic.scope.scope]/4: the objects only count if neither is static.
    const bool is_mixed = f.hasExplicitObject() != g.hasExplicitObject();
    const bool is_static_too =
        is_mixed ? f.is_static_member && g.is_static_member : f.is_static_member != g.is_static_member;
    if (is_mixed || is_static_too || bool(f.type->ref_qualifier) != bool(g.type->ref_qualifier)) {
      if (!(is_mixed ? f.hasExplicitObject() ? hasSameObject(c, f, g) : hasSameObject(c, g, f)
                     : sameParams(f.type, g.type)) ||
          !u.overloading.isSame(f.type.element(), g.type.element()) ||
          f.attrs.rare->enable_if_hash != g.attrs.rare->enable_if_hash || !isSameClause(f, g) ||
          !u.templates.isSameParams(t, as<Tmpl>(*d)))
        continue;
      if (is_static_too)
        return cx.failTo(t.loc, "static and non-static member functions with the same parameter types cannot be "
                                "overloaded");
      if (is_mixed)
        return cx.failTo(t.loc, "class member cannot be redeclared");
      if (!checkRefQualifiers(cx, f, g))
        return false;
    } else if (isSame(t, as<Tmpl>(*d))) {
      return cx.failTo(t.loc, f.function_kind == FunctionKind::Constructor ? "constructor cannot be redeclared"
                                                                           : "class member cannot be redeclared");
    }
  }
  return true;
}

Symbol *Declarations::previous(const Scope &in, DeclTree &later) {
  const FunctionTree &t = *patternOf(&later);
  if (!u.options.lang.isCXX()) {
    Symbol *s = in.find(t.name);
    if (s && s->kind == SymbolKind::Function && !s->prev && !t.is_overloadable &&
        !as<FunctionTree>(s->tree)->is_overloadable)
      return s;
    Scratch scratch;
    Fn *made = nullptr;
    for (; s && s->kind == SymbolKind::Function; s = s->prev) {
      if (as<FunctionTree>(s->tree)->is_overloadable != t.is_overloadable)
        continue;
      if (!t.is_overloadable)
        return s;
      Cx cx = contextIn(u, later, nullptr, nullptr, u.loud);
      cx.state = &scratch.state;
      if (!made)
        made = createFunction(u, cx, const_cast<FunctionTree &>(t), nullptr, &u.global_names);
      if (Decl *d = u.lookup.entityOf(cx, *s); d && d->kind == DeclKind::Function && isSame(as<Fn>(*d), *made))
        return s;
    }
    return nullptr;
  }
  Decl *made = nullptr;
  Cx cx;
  Class *owner = nullptr;
  auto is_extern_c = [](const FunctionTree &f) {
    return f.specifiers && f.specifiers->is_extern_c && !f.is_static && !f.is_overloadable && !f.is_templated;
  };
  bool has_conflict = false;
  for (Symbol *s = in.find(t.name); s; s = s->prev) {
    const FunctionTree *old = s->tree && s->tree->kind == later.kind ? patternOf(s->tree) : nullptr;
    has_conflict |= old && is_extern_c(*old);
    // The friends of a class template are others for each instance.
    if (!old || s->is_templated > later.is_templated || (s->is_hidden && s->is_templated) || !mayBeSame(*old, t))
      continue;
    if (!made) {
      if (t.owner)
        owner = u.lookup.classOfTree(cx, *t.owner);
      if (t.owner && !owner)
        return nullptr;
      const Env *env = owner ? owner->inner : nullptr;
      cx = contextIn(u, later, env, nullptr, u.loud);
      DeclScope *const scope = in.kind == Scope::Class ? &owner->members : u.lookup.scopeOf(&in);
      if (later.kind == DeclTreeKind::Template)
        made = &u.templates.templateFor(cx, *as<TemplateTree>(&later), env, scope);
      else
        made = createFunction(u, cx, const_cast<FunctionTree &>(t), env, scope);
    }
    Decl *d = u.lookup.entityOf(cx, *s, in.kind == Scope::Class ? owner : nullptr);
    if (!d || d->kind != made->kind)
      continue;
    if (d->kind == DeclKind::Function) {
      auto &f = as<Fn>(*d), &g = as<Fn>(*made);
      if (!typed(f)) {
        // The error is not in the later one.
        u.loud.goOn();
        has_conflict = false;
        continue;
      }
      if (isSame(f, g)) {
        Scratch scratch;
        checkSameResult(contextOf(g, scratch.state, u.loud), f, g);
        // The others are checked when they are merged.
        if (t.qualified() && later.is_templated) {
          Scratch scratch;
          const Cx own = contextOf(g, scratch.state, u.loud);
          if (checkExceptions(own, f, t))
            checkConstexpr(own, f, t);
        }
        return s;
      }
      continue;
    }
    if (auto &a = as<Tmpl>(*d), &b = as<Tmpl>(*made); isSame(a, b)) {
      Scratch scratch;
      // In a class the condition is read later.
      if ((!t.owner || t.qualified()) && !u.diags.sources.isSystem(b.loc))
        if (const Cx own = contextOf(as<Fn>(*b.function), scratch.state, u.loud);
            checkExceptions(own, as<Fn>(*a.function), t))
          checkConstexpr(own, as<Fn>(*a.function), t);
      return s;
    }
  }
  // [dcl.link]/6: both are the same function.
  const SourceLoc loc = u.tokens[t.base + t.extent.at].loc;
  if (has_conflict && later.kind == DeclTreeKind::Function && in.kind == Scope::Namespace && is_extern_c(t) &&
      !u.diags.sources.isSystem(loc))
    u.loud.report(loc, "conflicting types for '" + std::string(t.name->name) + "'");
  return nullptr;
}

//===----------------------------------------------------------------------===//
// Classes
//===----------------------------------------------------------------------===//

static void hideBase(Class &c) {
  if (!std::exchange(c.is_hidden_base, true))
    for (const BaseClass &b : c.bases)
      hideBase(as<Class>(*b.record));
}

bool Declarations::completeBases(Class &c) {
  if (c.bases_known == State::Known || !c.tree)
    return true;
  num_unfinished += c.bases_known == State::InProgress;
  if (c.bases_known != State::Unknown || !u.templates.chooseDefinition(c))
    return false;
  const ClassTree *t = c.tree->definition;
  // The parser is still in front of the brace.
  if (!t || !t->inner)
    return ++num_unfinished, false;
  const Unit::Analysis analysis(u, c, c.request);
  c.bases_known = State::InProgress;
  const Restore counting(num_completing, num_completing + 1);
  Scratch scratch;
  Errors quiet(u);
  Cx cx = contextIn(u, *t, c.env, &scratch.state, c.made_by_guide ? quiet : u.loud);
  cx.access_class = &c;
  if (c.instance)
    cx.instance_depth = std::max(cx.instance_depth, c.instance->depth);
  if (!t->bases.empty() && !u.templates.checkDepth(cx, c.loc))
    return c.bases_known = State::Failed, false;
  std::vector<BaseClass> bases;
  const bool is_in_template = Classes::isInTemplate(c);
  auto add = [&](const Cx &cx, const BaseTree &b) {
    const SourceLoc loc = cx.loc(b.extent);
    // Members that are no types do not hide a base.
    const bool is_name = b.type->kind == TypeTreeKind::Name && !(b.type->mask & HasError);
    const QualType type = is_name ? u.type_trees.ofName(cx, *b.type->name) : u.type_trees.of(cx, *b.type);
    if (!type)
      return false;
    if (type->is_dependent && (c.is_open || isOpen(c.env)))
      return true;
    if (!type->isRecord())
      return cx.failTo(loc, "base specifier must name a class");
    Class &base = as<Class>(*type->record);
    if (base.is_union)
      return cx.failTo(loc, "unions cannot be base classes");
    if (!complete(base)) {
      if (base.completed == State::Failed)
        return cx.followTo(loc, {});
      u.nodes.failIncomplete(cx, type, loc, "base class");
      return false;
    }
    if (base.is_final)
      return cx.failTo(loc, "base '" + u.print(type) + "' is marked 'final'");
    if (base.has_flexible_array)
      return cx.failTo(loc, "base class '" + u.print(type) + "' has a flexible array member");
    if (std::ranges::any_of(bases, [&](const BaseClass &o) { return o.record == &base; }))
      return cx.failTo(loc, "base class '" + u.print(type) + "' specified more than once as a direct base class");
    bases.push_back({&base, b.is_virtual, b.access, 0, is_in_template && b.type->mask});
    c.has_hidden_base |= b.access != Access::Public || base.has_hidden_base || Operators::hasHiddenUsing(base);
    if (b.access != Access::Public)
      hideBase(base);
    return true;
  };
  for (const BaseTree &b : t->bases) {
    const bool is_valid =
        b.is_expansion ? u.exprs.expand(cx, *b.type, [&](const Cx &one) { return add(one, b); }) : add(cx, b);
    // The class goes on without it.
    if (!is_valid && !cx.errors->goOn())
      return c.bases_known = State::Failed, false;
  }
  c.bases = u.arena.copy(std::span<const BaseClass>(bases));
  c.bases_known = State::Known;
  return true;
}

// Of a friend template.
bool Declarations::checkFriendParams(const Cx &cx, const FriendTree &t) {
  const DeclTree *d = t.type && t.type->kind == TypeTreeKind::Tag ? t.type->decl : t.decl;
  if (d && d->kind == DeclTreeKind::Class)
    d = as<ClassTree>(d)->tmpl;
  return !d || d->kind != DeclTreeKind::Template || u.templates.checkOuterParams(cx, as<TemplateTree>(d)->params);
}

// Whether something in the declaration waits until all of the file is known.
static bool hasLateOperand(const FunctionTree &t) {
  return (!t.params.empty() && !t.params.back()->init.empty()) || t.type->function->noexcept_value;
}

// friend void f(A<T>); The function is another one for each instance, unless its type shows that it is not.
bool Declarations::addFriend(const Cx &cx, Class &c, const FriendTree &t, SmallVector<const Decl *> &friends) {
  if (!checkFriendParams(cx, t))
    return false;
  // template <class T> friend void A<T>::f(); or struct A<T>::B; The members of all instances.
  auto is_of_all = [&](const NameTree *n) {
    const NameTree *const scope = n ? n->scope() : nullptr;
    return scope && scope->symbol && scope->has_args && (scope->mask & ~UsesFrame & ~listsBelow(c.tree->depth));
  };
  auto add_of_all = [&](const NameTree &n, Identifier *name, const Extent &extent) {
    auto *member = u.create<UsingDecl>(DeclKind::Using, cx.loc(extent), name, {});
    member->target = u.lookup.entityOf(cx, *n.scope()->symbol, n.scope()->in());
    // In the class itself its name is that of the instance.
    if (member->target && member->target->kind == DeclKind::Record) {
      const auto &r = as<Class>(*member->target);
      member->target = r.instance ? const_cast<Template *>(r.instance->from) : r.tmpl;
    }
    friends.push_back(member);
    return member->target != nullptr;
  };
  if (t.type) {
    const NameTree *const n = t.type->kind == TypeTreeKind::Name ? t.type->name : nullptr;
    if (is_of_all(n))
      return add_of_all(*n, n->id, t.type->extent);
    // In a template: template <class U> friend struct A<T>::B;
    if (n && n->scope() && n->has_template_keyword && !n->has_args) {
      Lookup::Found found;
      if (!u.lookup.find(cx, *n, found))
        return false;
      if (found.empty() || found[0]->kind != DeclKind::Template)
        return cx.failTo(cx.loc(n->extent),
                         "redefinition of '" + std::string(n->id->name) + "' as different kind of symbol");
      friends.push_back(found[0]);
      return true;
    }
    // That of a local class can declare one of the block, which comes later.
    if (Symbol *s = n ? n->symbol : nullptr; s && s->is_local && s->kind == SymbolKind::Class) {
      Scratch scratch;
      Cx around = cx;
      scratch.state.function = const_cast<Fn *>(as<Fn>(c.function)), around.state = &scratch.state;
      if (!u.stmts.declareLocal(around, *s->tree))
        return false;
    }
    auto add = [&](const Cx &one) {
      const QualType type = u.type_trees.of(one, *t.type);
      if (type && type->isRecord())
        friends.push_back(type->record);
      return bool(type);
    };
    return t.is_expansion ? u.exprs.expand(cx, *t.type, add) : add(cx);
  }
  DeclTree &d = *t.decl;
  Symbol *const s = d.symbol;
  const FunctionTree *const f = patternOf(&d);
  // Known only here: friend void T::f();
  const bool is_member = f && f->qualified() && f->qualified()->isQualified();
  if (f && is_of_all(f->qualified()))
    return add_of_all(*f->qualified(), f->name, f->extent);
  auto no_match = [&](const DeclScope &scope) {
    const auto *const owner = scope.kind == DeclScope::Class ? as<Record>(scope.owner) : nullptr;
    return cx.failTo(cx.loc(f->extent), "friend declaration of '" + std::string(f->name->name) +
                                            "' does not match any declaration in " +
                                            (owner         ? "'" + u.print(owner->type) + "'"
                                             : scope.owner ? "namespace '" + qualifiedName(*scope.owner) + "'"
                                                           : "the global namespace"));
  };
  // template <class T> friend void A<T>::B::f();
  const bool is_open = is_member && d.kind == DeclTreeKind::Template && f->qualified()->scope() &&
                       f->qualified()->scope()->mask & ~UsesFrame & ~listsBelow(c.tree->depth);
  if (!s && (!is_member || is_open))
    return true;
  if (!f) {
    // template <class T> template <class U> friend class A<T>::B; is a member of the class that is open.
    Class *const owner = s->scope && s->scope->kind == Scope::Class
                             ? u.lookup.classOfTree(cx, *as<ClassTree>(s->scope->owner))
                             : nullptr;
    if (s->kind == SymbolKind::Template && s->tree != &d) {
      // The first friend with an instance declares it, wherever it is written.
      if (s->is_hidden && !s->entity && as<TemplateTree>(s->tree)->depth)
        s->tree = &d;
      const Token *at = cx.base + d.extent.first;
      if (const std::string message =
              u.templates.differenceOf(as<TemplateTree>(s->tree)->params, as<TemplateTree>(&d)->params, at);
          !message.empty())
        return cx.failTo(at->loc, message);
      auto &known = *as<TemplateTree>(s->tree), &own = *as<TemplateTree>(&d);
      if (!known.depth && (Templates::hasConstraints(known) || Templates::hasConstraints(own)))
        if (const std::string message = u.templates.differenceOf(*s, own, at, c.inner); !message.empty())
          return cx.failTo(at->loc, message);
    }
    if (Decl *tmpl = u.lookup.entityOf(cx, *s, owner))
      friends.push_back(tmpl);
    return true;
  }
  const bool is_template = d.kind == DeclTreeKind::Template;
  const DepthMask constraints = Templates::maskOfConstraints(is_template ? as<TemplateTree>(&d) : nullptr, *f);
  // With a constraint on parameters around it, it is a function of this instance alone.
  const bool is_own = is_template ? (constraints & listsBelow(c.tree->depth)) != 0
                                  : d.is_templated && f->type->function->requires_clause;
  auto add = [&](Decl *e, const Decl *own) {
    friends.push_back(e);
    if (is_own && !is_member) {
      const Record *&owner =
          is_template ? as<Tmpl>(e)->friend_of : as<Fn>(e)->ownRare(u.arena).friend_of;
      owner = owner ? owner : &c;
    }
    if (!d.is_templated && d.kind == DeclTreeKind::Function && (f->is_definition || hasLateOperand(*f)))
      u.unchecked.push(e);
    // One with a scope is found in that alone.
    if (!f->qualified())
      c.friend_functions.push_back(e, u.arena);
    u.friend_owners.emplace(e, &c);
    if (e != own && f->is_definition)
      u.friend_definitions.emplace(e, own);
  };
  auto befriend = [&](const Decl &e) {
    if (u.references)
      u.references->befriend(cx, *f, e);
  };
  auto create_own = [&]() -> Tmpl & {
    return u.templates.templateFor(cx, *as<TemplateTree>(&d), c.inner, u.lookup.scopeOf(d.scope));
  };
  // The class that has the member can have this one as a friend.
  auto check_access = [&](const Decl &e, const Class *naming = nullptr) {
    if (!is_member || e.access == Access::Public || c.is_open)
      return;
    Attempt attempt(cx);
    attempt.cx.access_class = &c;
    if (!u.operators.checkAccess(attempt.cx, e, cx.loc(f->extent), naming))
      cx.failTo(cx.loc(f->extent), "friend function '" + u.operators.nameOf(e) + "' is a " +
                                       (e.access == Access::Protected ? "protected" : "private") + " member of '" +
                                       u.print(as<Record>(e.scope->owner)->type) + "'");
  };
  // Each instance of a class defines its friends.
  auto check_again = [&](Decl &known) {
    const auto [begin, end] = u.friend_owners.equal_range(&known);
    if (!f->is_definition || !d.is_templated ||
        (is_own && std::none_of(begin, end, [&](const auto &owner) { return owner.second == &c; })))
      return true;
    const bool is_defined = is_template ? u.templates.definitionOf(as<Tmpl>(known)) != nullptr
                                        : as<Fn>(known).tree && (as<Fn>(known).tree->is_definition ||
                                                                 u.templates.definitionOf(as<Fn>(known)).tree);
    if (!is_defined && !u.friend_definitions.contains(&known))
      return true;
    add(&known, &known);
    return cx.failTo(cx.loc(f->extent), "redefinition of '" + u.operators.nameOf(known) + "'");
  };
  // A friend that is `is_own` can only repeat one of its class.
  auto find_in_class = [&]<class D>(D &made) {
    D *known = nullptr;
    for (Decl *e : c.friend_functions)
      if (e->kind == made.kind && e->name == made.name && isSame(as<D>(*e), made) &&
          Templates::haveSameClauses(u, *patternOf(as<D>(*e).tree), *f))
        known = as<D>(e);
    return known;
  };
  if (d.kind == DeclTreeKind::Template && (!is_member || is_open)) {
    if (!s->is_templated || s->tree != &d) {
      Decl *e = u.lookup.entityOf(cx, *s);
      // With errors the name can be that of a class.
      if (!e || e->kind != DeclKind::Template)
        return false;
      if (!check_again(*e))
        return true;
      befriend(*e);
      add(e, f->is_definition ? &create_own() : e);
      // An error in this declaration is none of the class.
      auto &known = as<Tmpl>(*e);
      if (const FunctionTree *old = patternOf(known.tree); old && !old->type->function->saysSame(*f->type->function))
        if (Tmpl &own = create_own(); typed(known) && typed(own))
          checkExceptions(as<Fn>(*known.function), as<Fn>(*own.function), *cx.errors);
      return true;
    }
    auto &own = create_own();
    own.is_hidden = true, own.order = s->order;
    Decl *known = is_own ? find_in_class(own) : findUnseen(own);
    for (Symbol *o = s->scope ? s->scope->find(s->name) : s; o && !known && !is_own; o = o->prev)
      if (!o->is_templated && o->kind == SymbolKind::Template)
        if (Decl *e = u.lookup.entityOf(cx, *o); e && e->kind == DeclKind::Template && isSame(as<Tmpl>(*e), own))
          known = e;
    if (!known)
      u.unseen.emplace(own.name, &own);
    else if (!check_again(*known))
      return true;
    if (known)
      befriend(*known);
    add(known ? known : &own, &own);
    // An error in this declaration is none of the class.
    if (known)
      checkExceptions(as<Fn>(*as<Tmpl>(*known).function), as<Fn>(*own.function), *cx.errors);
    return true;
  }
  if (f->qualified() || !s->is_templated || s->tree != &d) {
    // It names what is there.
    DeclScope *scope = u.lookup.scopeOf(d.scope);
    if (QualType owner; is_member) {
      if (!u.lookup.scopeType(cx, *f->qualified(), owner))
        return false;
      if (owner && !owner->isRecord())
        return true;
      if (owner && owner->record->is_lambda)
        return cx.failTo(cx.loc(f->extent), "a member of a lambda should not be the target of a friend declaration");
      const Symbol *const in = f->qualified()->scope() ? f->qualified()->scope()->symbol : nullptr;
      if (owner)
        scope = &as<Class>(owner->record)->members;
      else if (!in || in->kind == SymbolKind::Namespace)
        scope = u.lookup.scopeOf(in ? in->members() : &u.global);
    } else if (s->scope && s->scope->kind == Scope::Class) {
      Class *in = u.lookup.classOfTree(cx, *as<ClassTree>(s->scope->owner));
      if (!in)
        return true;
      scope = &in->members;
    }
    Lookup::Found found;
    if (d.kind == DeclTreeKind::Template) {
      if (!u.lookup.find(cx, *f->qualified(), found, /*may_be_missing=*/true))
        return false;
      Tmpl &own = create_own();
      for (Decl *e : found)
        if (Decl &target = *targetOf(e); target.kind == DeclKind::Template && isSame(as<Tmpl>(target), own)) {
          if (e->kind == DeclKind::Using)
            return cx.failTo(own.loc, "cannot befriend target of using declaration");
          return befriend(target), check_access(target), add(&target, &target), true;
        }
      // As clang does, one of a class template may name nothing.
      return d.is_templated || no_match(*scope);
    }
    Fn *own = createFunction(u, cx, const_cast<FunctionTree &>(*f), c.inner, scope);
    if (f->qualified() ? !u.lookup.find(cx, *f->qualified(), found, /*may_be_missing=*/!s)
                       : (u.lookup.add(cx, s, nullptr, found, true), false))
      return false;
    if (!typed(*own))
      return false;
    // No name finds an implicit destructor.
    if (own->parent && own->function_kind == FunctionKind::Destructor && found.empty() &&
        complete(as<Class>(*own->parent)))
      found.push_back(own->parent->destructor);
    const auto *const naming = is_member && scope->kind == DeclScope::Class ? as<Class>(scope->owner) : nullptr;
    for (Decl *e : found) {
      const bool is_used = e->kind == DeclKind::Using;
      e = targetOf(e);
      if (e->kind == DeclKind::Function && isSame(as<Fn>(*e), *own)) {
        if (is_used && is_member)
          return cx.failTo(own->loc, "cannot befriend target of using declaration");
        if (!check_again(*e))
          return true;
        befriend(*e);
        check_access(*e, naming);
        if (as<Fn>(*e).parent && !hasSameResult(*e, *own))
          return cx.failTo(own->loc, "return type of out-of-line definition of '" + u.print(as<Fn>(*e).parent->type) +
                                         "::" + u.operators.nameOf(as<Fn>(*e)) +
                                         "' differs from that in the declaration");
        add(e, own);
        if (f->is_definition)
          return addDefinition(as<Fn>(*e), *f, c.inner);
        // An error in this declaration is none of the class.
        auto &known = as<Fn>(*e);
        if (update(known) && (is_member || d.is_templated) && checkExceptions(known, *own, *cx.errors) && is_member)
          checkConstexpr(cx, known, *f);
        return true;
      }
    }
    ArgList args;
    if (f->qualified() && f->qualified()->has_args &&
        !u.templates.explicitArgs(cx, found, f->qualified()->args(), args))
      return false;
    for (Decl *e : found)
      if (e = targetOf(e); e->kind == DeclKind::Template)
        if (Fn *g = u.deduction.fromType(cx, as<Tmpl>(*e), args, own->type, /*is_declaration=*/true)) {
          check_access(*e, naming);
          const Decl *const named = g->instance && g->instance->from ? static_cast<const Decl *>(g->instance->from) : g;
          befriend(*named);
          friends.push_back(const_cast<Decl *>(named));
          return true;
        }
    if (!f->qualified() || (!s && (f->qualified()->mask & ~UsesFrame)))
      return true;
    return no_match(*scope);
  }
  DeclScope *const scope = u.lookup.scopeOf(d.scope);
  Fn *made = createFunction(u, cx, const_cast<FunctionTree &>(*f), c.inner, scope);
  made->is_hidden = true, made->order = s->order;
  if (!typed(*made))
    return false;
  Fn *known = is_own ? find_in_class(*made) : as<Fn>(findUnseen(*made));
  for (Symbol *o = s->scope ? s->scope->find(s->name) : s; o && !known && !is_own; o = o->prev)
    if (!o->is_templated && o->kind == SymbolKind::Function && (o->entity || o->order < s->order))
      if (Decl *e = u.lookup.entityOf(cx, *o); e && isSame(as<Fn>(*e), *made))
        known = as<Fn>(e);
  if (!known) {
    u.unseen.emplace(made->name, made);
    add(made, made);
    return true;
  }
  if (!checkSameResult(cx, *known, *made))
    return false;
  if (!check_again(*known))
    return true;
  add(known, made);
  checkExceptions(*known, *made, *cx.errors);
  return !f->is_definition || known->is_defined || addDefinition(*known, *f, c.inner);
}

// Whether the class is the same without the member function.
static bool isPlain(const FunctionTree &f) {
  const Specifiers &s = *f.specifiers;
  return f.function_kind == FunctionKind::Plain && f.op != Tok::Equal && !s.is_virtual && !f.is_override &&
         !f.is_final && !f.is_defaulted && f.asm_name().empty() && f.attributes().empty() && s.attributes.empty();
}

// The names of the virtual functions of all bases.
static void addVirtualNames(const Record &r, std::vector<const Identifier *> &names) {
  for (const BaseClass &b : r.bases) {
    if (!b.record->is_dynamic)
      continue;
    for (const Function *f : b.record->virtual_functions)
      if (f->function_kind != FunctionKind::Destructor && std::ranges::find(names, f->name) == names.end())
        names.push_back(f->name);
    addVirtualNames(*b.record, names);
  }
}

void Declarations::completeArguments(std::span<const TemplateArg> args) {
  SmallVector<std::span<const TemplateArg>> lists{args};
  // A type can name the same specialization exponentially often.
  DenseSet<const Class *> seen;
  while (!lists.empty())
    for (const TemplateArg &a : lists.pop_back_val()) {
      if (a.kind == TemplateArg::Pack)
        lists.push_back(a.elements());
      if (a.kind != TemplateArg::Type || !a.type->isRecord())
        continue;
      Class &c = as<Class>(*a.type->record);
      // std::unique_ptr<R> needs no R, but what asks for it can: R goes first all the same. A complete specialization
      // has seen to its arguments.
      if (c.instance && !c.is_complete) {
        if (seen.insert(&c).second)
          lists.push_back(c.instance->args);
      } else if (!Classes::isInTemplate(c)) {
        completeUnlessTyping(c);
      }
    }
}

void Declarations::completeLookedInto(const Class &c, const ClassTree &definition) {
  const uint32_t depth = Templates::depthOf(u.templates.templateOf(*c.instance->from));
  for (const DeclTree *m : definition.members) {
    if (m->kind != DeclTreeKind::Typedef)
      continue;
    const TypeTree &type = *as<TypedefTree>(m)->type;
    const NameTree *const scope = type.kind == TypeTreeKind::Name ? type.name->scope() : nullptr;
    const Symbol *const s = scope && !scope->isQualified() && !scope->has_args ? scope->symbol : nullptr;
    if (!s || s->kind != SymbolKind::TypeParam || s->depth != depth || s->slot >= c.instance->args.size())
      continue;
    const TemplateArg &a = c.instance->args[s->slot];
    if (a.kind == TemplateArg::Type && a.type->isRecord())
      if (Class &argument = as<Class>(*a.type->record); argument.instance && !argument.is_complete)
        completeUnlessTyping(argument);
  }
}

bool Declarations::isTypingMember(const Class &c) {
  return c.completed == State::Unknown &&
         std::ranges::any_of(u.members_in_progress, [&](const auto &m) { return m.parent == &c; });
}

bool Declarations::complete(Class &c) {
  if (c.is_complete || c.completed == State::Known || !c.tree)
    return c.is_complete;
  if (isTypingMember(c))
    return ++num_unfinished, false;
  completeInstance(Templates::classAround(c.scope));
  if (c.is_complete || c.completed != State::Unknown)
    return c.is_complete;
  // As where every class is completed at its definition, before anything can ask for the specialization. Not within the
  // completion of a class, as one of the arguments can have a member of it:
  //   struct A { Ptr<B> b; };   struct B { A a; };
  // Nor while the type of a member alias or function is computed, as an argument can have a friend with that type.
  if (c.instance && c.completed == State::Unknown && !num_completing && !num_typing_members) {
    completeArguments(c.instance->args);
    if (c.is_complete)
      return true;
  }
  num_unfinished += c.completed == State::InProgress;
  if (c.is_open || c.completed != State::Unknown || !u.templates.chooseDefinition(c))
    return false;
  ClassTree *const t = c.tree->definition;
  // A class in an instance has the depth of that.
  const Class *instance = &c;
  while (instance && !instance->instance)
    instance = Templates::classAround(instance->scope);
  if (instance && (instance->instance->depth > Templates::max_depth || u.isStackLow()))
    return c.completed = State::Failed, u.templates.failDepth(u.loud, c.loc);
  if (!t || !t->is_read)
    return ++num_unfinished, false;
  // The same for an argument that a member alias looks into: completing `c` completes it, and it can name a member that
  // `c` declares behind the alias.
  if (c.instance && c.instance->from && c.instance->pattern == c.instance->from && !num_completing) {
    completeLookedInto(c, *t);
    if (c.is_complete || c.completed != State::Unknown)
      return c.is_complete;
  }
  if (!completeBases(c)) {
    if (c.bases_known == State::Failed)
      c.completed = State::Failed;
    return false;
  }
  const Unit::Analysis analysis(u, c, c.request);
  c.completed = State::InProgress, c.is_being_defined = true;
  const Restore counting(num_completing, num_completing + 1);
  c.is_final = t->is_final, c.is_class_keyword = t->key == Tok::Class;
  Scratch scratch;
  Cx cx = contextOf(c, scratch.state, u.loud);
  if (c.instance)
    cx.instance_depth = std::max(cx.instance_depth, c.instance->depth);
  c.definition_loc = cx.loc(t->extent);
  Attributes attrs;
  u.type_trees.attributesOf(cx, t->attributes(), attrs);
  if (t != c.tree && !c.instance && !checkTags(cx, c.abi_tags, attrs.abi_tags, cx.loc(t->extent)))
    return c.is_being_defined = false, c.completed = State::Failed, false;
  if (!attrs.abi_tags.empty())
    c.abi_tags = attrs.abi_tags;
  if (attrs.is_internal)
    c.linkage = Linkage::Internal;
  c.is_not_instantiated |= attrs.is_not_instantiated;
  // An explicit instantiation has said it already.
  if (!(c.instance && c.instance->has_type_visibility))
    u.templates.setVisibility(c, attrs, c.instance && c.instance->is_explicit_specialization);

  const bool is_in_template = Classes::isInTemplate(c);
  // [temp.inst]/3 leaves the members of a class for a use, but those of a local class are made with the function.
  const bool checks_members = !is_in_template || (c.is_local && !c.is_open && !c.instance && !c.is_lambda);
  std::vector<Field *> fields;
  std::vector<Fn *> functions;
  SmallVector<const Decl *> friends;
  auto fail = [&] {
    c.is_being_defined = false, c.completed = State::Failed;
    return false;
  };
  // Without a member that has an error the class goes on. False if that was the last one to look for.
  auto go_on = [&] {
    if (c.name && u.hasErrors())
      u.broken_classes.insert(c.name->name), t->has_broken_member = true;
    return cx.errors->goOn();
  };
  // Then only what names a plain function needs it.
  const bool skips_plain = u.waitsAt(cx.loc(t->extent));
  // These may override something without a word.
  std::vector<const Identifier *> virtual_names;
  if (is_in_template && !c.is_open && !c.is_named_in && !c.made_by_guide && !skips_plain && u.options.reads_all) {
    c.is_named_in = true;
    u.instances.push(&c);
  }
  if (skips_plain && t->inner) {
    addVirtualNames(c, virtual_names);
    for (const Identifier *name : virtual_names)
      t->inner->find(name);
    if (!virtual_names.empty())
      u.joinMembers(*t);
  }
  for (DeclTree *m : t->members) {
    if (cx.failed() && !go_on())
      return fail();
    if (skips_plain && m->kind == DeclTreeKind::Function && isPlain(*as<FunctionTree>(m)) &&
        std::ranges::find(virtual_names, m->name) == virtual_names.end())
      continue;
    if (m->kind == DeclTreeKind::Friend) {
      if (!addFriend(cx, c, *as<FriendTree>(m), friends))
        go_on();
      continue;
    }
    if (m->kind == DeclTreeKind::StaticAssert) {
      if (!u.stmts.staticAssert(cx, *as<StaticAssertTree>(m)))
        go_on();
      continue;
    }
    if (m->kind == DeclTreeKind::Using) {
      const auto &use = *as<UsingTree>(m);
      const bool is_constructor = use.target->function_kind == FunctionKind::Constructor;
      if (!is_constructor && u.diags.sources.isSystem(cx.loc(m->extent)))
        continue;
      auto inherit = [&](const Cx &one) {
        QualType type;
        if (!u.lookup.scopeType(one, *use.target, type) || !checkUsing(one, c, use, type))
          return false;
        return !is_constructor || !type || !type->isRecord() ||
               u.classes.inheritConstructors(one, c, as<Class>(*type->record), one.loc(m->extent));
      };
      if ((use.is_expansion ? !u.exprs.expand(cx, *use.target, inherit) : !inherit(cx)) ||
          (!is_constructor && is_in_template && !c.is_open && !checkUsingInInstance(cx, c, use)))
        go_on();
      continue;
    }
    if (m->kind == DeclTreeKind::Template && is_in_template && !c.is_open &&
        !u.templates.checkOuterParams(cx, as<TemplateTree>(m)->params))
      go_on();
    if (m->kind == DeclTreeKind::Template && m->symbol && m->symbol->prev && !is_in_template &&
        !as<TemplateTree>(m)->is_specialization)
      if (Decl *const d = u.lookup.memberAt(c, *m->symbol); d && d->kind == DeclKind::Template)
        checkOverload(cx, c, as<Tmpl>(*d), *m->symbol);
    if (!m->symbol || m->kind == DeclTreeKind::Template)
      continue;
    // The member that this declares, and not a class of somewhere else.
    if (!m->symbol->scope || m->symbol->scope->owner != t)
      continue;
    Decl *d = u.lookup.memberAt(c, *m->symbol);
    if (!d) {
      if (!cx.failed() && !u.hasErrors())
        cx.fail(cx.loc(m->extent), "a member of '" + u.print(c.type) + "' has an error");
      continue;
    }
    switch (d->kind) {
    case DeclKind::Field:
      // Its type can name something with an error.
      if (!d->type->is_dependent || c.is_open) {
        fields.push_back(as<Field>(d));
        // The type of a member function can name what is in it.
        if (fields.back()->is_anonymous)
          c.fields = u.arena.copy(std::span<Field *const>(fields));
      } else
        cx.errors->silence();
      if (checks_members && as<FieldDecl>(d)->tree->style != InitStyle::None)
        u.unchecked.push(d);
      break;
    case DeclKind::Function: {
      auto &f = as<Fn>(*d);
      if (!typed(f))
        continue;
      if (m->symbol->prev && !is_in_template && !checkOverload(cx, c, f, *m->symbol))
        continue;
      if (f.is_defaulted && !checkDefaulted(cx, f)) {
        // An explicit instantiation must not make the body of void operator=(const S &) = default;.
        f.checked = State::Failed;
        continue;
      }
      if (f.function_kind == FunctionKind::Destructor)
        c.destructor = &f;
      if (!f.is_static_member)
        functions.push_back(&f);
      else if (!u.classes.findOverridden(cx, f))
        go_on();
      // It is instantiated with the class, also if its definition comes later.
      if (f.attrs.used && !f.is_deleted && is_in_template && !c.is_open && !c.made_by_guide &&
          u.deduction.satisfiesConstraints(f))
        u.client.first_uses.push_back(&f);
      if (as<FunctionTree>(m)->is_definition && !f.is_defaulted && !f.is_deleted) {
        if (!f.attrs.rare->asm_name.empty())
          u.addDefinition(f);
        if (Emission::isRoot(f) && !is_in_template)
          u.client.first_uses.push_back(&f);
        if (checks_members)
          u.unchecked.push(&f);
      } else if (!is_in_template && hasLateOperand(*as<FunctionTree>(m))) {
        u.unchecked.push(&f);
      }
      break;
    }
    case DeclKind::Variable: {
      auto &v = as<Var>(*d);
      if (!typed(v))
        continue;
      if (u.unit.written && !c.is_open)
        u.unit.written->static_members[&c].push_back(&v);
      // An instance of the class has the initializers of its variables that are not inline.
      if (v.tree->style != InitStyle::None && (!is_in_template || (!v.is_inline && !c.made_by_guide)))
        u.unchecked.push(&v);
      // Its initializer runs even if nothing uses it.
      if (v.is_inline && !v.is_constexpr && !(v.type.isConst() && v.type->isArithmetic()) && !is_in_template)
        u.client.first_uses.push_back(&v);
      break;
    }
    case DeclKind::Record:
      if (checks_members && as<ClassTree>(m)->is_definition)
        complete(as<Class>(*d));
      break;
    case DeclKind::Enum:
      // [temp.inst]/3: that of a scoped enumeration is only instantiated when something needs it.
      if ((!is_in_template || (!c.is_open && !as<EnumTree>(m)->is_scoped)) && as<EnumTree>(m)->is_definition)
        complete(as<EnumDecl>(*d));
      break;
    case DeclKind::Typedef:
      if (!c.is_open || as<TypedefTree>(m)->unnamed)
        typed(as<Alias>(*d));
      break;
    default:
      break;
    }
  }
  c.friends = u.arena.copy(std::span<const Decl *const>(friends));
  c.is_being_defined = false;
  if (!is_in_template)
    declareSpecializations(c);
  if ((cx.failed() && !go_on()) || !(u.options.lang.isCXX() ? u.classes.finish(cx, c, fields, functions, attrs)
                                                            : u.classes.finishC(cx, c, fields, attrs)))
    return fail();
  if (attrs.transparent_union && c.is_union)
    c.is_transparent_union = true;
  c.may_alias |= attrs.may_alias;
  c.completed = State::Known;
  if (!checkRepeated(cx, c, t->repeated))
    return fail();
  return c.is_complete;
}

// Why an enumeration with the underlying type `old` cannot be declared again with `given`, or "".
std::string Declarations::underlyingError(QualType given, QualType old) {
  if (!given || !old || given->is_dependent)
    return {};
  if (!given->isBuiltinInteger() || given->isBitInt())
    return (given->isBitInt() ? "'" : "non-integral type '") + u.print(given) + "' is an invalid underlying type";
  return old->is_dependent || given->canonical == old->canonical
             ? ""
             : "enumeration redeclared with different underlying type '" + u.print(given) + "' (was '" + u.print(old) +
                   "')";
}

// The type of an enumeration with values from `min` to `max` and without a fixed type. `is_short`: the smallest one.
static TypeKind underlyingKind(__int128 min, __int128 max, bool is_short) {
  if (min < 0)
    return is_short && min >= INT8_MIN && max <= INT8_MAX     ? TypeKind::SChar
           : is_short && min >= INT16_MIN && max <= INT16_MAX ? TypeKind::Short
           : min >= INT32_MIN && max <= INT32_MAX             ? TypeKind::Int
                                                              : TypeKind::Long;
  return is_short && max <= UINT8_MAX    ? TypeKind::UChar
         : is_short && max <= UINT16_MAX ? TypeKind::UShort
         : max <= UINT32_MAX             ? TypeKind::UInt
                                         : TypeKind::ULong;
}

bool Declarations::complete(EnumDecl &e, const Cx *block) {
  if (e.completed == State::Known || !e.tree)
    return true;
  if (e.completed != State::Unknown)
    return false;
  u.readDefinitions(e.tree);
  const EnumTree *const t = e.tree->definition;
  // The parser is still in it.
  if (!t || (t->enumerators.empty() && t->inner && t->inner->count))
    return false;
  if (u.isStackLow())
    return u.templates.failDepth(u.loud, e.loc);
  completeInstance(Templates::classAround(e.scope));
  if (e.completed != State::Unknown)
    return e.completed == State::Known;
  e.completed = State::InProgress;
  e.slots = u.arena.array<Decl *>(t->enumerators.size());
  Scratch scratch;
  Cx cx = contextIn(u, *t, e.env, &scratch.state, u.loud);
  if (block)
    cx.this_type = u.operators.thisTypeIn(*block), scratch.state.lambda = block->state->lambda;
  e.definition_loc = cx.loc(t->extent);
  Attributes attrs;
  u.type_trees.attributesOf(cx, t->attributes(), attrs);
  if (!u.options.lang.isCXX())
    return completeC(cx, e, *t, attrs);
  if (t != e.tree && e.is_fixed && t->underlying && (t->underlying->mask || e.tree->underlying->mask))
    if (const std::string message = underlyingError(u.type_trees.of(cx, *t->underlying), e.underlying);
        !message.empty())
      return cx.fail(cx.loc(t->extent), message), e.completed = State::Failed, false;
  const QualType fixed = e.is_fixed ? e.underlying : QualType();
  __int128 value = -1, min = 0, max = 0;
  std::vector<EnumConstant *> constants;
  QualType type = fixed ? fixed : u.types.intType();
  auto fail = [&](SourceLoc loc, std::string message) {
    if (!cx.failed())
      cx.fail(loc, std::move(message));
    for (EnumConstant *c : constants)
      c->type = e.type;
    return e.completed = State::Failed, false;
  };
  // Whether the value is not known yet, as behind one that depends on a template parameter.
  bool is_open = false;
  for (const EnumeratorTree *k : t->enumerators) {
    const SourceLoc loc = cx.loc(k->extent);
    const std::string name(k->name->name);
    ++value;
    if (k->value)
      is_open = Expressions::isDependent(cx, k->value->mask);
    // As for clang, one with an error has the value behind the one before it.
    if (k->value && Expressions::isDependent(cx, k->value->mask)) {
      value = k->value->mask & HasError ? value : 0;
    } else if (k->value) {
      const SourceLoc at = cx.loc(k->value->extent);
      // The definition of a scoped enumeration is only instantiated when something needs it, and sees all members. So
      // does a definition outside of the class.
      const bool is_in_class = !e.is_scoped && !t->qualified();
      const TypingMember in_progress(u, is_in_class ? Templates::classAround(e.scope) : nullptr, k->symbol);
      const NodeId whole = u.exprs.check(cx, *k->value);
      const QualType from = whole == Bad ? QualType() : cx.typeOf(whole);
      NodeId n = whole;
      if (fixed && from && from->isReal() && !from->isInteger())
        n = cx.fail(at, "conversion from '" + u.print(from) + "' to '" + u.print(fixed) +
                            "' is not allowed in a converted constant expression");
      else if (n != Bad)
        // enum E : T: the conversion to any T keeps the value, as it must not narrow.
        n = fixed && !fixed->is_dependent ? u.init.convertCopy(cx, fixed, n, "converting to", at)
                                          : u.operators.contextualInteger(cx, n);
      if (__int128 known = 0, given = 0;
          n != Bad && (fixed ? u.constants.constantInteger(cx, n, known) : u.constants.foldedInteger(cx, n, known))) {
        value = known;
        if (fixed && from->isInteger() && u.options.lang.isCXX() &&
            !u.diags.sources.ignores(NarrowingConversions, at) && u.constants.constantInteger(cx, whole, given) &&
            given != known)
          n = cx.fail(at, "enumerator value evaluates to " + std::to_string((long long)given) +
                              ", which cannot be narrowed to type '" + u.print(fixed) + "'");
      } else if (n != Bad) {
        u.constants.failTo(cx, at,
                           fixed ? "enumerator value is not a constant expression"
                                 : "expression is not an integral constant expression");
        n = Bad;
      }
      if (n == Bad && !cx.errors->goOn())
        return fail(loc, "enumerator value for '" + name + "' is not an integer constant");
      if (n != Bad && !fixed)
        type = cx.typeOf(n)->isEnum() ? cx.typeOf(n)->enumeration->underlying : cx.typeOf(n).unqualified();
    } else if (!fixed && !type->is_dependent && __int128(wrap(value, type)) != value) {
      const bool is_unsigned = !isSigned(type);
      type = u.types.get(value <= INT32_MAX                   ? TypeKind::Int
                         : value <= UINT32_MAX && is_unsigned ? TypeKind::UInt
                         : value > INT64_MAX                  ? TypeKind::ULong
                                                              : TypeKind::Long);
    } else if (fixed && !fixed->is_dependent && __int128(wrap(value, fixed)) != value) {
      cx.fail(loc, "enumerator value " + std::to_string((long long)value) +
                       " is not representable in the underlying type '" + u.print(fixed) + "'");
      if (!cx.errors->goOn())
        return fail(loc, {});
      value = wrap(value, fixed);
    }
    min = std::min(min, value), max = std::max(max, value);
    auto *c = u.create<EnumConstant>(DeclKind::EnumConstant, loc, k->name, type);
    c->value = value;
    if (u.references && !is_open)
      u.references->noteValue(*k, value);
    c->scope = e.is_scoped ? &e.members : e.scope;
    c->access = e.is_scoped ? Access::Public : e.access;
    constants.push_back(c);
    e.slots[k->index] = c;
    noteUnavailable(cx, *c, e, *k);
  }
  if (!fixed) {
    if (max > (min < 0 ? __int128(INT64_MAX) : __int128(UINT64_MAX)))
      cx.fail(e.loc, "no integral type can represent all the enumerator values");
    const TypeKind kind = underlyingKind(min, max, attrs.packed || u.options.lang.short_enums);
    e.underlying = u.types.get(kind);
    // An unsigned type only holds values that a signed one has as well: then that is what it is promoted to.
    const TypeKind promoted = kind < TypeKind::Int || (kind == TypeKind::UInt && max <= INT32_MAX) ? TypeKind::Int
                              : kind == TypeKind::ULong && max <= INT64_MAX                        ? TypeKind::Long
                                                                                                   : kind;
    e.promoted = u.types.get(promoted);
  }
  for (EnumConstant *c : constants)
    c->type = e.type;
  if (attrs.align)
    e.align = attrs.align;
  e.is_complete = true;
  e.constants = u.arena.copy(std::span<const EnumConstant *const>(constants.data(), constants.size()));
  e.completed = State::Known;
  return true;
}

// An enumerator is as its enumeration.
void Declarations::noteUnavailable(const Cx &cx, const EnumConstant &c, const EnumDecl &e, const EnumeratorTree &t) {
  if (t.attributes().empty() && u.operators.unavailable.empty())
    return;
  Attributes attrs;
  u.type_trees.tagsOf(cx, t.attributes(), attrs);
  if (const auto it = u.operators.unavailable.find(&e); it != u.operators.unavailable.end() && !attrs.unavailable)
    attrs.unavailable = it->second;
  u.operators.noteUnavailable(c, attrs);
}

bool Declarations::completeC(const Cx &cx, EnumDecl &e, const EnumTree &t, const Attributes &attrs) {
  const QualType fixed = e.is_fixed ? e.underlying : QualType();
  __int128 value = -1, min = 0, max = 0;
  std::vector<EnumConstant *> constants;
  QualType type = fixed ? e.type : u.types.intType();
  for (const EnumeratorTree *k : t.enumerators) {
    const SourceLoc loc = cx.loc(k->extent);
    ++value;
    if (k->value) {
      const NodeId n = u.nodes.rvalue(cx, u.exprs.check(cx, *k->value));
      ConstantValue v;
      if (n == Bad || k->value->mask & HasError)
        return e.completed = State::Failed, false;
      if (!cx.typeOf(n)->isInteger() || !u.constants.foldInteger(cx, n, v)) {
        cx.fail(loc, "the value of '" + std::string(k->name->name) + "' is not an integer constant expression");
        return e.completed = State::Failed, false;
      }
      value = v.bits;
      // clang accepts the negative ones of the same size for an unsigned type.
      const __int128 own = fixed ? wrap(value, fixed) : value;
      if (own != value && !(value < 0 && value >= -(__int128(1) << (widthOf(fixed) - 1)))) {
        cx.fail(cx.loc(k->value->extent),
                "enumerator value is not representable in the underlying type '" + u.print(fixed) + "'");
        return e.completed = State::Failed, false;
      }
      value = own;
      // Until the end the constant has the type of the expression, or int if that holds it.
      if (!fixed)
        type = value >= INT32_MIN && value <= INT32_MAX ? u.types.intType() : cx.typeOf(n);
    } else if (!fixed && __int128(wrap(value, type)) != value) {
      type = u.types.get(isSigned(type) && value <= INT64_MAX ? TypeKind::Long : TypeKind::ULong);
    } else if (fixed && __int128(wrap(value, fixed)) != value) {
      cx.fail(loc, "enumerator value " + std::to_string((long long)value) +
                       " is not representable in the underlying type '" + u.print(fixed) + "'");
      return e.completed = State::Failed, false;
    }
    min = std::min(min, value), max = std::max(max, value);
    auto *c = u.create<EnumConstant>(DeclKind::EnumConstant, loc, k->name, type);
    c->value = value, c->scope = e.scope;
    if (u.references)
      u.references->noteValue(*k, value);
    constants.push_back(c);
    e.slots[k->index] = c;
    noteUnavailable(cx, *c, e, *k);
  }
  if (!fixed) {
    const TypeKind kind = underlyingKind(min, max, attrs.packed || u.options.lang.short_enums);
    e.underlying = u.types.get(kind);
    Attributes own = attrs;
    if (!attrs.mode.empty())
      e.underlying = u.type_trees.applyAttributes(cx, e.underlying, own, e.loc);
    // Constants that do not all fit in int have the type of the enumeration.
    if (min < INT32_MIN || max > INT32_MAX)
      for (EnumConstant *c : constants)
        c->type = u.options.lang.standard == LangOptions::C23 ? e.type : u.types.get(kind);
  }
  if (attrs.align)
    e.align = attrs.align;
  e.is_complete = true;
  e.constants = u.arena.copy(std::span<const EnumConstant *const>(constants.data(), constants.size()));
  e.completed = State::Known;
  return checkRepeated(cx, e, t.repeated);
}

//===----------------------------------------------------------------------===//
// Bodies and initializers
//===----------------------------------------------------------------------===//

void Declarations::checkPattern(FunctionTree &t) {
  Symbol *const s = t.symbol;
  if (!s || !s->scope || t.is_checked || u.diags.sources.isChecked(u.tokens[t.base + t.extent.at].loc))
    return;
  Cx cx;
  cx.errors = &u.loud, cx.base = &u.tokens[t.base];
  Decl *d = nullptr;
  if (s->scope->kind == Scope::Class) {
    Class *const c = u.lookup.classOfTree(cx, *as<ClassTree>(s->scope->owner));
    d = c ? u.lookup.memberAt(*c, *s) : nullptr;
  } else if (s->scope->kind == Scope::Namespace && !s->is_templated) {
    d = u.lookup.entityOf(cx, *s);
  }
  if (d && d->kind == DeclKind::Template)
    d = u.templates.typed(as<Tmpl>(*d)) ? as<Tmpl>(*d).function : nullptr;
  if (!d || d->kind != DeclKind::Function || !typed(as<Fn>(*d)) || as<Fn>(*d).checked != State::Unknown)
    return;
  isNoexcept(as<Fn>(*d));
  checkBody(as<Fn>(*d), /*is_pattern=*/true);
}

void Declarations::checkPattern(ClassTree &t) {
  if (u.diags.sources.isChecked(u.tokens[t.base + t.extent.at].loc))
    return;
  Cx outer;
  outer.errors = &u.loud, outer.base = &u.tokens[t.base];
  Class *const c = u.lookup.classOfTree(outer, t);
  for (const DeclTree *const m : t.members) {
    if (u.loud.has_failed && !u.loud.goOn())
      return;
    if (m->kind == DeclTreeKind::Template && c && c->is_open && m->symbol && m->symbol->prev &&
        !as<TemplateTree>(m)->is_specialization)
      if (Decl *const d = u.lookup.memberAt(*c, *m->symbol); d && d->kind == DeclKind::Template)
        checkOverload(outer, *c, as<Tmpl>(*d), *m->symbol);
    const bool is_other = m->kind == DeclTreeKind::Using || m->kind == DeclTreeKind::Template;
    Decl *const d = c && c->is_open && m->symbol && m->name && !is_other ? u.lookup.memberAt(*c, *m->symbol) : nullptr;
    if (!d)
      continue;
    Scratch scratch;
    Cx cx = contextIn(u, *m, c->inner, &scratch.state, u.loud);
    cx.is_discarded = true;
    auto check_all = [&](std::span<ExprTree *const> init) {
      for (const ExprTree *e : init)
        if (u.exprs.check(cx, *e) == Bad)
          return;
    };
    if (m->kind == DeclTreeKind::Typedef && d->kind == DeclKind::Typedef) {
      typed(as<Alias>(*d));
    } else if (m->kind == DeclTreeKind::Variable && d->kind == DeclKind::Variable) {
      if (typed(as<Var>(*d)))
        check_all(as<VariableTree>(m)->init);
    } else if (m->kind == DeclTreeKind::Field && d->kind == DeclKind::Field) {
      cx.initialized_object = u.nodes.opaque(cx, u.types.pointerTo(c->type), d->loc);
      // Only a constructor needs the value of a consteval function.
      cx.is_immediate = true;
      check_all(as<VariableTree>(m)->init);
    } else if (m->kind == DeclTreeKind::Function && d->kind == DeclKind::Function && typed(as<Fn>(*d))) {
      if (m->symbol->prev && !checkOverload(cx, *c, as<Fn>(*d), *m->symbol))
        continue;
      // Only a call needs the value of a consteval function in a default argument.
      cx.is_immediate = true;
      for (const ParamTree *p : as<FunctionTree>(m)->params)
        check_all(p->init);
      isNoexcept(as<Fn>(*d));
    }
  }
}

void Declarations::completeInstance(Class *c) {
  if (c && c->tree && c->tree->is_templated && !num_completing)
    completeUnlessTyping(*c);
}

void Declarations::completeUnlessTyping(Class &c) {
  if (!isTypingMember(c))
    complete(c);
}

// A parameter that can change does not keep the size of its object.
static bool hasConstSized(const Cx &cx, const Fn &f, const FunctionTree &t) {
  if (!t.type->function->num_sizes || f.params.size() != t.params.size())
    return true;
  for (size_t i = 0; i != f.params.size(); ++i)
    if (sizeAttribute(*t.params[i]) && !(f.params[i]->type->isPointer() && f.params[i]->type.isConst()))
      return cx.failTo(cx.loc(t.params[i]->extent),
                       "pass_object_size attribute only applies to constant pointer arguments");
  return true;
}

bool Declarations::checkBody(Fn &f, bool is_pattern) {
  if (f.checked == State::Known)
    return true;
  if (u.isStackLow())
    return u.templates.failDepth(u.loud, f.loc);
  u.readDefinitions(f.tree);
  if (f.checked != State::Unknown || !typed(f) || (f.tree && !f.is_condition && !update(f)))
    return false;
  // A constraint in the class can need the function.
  if (f.parent && !f.is_condition && !(is_pattern && as<Class>(f.parent)->is_open) &&
      !isTypingMember(as<Class>(*f.parent)) && !complete(as<Class>(*f.parent)) && !f.parent->is_complete &&
      !f.parent->is_lambda && !(as<Class>(f.parent)->completed == State::InProgress && as<Class>(f.parent)->env))
    return false;
  if (f.checked != State::Unknown)
    return f.checked == State::Known;
  if (f.is_deleted)
    return false;
  const Unit::Analysis analysis(u, f, f.request);
  if (f.is_defaulted || f.inherited() || (!f.tree && f.parent && f.parent->is_lambda))
    return u.classes.synthesizeBody(f) && (u.checkUnused(f), true);
  const auto [t, env] = u.templates.definitionOf(f);
  if (!t)
    return false;
  const Unit::BodyReader reader(u, *t, is_pattern);
  if (!t->body)
    return false;
  if (f.attrs.needs_extension) {
    u.loud.unsupported(f.loc, "attribute 'target'");
    return false;
  }
  if (!f.is_defined && !addDefinition(f, *t, env))
    return false;
  f.checked = State::InProgress;
  f.is_body_parsed = f.is_body_pending = true;
  auto body = std::make_unique<Body>();
  BodyState state{*body, &f};
  Frame *const frame = createFrame(u, *t, &f);
  if (f.is_condition)
    frame->tree = u.condition_trees.at(&f);
  const Cx outer = contextOf(f, t, env, frame, state, u.loud);
  Cx cx = outer;
  cx.is_discarded = is_pattern;
  if (t->order)
    cx.order = t->order;
  const bool is_plain = t->order && !t->is_templated && !is_pattern;
  // An instance of the operator() of a generic lambda sees what the code that instantiates it sees.
  const bool is_call_in_place = f.parent && f.parent->is_lambda && f.instance;
  const uint32_t outer_seen =
      std::exchange(u.seen_order, is_plain ? t->order : is_call_in_place ? u.seen_order : Unit::sees_all);
  f.body_loc = cx.loc(t->body->extent);
  // Most tokens have less than one node.
  body->nodes.reserve((t->body->extent.last - t->body->extent.first) * 3 / 4 + 16);
  if (body->scopes.empty())
    body->scopes.push({0, 0});
  const bool is_ready = cx.instance_depth > Templates::max_depth
                            ? (u.templates.failDepth(u.loud, f.loc), false)
                            : u.options.lang.isCXX() || parametersInC(cx, f, *t, *frame);
  const NodeId root = is_ready && hasConstSized(cx, f, *t) ? u.stmts.functionBody(cx, f, *t) : Bad;
  u.seen_order = outer_seen;
  for (const auto &[v, type] : std::views::reverse(state.outside_bounds))
    v->type = type;
  f.is_body_pending = false;
  f.checked = root == Bad ? State::Failed : State::Known;
  if (root == Bad)
    return u.failed_bodies.push_back(std::move(body)), false;
  if (is_pattern)
    return true;
  t->is_checked = !state.has_discarded;
  u.setBody(f, std::move(body));
  u.checkUnused(f);
  return true;
}

bool Declarations::result(Fn &f, const Cx &cx, SourceLoc loc) {
  if (!typed(f))
    return false;
  if (!f.has_deduced_result || !u.init.containsAuto(f.type.element()))
    return true;
  if (!f.is_body_pending)
    checkBody(f);
  num_unfinished += u.init.containsAuto(f.type.element());
  if (f.checked == State::Failed)
    cx.follow(loc, "function '" + u.operators.nameOf(f) + "' has an error");
  else if (u.init.containsAuto(f.type.element()) && !cx.failed())
    cx.fail(loc,
            "function '" + u.operators.nameOf(f) + "' with deduced return type cannot be used before it is defined");
  return !u.init.containsAuto(f.type.element());
}

bool Declarations::isNoexcept(const Function &function) {
  Fn &f = as<Fn>(const_cast<Function &>(function));
  if (!typed(f))
    return false;
  if (f.type.isNoexcept() || f.attrs.nothrow)
    return true;
  const FunctionTree *t = f.inherited() ? nullptr : f.tree;
  while (t && !t->type->function->noexcept_value)
    t = t->next_declaration();
  if (!t || f.exception_known != State::Unknown)
    return u.classes.isImplicitNoexcept(f);
  if (u.isStackLow())
    return u.templates.failDepth(u.loud, f.loc);
  completeInstance(as<Class>(f.parent));
  if (f.exception_known != State::Unknown)
    return f.type.isNoexcept();
  f.exception_known = State::InProgress, f.is_exception_known = true;
  u.classes.createThis(f);
  Scratch scratch;
  scratch.state.function = &f;
  const Cx cx = contextOf(f, t, f.env, frameFor(f, *t), scratch.state, u.loud).unevaluated();
  const ExprTree &condition = *t->type->function->noexcept_value;
  const uint32_t before = num_unfinished;
  const std::optional<bool> value =
      Expressions::isDependent(cx, condition.mask) ? std::optional(false) : u.exprs.noexceptValue(cx, condition);
  // While the type of an earlier member is computed, the condition may not find the members behind it.
  if (value && num_unfinished != before) {
    f.exception_known = State::Unknown, f.is_exception_known = false;
    return *value;
  }
  f.exception_known = value ? State::Known : State::Failed;
  if (value && *value)
    f.type = u.types.method(f.type, f.type->method_quals, f.type->ref_qualifier, true);
  return value && *value;
}

QualType Declarations::typeOf(const Function &f) {
  if (u.types.has_noexcept_types && Classes::hasOpenNoexcept(f))
    isNoexcept(f);
  return f.type;
}

// The frame in which the names of a declaration are those of the parameters of the function.
Frame *Declarations::frameFor(Fn &f, const FunctionTree &t) {
  if (f.frame && f.frame->tree == &t)
    return f.frame;
  makeParameters(f);
  Frame *const frame = createFrame(u, t, &f);
  size_t index = 0, num_packs = 0;
  for (const ParamTree *p : t.params) {
    Decl *d = nullptr;
    if (p->is_pack && num_packs < f.packs().size()) {
      index += f.packs()[num_packs]->elements.size();
      d = f.packs()[num_packs++];
    } else if (index < f.params.size()) {
      d = f.params[index++];
    }
    if (p->symbol)
      frame->slots[p->symbol->slot] = d;
  }
  return frame;
}

uint32_t Unit::placeOf(const DeclTree &t, bool sees_class) const {
  if (t.is_templated || !t.symbol)
    return sees_all;
  const DeclTree *cls = nullptr;
  for (const Scope *s = t.scope; sees_class && s && s->kind == Scope::Class; s = s->parent)
    cls = s->owner;
  // The symbol has the order of the first declaration; a redeclaration can be far behind it.
  const uint32_t order = cls                    ? as<ClassTree>(cls)->end_order
                         : t.symbol->tree == &t ? t.symbol->order
                                                : 0;
  return order ? order : sees_all;
}

NodeId Declarations::defaultArgument(const Cx &outer, Fn &f, size_t param, SourceLoc loc) {
  if (f.inherited())
    return defaultArgument(outer, as<Fn>(*f.inherited()), param, loc);
  makeParameters(f);
  Variable &p = *f.params[param];
  // The number of its declaration: packs in front of it have several parameters.
  size_t index = 0, number = 0;
  if (f.tree && f.tree->type->function->named)
    number = param;
  else if (f.tree)
    for (size_t num_packs = 0; number != f.tree->params.size(); ++number) {
      const bool is_pack = f.tree->params[number]->is_pack && num_packs < f.packs().size();
      if (!is_pack && index == param)
        break;
      index += is_pack ? f.packs()[num_packs++]->elements.size() : 1;
    }
  const FunctionTree *t = f.tree;
  while (t && (number >= t->params.size() || t->params[number]->style == InitStyle::None))
    t = t->next_declaration();
  if (!t && f.primary())
    return defaultArgument(outer, const_cast<Fn &>(*f.primary()), param, loc);
  if (!t)
    return outer.fail(loc, "missing argument");
  const ParamTree &tree = *t->params[number];
  if (tree.symbol && tree.symbol->is_broken)
    return outer.errors->silence(), Bad;
  if (tree.init.empty())
    return outer.fail(loc, "default argument is used before the class is complete");
  completeInstance(as<Class>(f.parent));
  if (p.is_evaluating)
    return outer.fail(loc, "recursive evaluation of a default argument");
  p.is_evaluating = true;
  const uint32_t place = u.placeOf(*t, /*sees_class=*/true);
  const Restore seen(u.seen_order, place);
  Cx cx = contextOf(f, t, f.env, frameFor(f, *t), *outer.state, *outer.errors);
  cx.order = place;
  cx.is_unevaluated = outer.is_unevaluated, cx.is_immediate = outer.is_immediate;
  cx.is_discarded = outer.is_discarded;
  cx.default_loc = outer.default_loc ? outer.default_loc : loc;
  cx.is_default_argument = true, cx.default_of = &p;
  cx.instance_depth = std::max(cx.instance_depth, outer.instance_depth);
  const Errors::Default written(*cx.errors, loc, cx.loc(tree.init[0]->extent));
  NodeId value = u.exprs.check(cx, *tree.init[0]);
  if (value != Bad)
    value = u.init.convertCopy(cx, p.type, value, "passing to a parameter of type", loc);
  p.is_evaluating = false;
  // Only the first use reports it.
  if (value == Bad && tree.symbol && !t->is_templated && !cx.errors->isQuiet())
    tree.symbol->is_broken = true;
  return value;
}

bool Declarations::checkDefaultArguments(const Cx &cx, Fn &f) {
  for (size_t i = 0; f.tree && i != std::min(f.tree->params.size(), f.type->params.size()); ++i) {
    const ParamTree &p = *f.tree->params[i];
    if (p.is_pack)
      break;
    if (p.init.empty())
      continue;
    Attempt attempt(cx);
    attempt.cx.errors = cx.errors, attempt.cx.is_unevaluated = false;
    if (defaultArgument(attempt.cx, f, i, contextIn(u, *f.tree, nullptr, nullptr, u.loud).loc(p.extent)) == Bad)
      return false;
  }
  return true;
}

NodeId Declarations::fieldInitializer(const Cx &outer, FieldDecl &f, SourceLoc loc) {
  const VariableTree &t = *f.tree;
  const auto &c = as<Class>(*f.scope->owner);
  if (f.has_error || (f.tree->symbol && f.tree->symbol->is_broken))
    return outer.errors->silence(), Bad;
  if (t.init.empty() || f.is_evaluating)
    return outer.fail(loc, "default member initializer for '" + std::string(f.name ? f.name->name : "") +
                               "' needed within definition of enclosing class outside of member functions");
  Cx cx = outer;
  cx.env = c.inner, cx.base = &u.tokens[t.base];
  cx.access_class = &c, cx.is_instance = t.is_templated;
  cx.pack_index = c.pack_index;
  // The program reads it again for each constructor.
  cx.default_loc = outer.default_loc ? outer.default_loc : loc;
  cx.is_default_argument = false, cx.default_of = &f;
  const uint32_t place = u.placeOf(t, /*sees_class=*/true);
  const Restore seen(u.seen_order, place);
  cx.order = place;
  QualType type = f.type;
  const Errors::Default written(*cx.errors, loc, cx.loc(t.init[0]->extent));
  f.is_evaluating = true;
  const NodeId value = u.exprs.initializer(cx, type, t.style, t.init, loc, t.type);
  f.is_evaluating = false;
  f.has_error = value == Bad && !cx.errors->isQuiet();
  // The ranking of candidates ignores narrowing, so checkUnused has to look at the initializer again.
  f.is_checked |= value != Bad && !outer.is_ranking_list;
  return value;
}

void Declarations::checkUnused(Decl &d) {
  // Errors in it need not be looked for.
  const SourceLoc loc = d.loc ? d.loc
                        : d.kind == DeclKind::Function && as<Fn>(d).tree
                            ? u.tokens[as<Fn>(d).tree->base + as<Fn>(d).tree->extent.at].loc
                            : 0;
  const bool is_trusted = u.diags.sources.isChecked(loc);
  Scratch scratch;
  Cx cx;
  // What an unused initializer uses is not used.
  cx.state = &scratch.state, cx.errors = &u.loud, cx.is_discarded = true;
  switch (d.kind) {
  case DeclKind::Field: {
    auto &f = as<FieldDecl>(d);
    if (is_trusted || f.is_checked || f.tree->init.empty())
      return;
    cx.initialized_object = u.nodes.opaque(cx, u.types.pointerTo(as<Class>(f.scope->owner)->type), f.loc);
    // [class.mem.general]: only a constructor needs the value of a consteval function.
    cx.is_immediate = true;
    fieldInitializer(cx, f, f.loc);
    return;
  }
  case DeclKind::Variable: {
    auto &v = as<Var>(d);
    // The declaration of an explicit specialization that followed has no initializer.
    const bool is_special = v.instance && v.instance->is_explicit_specialization;
    if (v.initialized == State::Unknown && (v.is_noted ? u.emission.hasDefinition(v) : !is_trusted && !is_special))
      initialize(v);
    return;
  }
  case DeclKind::Function: {
    auto &f = as<Fn>(d);
    if (is_trusted && !f.is_noted)
      return;
    if (f.tree && !f.tree->is_templated && f.tree->type->function->noexcept_value) {
      isNoexcept(f);
      if (u.loud.has_failed && !u.loud.goOn())
        return;
    }
    // Only a call needs the value of a consteval function in a default argument.
    cx.is_immediate = true;
    for (const FunctionTree *t = f.tree; t && !f.tree->is_templated && f.typed == State::Known;
         t = t->next_declaration()) {
      // void g() { const int n = 1; void f(int = n); } is checked there. Nothing keeps the body of g.
      if (t->scope && t->scope->kind == Scope::Block)
        continue;
      for (size_t i = 0; i != std::min(t->params.size(), f.type->params.size()); ++i)
        if (!t->params[i]->is_pack && !t->params[i]->init.empty()) {
          defaultArgument(cx, f, i, contextIn(u, *t, nullptr, nullptr, u.loud).loc(t->params[i]->extent));
          if (u.loud.has_failed && !u.loud.goOn())
            return;
        }
    }
    if (f.checked == State::Unknown && f.tree && f.tree->definition && (f.is_noted || !f.is_defaulted) &&
        !(f.instance && f.instance->is_extern && !f.is_inline) && u.deduction.satisfiesConstraints(f))
      checkBody(f);
    u.emission.freeBody(f);
    return;
  }
  default:
    return;
  }
}

bool Declarations::needBody(Fn &f) {
  // checkUnused() can have freed it before the initializer of a variable turned out to need the function.
  if (!f.body && f.checked == State::Known)
    f.checked = State::Unknown;
  return f.body || (checkBody(f) && f.body);
}

// Whether a class within `c`, at any depth, is being completed.
static bool isCompletingMember(const Class &c) {
  return std::ranges::any_of(c.slots, [&](const Decl *d) {
    return d && d != &c && d->kind == DeclKind::Record &&
           (as<Class>(d)->completed == State::InProgress || isCompletingMember(*as<Class>(d)));
  });
}

bool Declarations::initialize(Var &v) {
  if (v.initialized == State::Known || !v.tree || v.is_local)
    return true;
  u.readDefinitions(v.tree);
  if (v.initialized != State::Unknown || !typed(v) || !update(v))
    return false;
  if (u.isStackLow())
    return u.templates.failDepth(u.loud, v.loc);
  const VariableTree *t = v.tree;
  while (t && t->style == InitStyle::None)
    t = t->next_declaration();
  // Without one: the definition, if there is any.
  if (!t)
    for (const VariableTree *d = v.tree; d; d = d->next_declaration())
      if (d->specifiers->storage != Storage::Extern && (!v.is_static_member || d->qualified() || v.is_inline))
        t = d;
  if (!t)
    return true;
  // What the class declares can need the value, and functions that the initializer calls need the class. But while a
  // member class is being completed, whose array bound can be what needs the value, the class cannot be: a field of it
  // would be incomplete.
  if (Class *const c = v.is_static_member ? Templates::classAround(v.scope) : nullptr;
      c && !isTypingMember(*c) && !isCompletingMember(*c)) {
    complete(*c);
    if (v.initialized != State::Unknown)
      return v.initialized == State::Known;
  }
  const Unit::Analysis analysis(u, v, v.request);
  v.initialized = State::InProgress;
  const uint32_t place = u.placeOf(*t, /*sees_class=*/false);
  const Restore seen(u.seen_order, place);
  Body &globals = u.unit.globals;
  if (globals.scopes.empty())
    globals.scopes.push({0, 0});
  BodyState state{globals};
  state.is_shared = true;
  Cx cx = contextIn(u, *t, v.env, &state, u.loud);
  cx.order = place;
  if (v.instance)
    cx.instance_depth = std::max(cx.instance_depth, v.instance->depth);
  cx.initialized_variable = &v;
  auto fail = [&] { return v.initialized = State::Failed, false; };
  const Specifiers &spec = *t->specifiers;
  const SourceLoc loc = cx.loc(t->extent);
  const Errors::Default written(u.loud, v.loc, loc);
  // Naming a member does not complete its class.
  if (cx.instance_depth > Templates::max_depth)
    return u.templates.failDepth(u.loud, loc), fail();
  QualType type = v.type;
  NodeId value = u.exprs.initializer(cx, type, t->style, t->init, loc, t->type);
  if (value != Bad && value != NodeId::None)
    value = u.init.fullExpression(cx, value);
  if (value == Bad || cx.failed()) {
    u.setBroken(v.is_constexpr || u.init.containsAuto(v.type) ? v.name : nullptr);
    return fail();
  }
  const QualType declared = std::exchange(v.type, type);
  if (u.references)
    u.references->noteType(t, type);
  if (value != NodeId::None && Nodes::isOpen(cx, value))
    return v.initialized = State::Known, true;
  if (type != declared && !u.type_trees.checkAlignas(cx, *t, type))
    return fail();
  if (type != declared && !v.instance) {
    if (const std::pair key(&spec, v.env); std::exchange(deduced_in, key) != key)
      deduced = {};
    if (!u.init.checkSameAuto(cx, deduced, declared, *t, type))
      return fail();
  }
  if (!u.options.lang.isCXX()) {
    v.setFlexibleEnd(state.flexible_end, u.arena);
    if (!v.is_constexpr && value != NodeId::None && !u.constants.foldStatic(cx, value))
      return fail();
    v.init = value, v.body = &globals;
    v.initialized = State::Known;
    return !v.is_constexpr || u.constants.checkConstant(cx, v) || fail();
  }
  const bool is_in_class = v.is_static_member && !t->qualified();
  if (!is_in_class || v.is_inline) {
    if (!u.nodes.requireComplete(cx, type, loc, "variable has incomplete type") ||
        (type->isRecord() && !u.classes.checkConcrete(cx, type, loc, "variable")))
      return fail();
    const QualType element = elementOf(type);
    if (element->isRecord() && !v.attrs.no_destroy &&
        !u.classes.useDestructor(cx, *element->record, loc, type->isArray() ? "temporary of type" : "variable of type"))
      return fail();
  }
  v.init = value, v.body = &globals;
  v.initialized = State::Known;
  // `constinit` can be at another declaration of the variable.
  bool is_constinit = spec.is_constinit || v.attrs.is_constinit;
  for (const VariableTree *d = v.tree; d; d = d->next_declaration())
    is_constinit |= d->specifiers->is_constinit;
  if ((v.is_constexpr || is_constinit) && !u.constants.checkConstant(cx, v))
    return fail();
  if (is_in_class && !v.is_inline && !v.is_constexpr && type->isInteger() && !u.constants.checkInClass(cx, v))
    return fail();
  if (!u.emission.checkThread(cx, v, spec))
    return fail();
  return true;
}

//===----------------------------------------------------------------------===//
// Declarations of the file, in the order of the source
//===----------------------------------------------------------------------===//

// Whether `e` is an alias already where its body or value `t` is.
template <typename E> static bool definesAlias(Unit &u, const E &e, const DeclTree &t) {
  if (e.attrs.rare->alias.empty())
    return false;
  const std::string name = "'" + std::string(e.name->name) + "'";
  u.loud.report(u.tokens[t.base + t.extent.at].loc,
                e.tree == &t ? "definition " + name + " cannot also be an alias" : "redefinition of " + name);
  return true;
}

// The function is "inline", or what else is only emitted for a use, and has a body now.
void Declarations::noteInline(Fn &f) {
  Class *const c = f.parent ? &as<Class>(*f.parent) : nullptr;
  // Arm: one that turns out to be inline does not decide where the virtual table goes.
  if (u.options.target.isMacOS() && f.is_inline && c && c->key_function == &f) {
    const Function *next = nullptr;
    for (const Function *v : c->virtual_functions)
      if (v->parent == c && !v->is_pure && !v->is_inline && (!next || v->order < next->order))
        next = v;
    c->key_function = next;
  }
  // A file that defines the key function has it and the tables, for files that see only the class. Whether it is one
  // is known when the class is complete.
  const bool may_be_seen = c && f.linkage != Linkage::Internal && !Classes::isInTemplate(*c);
  if (may_be_seen && !c->is_complete && c->tree &&
      (f.is_virtual || f.is_override || f.is_final || !c->tree->bases.empty()))
    completeUnlessTyping(*c);
  if (may_be_seen && c->key_function == &f)
    u.key_functions.push(&f);
  else if (Emission::isRoot(f) && !(c && c->instance))
    u.client.first_uses.push_back(&f);
}

// The function has a body now.
void Declarations::define(Fn &f, const FunctionTree &t) {
  // Completion checks a body only if a deduced type or a constant needs it.
  if (u.cursor)
    return;
  // Of a class with an error.
  if (f.function_kind == FunctionKind::Destructor && !f.parent)
    return u.loud.follow(f.loc, "destructor must be a non-static member function");
  if (t.is_deleted)
    return;
  if (t.is_defaulted) {
    Scratch scratch;
    const SourceLoc loc = u.tokens[t.base + t.extent.at].loc;
    if (!f.parent && f.function_kind == FunctionKind::Operator)
      u.classes.checkDefaultedComparison(contextOf(f, scratch.state, u.loud), f, loc);
    if (u.loud.has_failed)
      return;
    // Outside of the class it is a definition that other files do not have.
    u.classes.finishDefaultedLater(contextOf(f, scratch.state, u.loud), f, loc);
    if (f.is_deleted)
      return;
    if (f.is_inline)
      return noteInline(f);
    f.is_linkonce = false;
    emit(f);
    return;
  }
  if (definesAlias(u, f, t))
    return;
  if (!u.options.lang.isCXX())
    return defineC(f);
  if (!f.is_inline || !f.attrs.rare->asm_name.empty())
    u.addDefinition(f);
  if (!f.is_inline && !(f.attrs.is_target && f.linkage == Linkage::Internal)) {
    if (checkBody(f) && u.emission.isEmittedAtOnce(f))
      emit(f);
  } else {
    noteInline(f);
  }
  // What instances have is checked with the template; an explicit specialization is in none.
  const bool is_in_instance =
      f.parent && Classes::isInTemplate(*f.parent) && !(f.instance && f.instance->is_explicit_specialization);
  if ((f.checked == State::Unknown || hasLateOperand(t)) && !is_in_instance)
    u.unchecked.push(&f);
}

void Declarations::defineC(Fn &f) {
  // GNU: a definition replaces an "extern inline" one of gnu_inline, and no other.
  const bool replaces = f.is_available_externally && (u.options.gnu89_inline || f.attrs.gnu_inline);
  if ((f.checked != State::Unknown || f.is_deferred) && !replaces)
    return u.loud.report(f.loc, "redefinition of '" + std::string(f.name->name) + "'");
  if (replaces) {
    f.is_available_externally = false;
    u.deferred.shrink(uint32_t(std::remove(u.deferred.begin(), u.deferred.end(), &f) - u.deferred.begin()));
    delete std::exchange(f.body, nullptr);
    f.checked = State::Unknown;
  } else {
    u.addDefinition(f);
  }
  // Most of the many functions for single instructions are not used.
  const bool waits =
      (f.attrs.is_target || f.attrs.always_inline) && f.linkage == Linkage::Internal && !Emission::isRoot(f);
  if (!waits && !checkBody(f))
    return;
  // Whether it is external is known at the end of the file: a later declaration may say so.
  f.is_available_externally = u.emission.isInlineOnly(f);
  if (waits || !u.emission.isEmittedAtOnce(f)) {
    f.is_deferred = true;
    // A definition that replaces one of gnu_inline has its own place.
    u.definition_orders[&f] = u.num_orders;
    u.noteOrder();
    u.deferred.push(&f);
    return;
  }
  if (u.hasErrors())
    return;
  f.is_emitted = true;
  std::unique_ptr<Body> own(std::exchange(f.body, nullptr));
  u.client.define(f, *own);
}

void Declarations::defineC(Var &v, const VariableTree &t) {
  auto fail_again = [&] {
    u.loud.report(u.tokens[t.base + t.extent.at].loc, "redefinition of '" + std::string(v.name->name) + "'");
  };
  if (t.style != InitStyle::None) {
    if (definesAlias(u, v, t))
      return;
    if (v.is_defined && !v.is_tentative)
      return fail_again();
    if (!initialize(v))
      return;
    v.is_defined = true, v.is_tentative = false;
    u.addDefinition(v);
  } else if (t.specifiers->storage == Storage::Extern || !v.attrs.rare->alias.empty()) {
    if (!v.attrs.rare->alias.empty())
      u.addDefinition(v);
  } else if (!v.is_defined) {
    v.is_defined = true;
    // In C23, "thread_local int i;" is a definition.
    v.is_tentative = v.tls == TLSKind::None || !u.since(LangOptions::C23);
    if (!v.is_tentative && v.type->isArray() && v.type->is_unbounded)
      return u.loud.report(v.loc, "definition of variable with array type needs an explicit size or an initializer");
    u.addDefinition(v);
  } else if (v.tls != TLSKind::None && u.since(LangOptions::C23)) {
    fail_again();
  }
}

void Declarations::define(Var &v, const VariableTree &t) {
  // register unsigned long sp asm("rsp"); names a register, and there is no object to define.
  if (t.specifiers && t.specifiers->storage == Storage::Register) {
    if (v.storage != Storage::Register || t.asm_name() != "rsp" || u.options.target.isAArch64() ||
        t.style != InitStyle::None || !(v.type->isInteger() || v.type->isPointer()) || sizeOf(v.type) != 8)
      u.unsupported(v.loc, "variable in a register");
    return;
  }
  if (!u.options.lang.isCXX())
    return defineC(v, t);
  const bool has_init = t.style != InitStyle::None;
  if (!has_init) {
    if (t.specifiers->storage == Storage::Extern || !v.attrs.rare->alias.empty()) {
      if (!v.attrs.rare->alias.empty())
        u.addDefinition(v);
      return;
    }
    // "template <> int F<char>::n;" only declares.
    if (v.is_static_member && v.instance && v.instance->is_explicit_specialization && !v.is_inline)
      return;
    // The definition of a member that has its initializer in the class.
    if (v.is_static_member && (v.is_inline || (v.tree != &t && v.tree->style != InitStyle::None))) {
      if (!v.is_inline) {
        v.is_defined = true;
        if (initialize(v))
          u.addDefinition(v);
      } else if (v.is_used) {
        u.client.first_uses.push_back(&v);
      }
      return;
    }
  }
  if (definesAlias(u, v, t))
    return;
  if (v.is_defined) {
    u.loud.report(u.tokens[t.base + t.extent.at].loc, "redefinition of '" + std::string(v.name->name) + "'");
    return;
  }
  if (initialize(v))
    u.emission.defineStatic({}, v, v.loc, nullptr);
}

// A union without a name, whose symbol has the name of the first member.
void Declarations::declareAnonymousUnion(const Cx &cx, VariableTree &t, DeclScope *scope) {
  const SourceLoc loc = cx.loc(t.extent);
  const QualType type = u.type_trees.of(cx, *t.type);
  if (!type || !u.nodes.requireComplete(cx, type, loc, "variable has incomplete type"))
    return;
  if (!type->isRecord() || !type->record->is_union) {
    cx.fail(loc, "anonymous structs and classes must be class members");
    return;
  }
  bool is_valid = true;
  if (t.specifiers->storage != Storage::Static && !Classes::isInternalScope(scope)) {
    cx.fail(loc, "anonymous unions at namespace or global scope must be declared 'static'");
    is_valid = false;
  }
  if (t.anonymous_members.empty())
    return;
  Var *v = u.create<Var>(DeclKind::Variable, loc, t.anonymous_members[0]->name, type);
  v->typed = State::Known, v->initialized = State::Known;
  v->scope = scope, v->linkage = Linkage::Internal;
  const NodeId value = u.init.initializeDefault(cx, type, loc);
  if (value == Bad) {
    v->initialized = State::Failed;
    is_valid = false;
  } else {
    v->init = value, v->body = &cx.body();
    if (is_valid)
      u.emission.defineStatic(cx, *v, loc, nullptr);
  }
  for (Symbol *s : t.anonymous_members) {
    const NodeId part = u.nodes.member(cx, u.nodes.reference(cx, v, loc), s->name, false, loc);
    if (part == Bad)
      continue;
    Var *alias = u.create<Var>(DeclKind::Variable, loc, s->name, cx.typeOf(part));
    alias->typed = alias->initialized = State::Known;
    alias->ownRare(u.arena).alias = part, alias->body = &cx.body(), alias->scope = scope;
    s->entity = alias;
  }
}

// Whether an attribute defines or keeps something.
static bool hasDefiningAttribute(const FunctionTree &f) {
  static constexpr std::string_view names[] = {"alias",  "constructor", "destructor", "ifunc",
                                               "retain", "used",        "weakref"};
  for (const AttributeTrees list : {f.attributes(), f.specifiers ? f.specifiers->attributes : AttributeTrees(),
                                    f.type ? f.type->attributes() : AttributeTrees()})
    for (const AttributeTree &a : list) {
      std::string_view name = a.name ? a.name->name : "";
      if (name.starts_with("__") && name.ends_with("__") && name.size() > 4)
        name = name.substr(2, name.size() - 4);
      if (std::ranges::find(names, name) != std::end(names))
        return true;
    }
  return false;
}

// Whether something in the class has to be emitted although nothing uses it.
static bool hasRoot(const ClassTree &c) {
  return std::ranges::any_of(c.members, [](const DeclTree *m) {
    if (m->kind == DeclTreeKind::Class)
      return hasRoot(*as<ClassTree>(m));
    if (m->kind == DeclTreeKind::Function)
      return hasDefiningAttribute(*as<FunctionTree>(m));
    const Specifiers *s = m->kind == DeclTreeKind::Variable ? as<VariableTree>(m)->specifiers : nullptr;
    return s && s->is_inline;
  });
}

// Whether nothing happens if nobody ever uses the name.
bool Declarations::mayWait(const DeclTree &t) const {
  if (!u.options.lang.isCXX() || !u.options.lazy_declarations || !t.symbol || t.symbol->entity || t.is_templated ||
      !u.client.isInHeader(u.tokens[t.base + t.extent.at].loc))
    return false;
  switch (t.kind) {
  case DeclTreeKind::Function: {
    const auto &f = *as<FunctionTree>(&t);
    const Specifiers *s = f.specifiers;
    if (f.qualified() || (f.is_definition && !(s && (s->is_inline || s->is_constexpr || s->is_consteval ||
                                                     s->storage == Storage::Static))))
      return false;
    return !hasDefiningAttribute(f);
  }
  case DeclTreeKind::Variable: {
    const auto &v = *as<VariableTree>(&t);
    return t.name && v.specifiers && !v.qualified() &&
           (v.specifiers->is_constexpr || (v.specifiers->storage == Storage::Extern && v.style == InitStyle::None));
  }
  case DeclTreeKind::Class:
    return !as<ClassTree>(&t)->qualified() && !hasRoot(*as<ClassTree>(&t));
  case DeclTreeKind::Enum:
  case DeclTreeKind::Typedef:
    return true;
  default:
    return false;
  }
}

// template <> of all parameters.
void Declarations::specialize(const Cx &cx, TemplateTree &tree, DeclScope *scope) {
  Decl *d = u.templates.declareSpecialization(cx, tree, scope);
  if (!d || cx.failed())
    return;
  if (u.references)
    u.references->specialize(*tree.pattern, *d);
  if (d->kind == DeclKind::Function) {
    const FunctionTree &f = *as<FunctionTree>(tree.pattern);
    if (f.is_definition)
      define(as<Fn>(*d), f);
  } else if (d->kind == DeclKind::Variable) {
    define(as<Var>(*d), *as<VariableTree>(tree.pattern));
  } else if (d->kind == DeclKind::Record && scope->kind != DeclScope::Class &&
             as<ClassTree>(tree.pattern)->is_definition && !u.num_readers) {
    complete(as<Class>(*d));
  }
}

void Declarations::declareSpecializations(Class &c) {
  const ClassTree *const tree = c.tree && c.tree->definition ? c.tree->definition : c.tree;
  // The parser can still add some.
  while (tree && !c.is_open && c.num_specializations < tree->specializations.size()) {
    TemplateTree &t = *tree->specializations[c.num_specializations++];
    BodyState state{u.unit.globals};
    state.is_shared = true;
    specialize(contextOf(c, state, u.loud), t, &c.members);
  }
}

void Declarations::declare(DeclTree &t) {
  // An explicit specialization has a list without parameters, which does not count.
  if (t.is_templated || u.loud.has_failed)
    return;
  if (mayWait(t)) {
    // What needs the members of a class completes it.
    if (t.kind != DeclTreeKind::Class)
      u.waiting[t.symbol].push_back(&t);
    if (u.options.reads_all && !u.diags.sources.isChecked(u.tokens[t.base + t.extent.at].loc))
      u.unnamed.push(&t);
    return;
  }
  Body &globals = u.unit.globals;
  if (globals.scopes.empty())
    globals.scopes.push({0, 0});
  BodyState state{globals};
  state.is_shared = true;
  const Cx cx = contextIn(u, t, nullptr, &state, u.loud);
  DeclScope *const scope = u.lookup.scopeOf(t.scope);
  switch (t.kind) {
  case DeclTreeKind::StaticAssert: {
    Scratch scratch;
    Cx own = cx;
    own.state = &scratch.state;
    u.stmts.staticAssert(own, *as<StaticAssertTree>(&t));
    return;
  }
  case DeclTreeKind::Using:
    checkUsing(cx, *as<UsingTree>(&t));
    return;
  case DeclTreeKind::Asm:
    u.unit.assembler.push_back(as<AsmTree>(&t)->text);
    return;
  case DeclTreeKind::Binding:
    u.stmts.bind(cx, *as<BindingTree>(&t), NodeId::None, nullptr, scope);
    return;
  case DeclTreeKind::Instantiation:
    u.templates.instantiate(cx, *as<InstantiationTree>(&t));
    return;
  case DeclTreeKind::Template: {
    auto &tree = *as<TemplateTree>(&t);
    if (tree.is_member_specialization)
      return u.templates.specializeMember(cx, tree);
    // checkPattern() looks at definitions.
    const FunctionTree *const f =
        tree.pattern && tree.pattern->kind == DeclTreeKind::Function ? as<FunctionTree>(tree.pattern) : nullptr;
    if ((tree.has_class_param || (f && (!f->is_definition || f->function_kind == FunctionKind::Literal)) ||
         (tree.pattern && tree.pattern->kind == DeclTreeKind::Variable)) &&
        u.options.reads_all && !u.diags.sources.isChecked(cx.loc(t.extent)))
      u.unnamed.push(&t);
    if (tree.is_specialization && tree.params.empty())
      specialize(cx, tree, scope);
    return;
  }
  case DeclTreeKind::Variable:
    if (!t.name)
      return declareAnonymousUnion(cx, *as<VariableTree>(&t), scope);
    break;
  case DeclTreeKind::Class:
  case DeclTreeKind::Enum:
  case DeclTreeKind::Typedef:
  case DeclTreeKind::Function:
    break;
  default:
    return;
  }

  const NameTree *const special = t.kind == DeclTreeKind::Enum ? as<EnumTree>(&t)->qualified() : nullptr;
  Decl *d = t.symbol ? u.lookup.entityOf(cx, *t.symbol, special ? special->in() : nullptr) : nullptr;
  if (!d) {
    if (!cx.failed() && !u.hasErrors())
      cx.fail(cx.loc(t.extent), "the declaration has an error");
    return;
  }
  // A type that has waited is completed when somebody needs that: now something in it may be in progress.
  if (u.num_readers && (d->kind == DeclKind::Record || d->kind == DeclKind::Enum || d->kind == DeclKind::Typedef))
    return;
  switch (d->kind) {
  case DeclKind::Record:
    if (t.kind == DeclTreeKind::Class && as<ClassTree>(&t)->is_definition && !complete(as<Class>(*d)) && !cx.failed() &&
        !u.hasErrors())
      cx.fail(d->loc, "the class '" + u.print(d->type) + "' has an error");
    return;
  case DeclKind::Enum:
    if (t.kind == DeclTreeKind::Enum && as<EnumTree>(&t)->is_definition)
      complete(as<EnumDecl>(*d));
    return;
  case DeclKind::Typedef:
    typed(as<Alias>(*d));
    return;
  case DeclKind::Function: {
    auto &f = as<Fn>(*d);
    const auto &tree = *as<FunctionTree>(&t);
    if (!typed(f) || !update(f))
      return;
    f.is_hidden = false;
    if (tree.is_definition)
      return define(f, tree);
    if (!f.attrs.rare->alias.empty())
      u.addDefinition(f);
    if (hasLateOperand(tree))
      u.unchecked.push(&f);
    return;
  }
  case DeclKind::Variable: {
    auto &v = as<Var>(*d);
    if (!typed(v) || !update(v)) {
      // Its value and the next declarator can have errors of their own.
      const auto &tree = *as<VariableTree>(&t);
      if (v.typed == State::Failed && u.loud.has_failed && u.loud.goOn() && tree.style == InitStyle::Copy)
        u.exprs.check(cx, *tree.init[0]);
      return;
    }
    v.is_hidden = false;
    define(v, *as<VariableTree>(&t));
    return;
  }
  default:
    return;
  }
}
} // namespace lamvil::front
