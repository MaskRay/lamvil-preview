//===- Lookup.cpp - From names to entities --------------------------------===//
#include "Front/Unit.h"

namespace lamvil::front {
Identifier *Lookup::special(std::string_view name) { return &u.identifiers.get(name); }

static ClassTree *definitionOf(const Class &c) { return c.tree && c.tree->definition ? c.tree->definition : c.tree; }

static bool isOf(const Class &c, const DeclTree *tree) {
  return c.tree == tree || (c.tree && c.tree->definition == tree);
}

static bool isParam(const Symbol &s) {
  return s.kind == SymbolKind::TypeParam || s.kind == SymbolKind::ValueParam || s.kind == SymbolKind::TemplateParam;
}

static bool isFunctionLike(const Symbol &s) {
  if (s.kind != SymbolKind::Template)
    return s.kind == SymbolKind::Function;
  // Builtin templates have no tree.
  const DeclTree *pattern = s.tree ? as<TemplateTree>(s.tree)->pattern : nullptr;
  return pattern && pattern->kind == DeclTreeKind::Function;
}

static bool isTag(const Symbol &s) { return s.kind == SymbolKind::Class || s.kind == SymbolKind::Enum; }

// Of a declaration that names a type or a template of types.
static bool isTypeDecl(Decl *d) {
  d = targetOf(d);
  if (d->kind != DeclKind::Template)
    return isTypeLikeDecl(d);
  const auto kind = as<Template>(d)->template_kind;
  return kind == Template::Class || kind == Template::Alias || kind == Template::Param;
}

//===----------------------------------------------------------------------===//
// Symbols
//===----------------------------------------------------------------------===//

const Env *Lookup::envOf(const Env *env, const Symbol &s) {
  if (isParam(s)) {
    while (env && !(env->kind == Env::Args && env->depth == s.depth))
      env = env->outer;
    return env;
  }
  if (s.is_local && !s.is_injected) {
    while (env && !(env->kind == Env::OfFrame && env->frame->tree == s.function() &&
                    (!env->frame->is_element || env->frame->has(s))))
      env = env->outer;
    return env;
  }
  if (!s.scope || s.scope->kind != Scope::Class)
    return nullptr;
  while (env && !(env->kind == Env::OfClass && isOf(*env->cls, s.scope->owner)))
    env = env->outer;
  return env;
}

// The class that has the symbol of a member.
Class *Lookup::classOfMember(const Cx &cx, const Symbol &s, Class *in) {
  if (in)
    return in;
  if (const Env *env = envOf(cx.env, s))
    return env->kind == Env::OfClass ? env->cls : nullptr;
  return classOfTree(cx, *as<ClassTree>(s.scope->owner));
}

DeclScope *Lookup::scopeOf(const Scope *s) {
  while (s->kind != Scope::Namespace)
    s = s->parent;
  if (s->real())
    s = s->real();
  return s->entity() ? &s->entity()->members : &u.global_names;
}

Class *Lookup::classOfTree(const Cx &cx, const ClassTree &tree) {
  if (TemplateTree *t = tree.tmpl; t && t->is_specialization) {
    if (t->params.empty()) {
      if (!tree.specialized && !t->is_templated) {
        Cx own;
        own.errors = &u.loud, own.base = &u.tokens[t->base];
        u.templates.declareSpecialization(own, *t, scopeOf(t->scope));
      }
      return tree.specialized;
    }
    Decl *primary = targetOf(entityOf(cx, *t->primary));
    if (!primary || primary->kind != DeclKind::Template)
      return nullptr;
    auto &p = as<Tmpl>(*primary);
    u.templates.addPartials(p);
    const auto it =
        std::ranges::find_if(p.partials, [&](const Tmpl *p) { return p->tree == t || p->tree->definition == t; });
    return it != p.partials.end() ? &u.templates.openClass(**it) : nullptr;
  }
  Decl *d = tree.symbol ? entityOf(cx, *tree.symbol) : nullptr;
  if (d && d->kind == DeclKind::Template)
    return &u.templates.openClass(as<Tmpl>(*d));
  return d && d->kind == DeclKind::Record ? as<Class>(d) : nullptr;
}

// using A::operator int; All conversion functions have one name.
bool Lookup::selectConversions(const Cx &cx, const NameTree &n, Found &found) {
  const QualType type = u.type_trees.of(cx, *n.type());
  if (!type || type->is_dependent || found.empty())
    return bool(type);
  const Decl *const owner = found[0]->scope ? found[0]->scope->owner : nullptr;
  auto has_type = [&](Decl *d) {
    d = targetOf(d);
    return d->kind == DeclKind::Function && u.decls.typed(as<Fn>(*d)) && u.overloading.isSame(d->type.element(), type);
  };
  // Templates count only if no function has the type.
  const bool has_function = std::ranges::any_of(found, has_type);
  erase_if(found, [&](Decl *d) { return !has_type(d) && (has_function || targetOf(d)->kind == DeclKind::Function); });
  const Found members = found;
  erase_if(found, [&](Decl *d) { return u.overloading.isHiddenConversion(*d, members); });
  return !found.empty() || cx.followTo(cx.loc(n.extent),
                                       "no member named 'operator " + u.print(type) + "'" +
                                           (owner ? " in '" + u.print(owner->type) + "'" : ""),
                                       {type, owner ? owner->type : QualType()}, /*is_lookup=*/true);
}

Decl *Lookup::create(const Cx &outer, Symbol &s, const Env *env, DeclScope *scope) {
  Cx cx;
  cx.errors = &u.loud, cx.env = env, cx.instance_depth = outer.instance_depth;
  cx.is_instance = s.is_templated;
  cx.access_class = Templates::classAround(scope);
  cx.base = s.tree ? &u.tokens[s.tree->base] : outer.base;
  Decl *d = nullptr;
  if (s.kind == SymbolKind::Using) {
    auto *i = u.create<Import>(DeclKind::Using, s.tree ? cx.loc(s.tree->extent) : 0, s.name, {});
    i->tree = s.tree ? as<UsingTree>(s.tree) : nullptr;
    Found found;
    // Of a base that is only known in an instance.
    if (QualType of; env && env->open && i->tree && !s.target() && scopeType(cx, *i->tree->target, of) && of &&
                     of->is_dependent && !openClassIn(cx, of)) {
      Identifier *const id = const_cast<Identifier *>(i->tree->target->id);
      Decl *open = nullptr;
      if (i->tree->is_typename) {
        auto *a = u.create<Alias>(DeclKind::Typedef, i->loc, s.name, u.types.dependentName(of, id, {}));
        a->typed = State::Known, open = a;
      } else {
        // An object that stands for the member, in no body.
        Scratch scratch;
        Cx own = cx;
        own.state = &scratch.state;
        open = u.init.createLocal(own, u.types.get(TypeKind::Dependent), s.name, i->loc);
      }
      found.push_back(open);
    } else if (QualType of; s.target() && i->tree && i->tree->target->function_kind == FunctionKind::Operator &&
                            scopeType(cx, *i->tree->target, of) && of && of->isRecord()) {
      // The parser does not know the implicit members.
      if (!findMembers(cx, as<Class>(*of->record), s.name, found, i->loc))
        return nullptr;
    } else if (s.target()) {
      add(cx, s.target(), s.target_class(), found);
      if (i->tree && i->tree->target->function_kind == FunctionKind::Conversion &&
          !selectConversions(cx, *i->tree->target, found))
        return nullptr;
    } else if (i->tree) {
      auto find_one = [&](const Cx &c) {
        const NameTree &n = *i->tree->target;
        Found own;
        if (!find(c, n, own, i->tree->may_be_missing) ||
            (n.function_kind == FunctionKind::Conversion && !selectConversions(c, n, own)))
          return false;
        addNew(found, own);
        return true;
      };
      if (i->tree->is_expansion ? !u.exprs.expand(cx, *i->tree->target, find_one) : !find_one(cx))
        return nullptr;
      // The parser does not know the class for "using typename T::type;".
      if (s.access != Access::Public)
        for (const Decl *x : found)
          if (const Class *const of = Templates::classAround(x->scope); of && of->tree)
            definitionOf(*of)->has_hidden_member = true;
    }
    if (found.empty())
      return nullptr;
    i->found = u.arena.copy(std::span<Decl *const>(found));
    i->target = found[0];
    d = i;
  } else if (s.tree) {
    d = u.decls.create(cx, *s.tree, env, scope);
  }
  if (d)
    d->access = s.access, d->order = s.order, d->scope = scope, d->is_hidden = s.is_hidden;
  return d;
}

Decl *Lookup::memberAt(Class &c, Symbol &s) {
  // Before something can make instances.
  if (s.kind == SymbolKind::Template)
    u.decls.declareSpecializations(c);
  if (s.slot >= c.slots.size()) {
    // The parser is still in the class.
    const ClassTree *tree = definitionOf(c);
    const std::span<Decl *> slots = u.arena.array<Decl *>(std::max(tree ? tree->num_slots : 0, s.slot + 1));
    std::ranges::copy(c.slots, slots.begin());
    c.slots = slots;
  }
  if (!c.slots[s.slot]) {
    if (c.completed == State::Unknown && c.instance && c.type->record == &c && !c.is_open && !c.is_named_in && c.tree &&
        u.options.reads_all && !u.diags.sources.isChecked(c.loc)) {
      c.is_named_in = true;
      u.instances.push(&c);
    }
    // "using typename B::T;" in B, and "int x[sizeof(((S *)0)->x)];" in S.
    const Unit::MemberInProgress own{&c, &s};
    const bool can_repeat = s.kind == SymbolKind::Using || s.kind == SymbolKind::Field;
    if (can_repeat && std::ranges::find(u.members_in_progress, own) != u.members_in_progress.end())
      return nullptr;
    if (can_repeat)
      u.members_in_progress.push(own);
    Decl *const d = create({}, s, c.inner, &c.members);
    if (!d && u.hasErrors())
      u.setBroken(s.name);
    if (can_repeat)
      u.members_in_progress.pop();
    // To make it can have needed it.
    if (!c.slots[s.slot])
      c.slots[s.slot] = d;
  }
  return c.slots[s.slot];
}

Decl *Lookup::entityOf(const Cx &cx, Symbol &s, Class *in) {
  if (s.entity)
    return s.entity;
  if (s.kind == SymbolKind::Namespace)
    return s.members()->entity();
  if (s.kind == SymbolKind::Set)
    return entityOf(cx, *s.set()[0], in);
  if (isParam(s)) {
    TemplateArg a;
    return u.templates.argOfParam(cx, s, a) ? u.templates.declarationOf(s.name, a) : nullptr;
  }
  if (s.is_injected)
    return classOfMember(cx, s, in);
  if (s.kind == SymbolKind::Enumerator) {
    const auto &tree = *as<EnumeratorTree>(s.tree);
    Symbol &of = *tree.of->symbol;
    Decl *d = in && of.scope && of.scope->kind == Scope::Class ? memberAt(*in, of) : entityOf(cx, of);
    if (!d || d->kind != DeclKind::Enum)
      return nullptr;
    auto &e = as<EnumDecl>(*d);
    u.decls.complete(e);
    // An explicit specialization has others.
    if (e.tree->definition != tree.of && !u.special_enums.empty()) {
      const auto own = std::ranges::find_if(e.slots, [&](const Decl *k) { return k && k->name == s.name; });
      return own != e.slots.end() ? *own : nullptr;
    }
    return tree.index < e.slots.size() ? e.slots[tree.index] : nullptr;
  }
  if (s.is_local) {
    const Env *env = envOf(cx.env, s);
    // The parser asks for the types that it names.
    if (!env && s.kind == SymbolKind::Using && s.target())
      return entityOf(cx, *s.target(), s.target_class());
    if (!env && cx.env && cx.env->kind == Env::OfFrame && cx.env->frame->is_outline)
      return cx.failTo(0, "unknown type"), nullptr;
    if (!env)
      return nullptr;
    if (!env->frame->has(s))
      return nullptr;
    Decl *&slot = (*env->frame)[s];
    if (env->frame->is_outline) {
      if (!slot && !env->frame->is_hidden)
        u.decls.outlined(cx, s, slot);
      if (!slot)
        cx.failTo(0, "unknown type");
      return slot;
    }
    // Nothing but its first use declares a class that is only named.
    const bool is_elaborated = s.kind == SymbolKind::Class && as<ClassTree>(s.tree)->is_elaborated;
    if (!slot && (s.kind == SymbolKind::Using || is_elaborated))
      slot = create(cx, s, cx.env, nullptr);
    if (!slot && s.kind == SymbolKind::Variable && env->frame->function)
      u.decls.makeParameters(*env->frame->function);
    // C: a tag in a structure or in the parameters of a function belongs to the scope around it.
    if (!slot && !u.options.lang.isCXX() && (s.kind == SymbolKind::Class || s.kind == SymbolKind::Enum))
      slot = u.decls.create(cx, *s.tree, cx.env, nullptr);
    if (!slot || slot->kind != DeclKind::Pack)
      return slot;
    const auto &elements = as<PackDecl>(*slot).elements;
    const bool is_single = cx.pack_index < 0 && elements.size() == 1 && elements[0]->type &&
                           elements[0]->type->kind == TypeKind::PackExpansion;
    if (is_single)
      return elements[0];
    if (cx.pack_index < 0 || size_t(cx.pack_index) >= elements.size())
      return nullptr;
    return elements[cx.pack_index];
  }
  if (s.scope && s.scope->kind == Scope::Class) {
    Class *c = classOfMember(cx, s, in);
    if (!c)
      return nullptr;
    if (c->made_by_guide && c->made_by_guide != c && !in) {
      Found found;
      ownMembers(*c->made_by_guide, s.name, found);
      return found.empty() ? nullptr : found[0];
    }
    if (!s.through())
      return memberAt(*c, s);
    Decl *inner = memberAt(*c, *s.through()->symbol);
    return inner ? entityOf(cx, *s.target(), as<Class>(inner)) : nullptr;
  }
  Space *space = s.scope ? as<Space>(s.scope->entity()) : nullptr;
  DeclScope *scope = space ? &space->members : &u.global_names;
  // A friend of a class template is another one for each instance.
  if (s.is_templated)
    return create(cx, s, cx.env, scope);
  Decl *const d = create(cx, s, nullptr, scope);
  if (!d && u.hasErrors())
    u.setBroken(s.name);
  if (!s.entity)
    s.entity = d;
  if (auto waiting = u.waiting.extract(&s))
    for (DeclTree *t : waiting.mapped())
      u.decls.declare(*t);
  return s.entity;
}

//===----------------------------------------------------------------------===//
// Sets of declarations
//===----------------------------------------------------------------------===//

static void addOnce(Lookup::Found &out, Decl *d) {
  if (d && std::ranges::find(out, d) == out.end())
    out.push_back(d);
}

void Lookup::addNew(Found &out, std::span<Decl *const> decls) {
  out.reserve(out.size() + decls.size());
  for (Decl *d : out)
    d->is_listed = true;
  for (Decl *d : decls)
    if (d && !std::exchange(d->is_listed, true))
      out.push_back(d);
  for (Decl *d : out)
    d->is_listed = false;
}

// Each function has a declaration of its own here: its access is that of the using-declaration.
void Lookup::addImport(const Cx &cx, Symbol &s, Class *in, Found &out) {
  // For the parser there is no frame, which would have the declaration.
  if (s.is_local && s.target() && !envOf(cx.env, s))
    return add(cx, s.target(), s.target_class(), out);
  Decl *d = entityOf(cx, s, in);
  if (!d)
    return;
  if (d->kind != DeclKind::Using)
    return addOnce(out, d);
  auto &i = as<Import>(*d);
  if (i.found.size() <= 1)
    return addOnce(out, &i);
  if (i.each.empty()) {
    SmallVector<Decl *> each;
    for (Decl *f : i.found) {
      auto *one = u.create<UsingDecl>(DeclKind::Using, i.loc, i.name, {});
      one->target = f, one->access = i.access, one->scope = i.scope, one->order = i.order;
      each.push_back(one);
    }
    i.each = u.arena.copy(std::span<Decl *const>(each));
  }
  for (Decl *one : i.each)
    addOnce(out, one);
}

void Lookup::add(const Cx &cx, Symbol *newest, Class *in, Found &out, bool with_hidden) {
  if (newest && !newest->prev && !newest->is_hidden && newest->kind != SymbolKind::Set &&
      newest->kind != SymbolKind::Using)
    return addOnce(out, entityOf(cx, *newest, in));
  // A class or enumeration with the name of a function or an object is hidden by that.
  bool has_function = false, has_object = false;
  for (Symbol *s = newest; s && !has_function; s = s->prev)
    if (with_hidden || !s->is_hidden) {
      has_function = isFunctionLike(*s);
      has_object |=
          s->kind == SymbolKind::Field || s->kind == SymbolKind::Variable || s->kind == SymbolKind::Enumerator;
      // using A::b; struct b {};  or  using A::b; using B::b;
      if (s->kind == SymbolKind::Using && s != newest && (isTag(*newest) || newest->kind == SymbolKind::Using)) {
        Found named;
        addImport(cx, *s, in, named);
        has_object |= !named.empty() && !isTypeDecl(named[0]);
      }
    }
  Found own;
  const bool is_constructor = newest && newest->name == id_ctor;
  for (Symbol *s = newest; s; s = s->prev) {
    // The constructors that a using-declaration names are among the implicit members.
    if (is_constructor && s->kind == SymbolKind::Using)
      continue;
    // The friends of a class template are found through its instances.
    if (s->is_hidden && (!with_hidden || s->is_templated))
      continue;
    if (s->kind == SymbolKind::Set) {
      for (Symbol *e : s->set())
        add(cx, e, in, out, with_hidden);
      return;
    }
    if (isFunctionLike(*s)) {
      Decl *const d = entityOf(cx, *s, in);
      // The newest declaration in a block knows the default arguments of those before it.
      auto is_same = [&](const Decl *o) {
        return o->kind == DeclKind::Function && d->kind == DeclKind::Function &&
               &as<Fn>(o)->entity() == &as<Fn>(d)->entity();
      };
      if (d && (!s->is_local || std::ranges::none_of(own, is_same)))
        own.push_back(d);
      continue;
    }
    if (s->kind == SymbolKind::Using) {
      Found named;
      addImport(cx, *s, in, named);
      const bool is_other = !named.empty() && !hir::isFunctionLike(named[0]);
      if (is_other && (has_function || !own.empty() || (has_object && isTypeDecl(named[0]))))
        continue;
      own.insert(own.end(), named.rbegin(), named.rend());
      if (is_other)
        break;
      continue;
    }
    if (isTag(*s) && (has_function || has_object))
      continue;
    if (own.empty())
      addOnce(own, entityOf(cx, *s, in));
    break;
  }
  // Redeclarations have one entity.
  Found each;
  addNew(each, own);
  std::ranges::reverse(each);
  if (out.empty())
    out = std::move(each);
  else
    addNew(out, each);
}

//===----------------------------------------------------------------------===//
// Members
//===----------------------------------------------------------------------===//

bool Lookup::hasImplicit(const Class &c, const Identifier *id) const {
  return (c.waiting_members && (id == id_ctor || id == id_assign)) ||
         std::ranges::any_of(c.implicit, [&](const Function *f) { return f->name == id && f->parent; });
}

void Lookup::ownMembers(Class &c, const Identifier *id, Found &out) {
  u.templates.chooseDefinition(c);
  const ClassTree *tree = definitionOf(c);
  Symbol *newest = u.findEnumerator(c, id);
  if (!newest && tree && tree->inner)
    newest = tree->inner->find(id);
  if (newest) {
    Cx cx;
    cx.errors = &u.loud, cx.env = c.inner;
    add(cx, newest, &c, out);
  }
  if (c.waiting_members && (id == id_ctor || id == id_assign))
    u.classes.declareWaiting(c);
  for (Function *f : c.implicit)
    if (f->name == id && f->parent)
      addOnce(out, f);
}

bool Lookup::checkPlaceholder(const Cx &cx, const Field &f, SourceLoc loc) {
  const VariableTree *const tree = f.name && f.name->name == "_" ? as<FieldDecl>(f).tree : nullptr;
  const ClassTree *inner = nullptr;
  for (const Scope *s = tree ? tree->scope : nullptr; s && s->kind == Scope::Class; s = s->parent) {
    unsigned num_fields = 0;
    bool is_shown = !inner;
    for (const Symbol *o = s->find(f.name); o; o = o->prev) {
      const ClassTree *const from = o->kind == SymbolKind::Using ? o->through() : nullptr;
      num_fields += from || o->kind == SymbolKind::Field;
      is_shown |= from && from == inner;
    }
    // A named member around an unnamed class does not show its members.
    if (!is_shown)
      break;
    if (num_fields > 1)
      return cx.failTo(loc, "ambiguous reference to placeholder '_', which is defined multiple times");
    inner = as<ClassTree>(s->owner);
  }
  return true;
}

void Lookup::constructorsOf(Class &c, Found &out) {
  ownMembers(c, id_ctor, out);
  for (Tmpl *t : c.inherited_templates)
    addOnce(out, t);
}

bool Lookup::isIn(const Cx &cx, const Class &c) {
  for (const Env *env = cx.env; env; env = env->outer)
    if (env->kind == Env::OfClass && env->cls == &c)
      return true;
  return false;
}

uint32_t Lookup::visibleOrder(const Cx &cx, const Class &c) {
  uint32_t order = ~0u;
  for (const Unit::MemberInProgress &m : u.members_in_progress)
    if (m.parent == &c)
      order = std::min(order, m.symbol->order - 1);
  if (order == ~0u)
    return order;
  bool is_body = false;
  for (const Env *env = cx.env; env; env = env->outer) {
    if (env->kind == Env::OfFrame)
      is_body |= env->frame->function && env->frame->function->typed == State::Known;
    else if (env->kind == Env::OfClass && env->cls == &c)
      return is_body ? ~0u : order;
  }
  return order;
}

void Lookup::search(Class &c, const Identifier *id, bool is_type, SmallVector<Place> &found, const Class *virtual_base,
                    bool *skips_others, uint32_t order) {
  if (!u.templates.chooseDefinition(c))
    return;
  const ClassTree *tree = definitionOf(c);
  Symbol *s = is_type ? nullptr : u.findEnumerator(c, id);
  if (!s && tree && tree->inner)
    s = tree->inner->find(id);
  for (; s && (s->is_hidden || s->order > order); s = s->prev)
    u.decls.num_unfinished += s->order > order;
  if (is_type)
    for (; s; s = s->prev) {
      if (s->kind != SymbolKind::Using) {
        // In "using A = typename X::A;" the second A is that of a base.
        const Decl *const known =
            s->kind == SymbolKind::Typedef && s->slot < c.slots.size() ? c.slots[s->slot] : nullptr;
        if (known && as<Alias>(known)->typed == State::InProgress)
          continue;
        // So is B in "using A = typename X::B; using B = int;", as the instantiation has not come to B.
        if (s->kind == SymbolKind::Typedef && (!known || as<Alias>(known)->typed == State::Unknown) &&
            std::ranges::any_of(c.slots, [&](const Decl *d) {
              return d && d->kind == DeclKind::Typedef && as<Alias>(d)->typed == State::InProgress &&
                     d->order < s->order;
            }))
          continue;
        if (isTag(*s) || s->kind == SymbolKind::Typedef || (s->kind == SymbolKind::Template && !isFunctionLike(*s)))
          break;
      } else if (Decl *d = memberAt(c, *s); !s->through() && d && isTypeDecl(d)) {
        break;
      }
      if (skips_others)
        *skips_others = true;
    }
  // struct t {}; void t();
  if (s && is_type && skips_others && isTag(*s) && s->prev)
    *skips_others = true;
  if (s || (!is_type && hasImplicit(c, id))) {
    // A class can be a subobject of several virtual bases, of which only some are hidden.
    if (std::ranges::none_of(found, [&](const Place &p) { return p.owner == &c && p.virtual_base == virtual_base; }))
      found.push_back({&c, s, virtual_base});
    return;
  }
  if (u.decls.completeBases(c))
    for (const BaseClass &b : c.bases)
      search(as<Class>(*b.record), id, is_type, found, b.is_virtual ? as<Class>(b.record) : virtual_base, skips_others);
}

bool Lookup::hasVirtualBase(const Record &c, const Record &base) {
  return std::ranges::any_of(c.bases, [&](const BaseClass &b) {
    return (b.is_virtual && b.record == &base) || hasVirtualBase(*b.record, base);
  });
}

static bool isInstanceMember(const Decl &d) {
  if (d.kind == DeclKind::Template) {
    const DeclTree *const pattern = as<Tmpl>(d).tree->pattern;
    return pattern && pattern->kind == DeclTreeKind::Function && !as<FunctionTree>(pattern)->is_static;
  }
  if (d.kind == DeclKind::Function)
    return !as<Function>(d).is_static_member || as<Function>(d).hasExplicitObject();
  return d.kind == DeclKind::Field;
}

Lookup::Place Lookup::placeOf(const Cx &cx, Class &c, const Identifier *id, bool is_type, SourceLoc loc, bool has_args,
                              bool *skips_others) {
  SmallVector<Place> found;
  search(c, id, is_type, found, nullptr, skips_others, id == id_ctor ? ~0u : visibleOrder(cx, c));
  if (found.size() > 1) {
    // One of a class hides those of its bases. The way to one of a base that is not virtual does not lead past it.
    const SmallVector<Place> all = found;
    erase_if(found, [&](const Place &p) {
      return p.virtual_base && std::ranges::any_of(all, [&](const Place &q) {
               return q.owner != p.owner && hasVirtualBase(*q.owner, *p.virtual_base);
             });
    });
  }
  if (found.empty())
    return {};
  for (const Place &p : std::span(found).subspan(1)) {
    if (p.owner == found[0].owner)
      continue;
    Decl *const a = found[0].symbol ? targetOf(entityOf(cx, *found[0].symbol, found[0].owner)) : nullptr;
    Decl *const b = p.symbol ? targetOf(entityOf(cx, *p.symbol, p.owner)) : nullptr;
    // One with an error, or whose declaration is just read.
    if ((found[0].symbol && !a) || (p.symbol && !b))
      continue;
    if (a && b && has_args && found[0].symbol->is_injected && p.symbol->is_injected &&
        as<Class>(a)->tmpl == as<Class>(b)->tmpl)
      continue;
    auto is_same_type = [&] {
      const QualType x = u.type_trees.ofDecl(cx, a), y = u.type_trees.ofDecl(cx, b);
      // A typedef with an error has no type.
      return !x || !y || u.overloading.isSame(x, y);
    };
    // One can have functions beside those that using-declarations name in both. Also with the same functions, the
    // objects that they are called for differ.
    auto are_same_static = [&] {
      Found x, y;
      add(cx, found[0].symbol, found[0].owner, x), add(cx, p.symbol, p.owner, y);
      auto target = [](Decl *d) { return targetOf(d); };
      return std::ranges::is_permutation(x, y, {}, target, target) &&
             std::ranges::none_of(x, [](Decl *d) { return isInstanceMember(*targetOf(d)); });
    };
    if (a && b && (a == b ? is_type || are_same_static() : isTypeLikeDecl(a) && isTypeLikeDecl(b) && is_same_type()))
      continue;
    cx.fail(loc, "member '" + std::string(id->name) + "' found in multiple base classes of different types");
    return {};
  }
  return found[0];
}

bool Lookup::findMembers(const Cx &cx, Class &c, const Identifier *id, Found &out, SourceLoc loc, Class **owner) {
  const Place p = placeOf(cx, c, id, false, loc);
  if (!p.owner)
    return !cx.failed();
  if (owner)
    *owner = p.owner;
  if (p.symbol)
    add(cx, p.symbol, p.owner, out);
  if (p.owner->waiting_members && (id == id_ctor || id == id_assign))
    u.classes.declareWaiting(*p.owner);
  for (Function *f : p.owner->implicit)
    if (f->name == id && f->parent)
      addOnce(out, f);
  return true;
}

//===----------------------------------------------------------------------===//
// Names
//===----------------------------------------------------------------------===//

Class *Lookup::localClass(const Cx &cx, const NameTree &n) {
  if (!n.local_class())
    return nullptr;
  for (const Env *env = cx.env; env; env = env->outer)
    if (env->kind == Env::OfClass && isOf(*env->cls, n.local_class())) {
      SmallVector<Place> found;
      search(*env->cls, n.id, false, found);
      return found.empty() ? nullptr : env->cls;
    }
  return nullptr;
}

bool Lookup::isBound(const Cx &cx, const NameTree &n) {
  if (localClass(cx, n))
    return false;
  const Symbol *s = n.symbol;
  if (!s)
    return false;
  if (n.in() || !s->is_templated || !n.isQualified() || s->is_local || isParam(*s))
    return true;
  if (s->kind == SymbolKind::Enumerator)
    s = as<EnumeratorTree>(s->tree)->of->symbol;
  // A member of a template that the code is not in: what is before "::" says of which instance.
  return !s->scope || s->scope->kind != Scope::Class || s->is_local || envOf(cx.env, *s);
}

// A name in an instance completes it. That defines friends, checks each static_assert, and computes the types of the
// members in their order: one can depend on which are declared in front of it.
void Lookup::completeNamed(Class &c) {
  if (c.is_complete || c.completed != State::Unknown || !c.tree || !u.templates.chooseDefinition(c))
    return;
  const ClassTree *const t = c.tree->definition;
  // The traits of a standard library are many, and right without it.
  const bool is_trusted = !u.unit.written && u.diags.sources.isSystem(c.loc);
  if (t && (t->defines_friends || (!is_trusted && Classes::isInTemplate(c))))
    u.decls.complete(c);
  else if (t && !t->bases.empty() && u.decls.completeBases(c))
    for (const BaseClass &b : c.bases)
      completeNamed(as<Class>(*b.record));
}

// Whether the code is in a class that is made from the template or from a specialization of it.
static bool isInTemplate(Unit &u, const Cx &cx, const Decl &t) {
  for (const Env *env = cx.env; env; env = env->outer) {
    if (env->kind != Env::OfClass)
      continue;
    const Template *from = env->cls->instance ? env->cls->instance->from : env->cls->tmpl;
    if (from && from->primary)
      from = &u.templates.templateOf(*from->primary);
    if (from == &t)
      return true;
  }
  return false;
}

static bool isInside(const Cx &cx, const Record &r) {
  for (const Env *env = cx.env; env; env = env->outer)
    if (env->kind == Env::OfClass && env->cls == &r)
      return true;
  return false;
}

// Whether the class that the parser has bound `n` to is `scope` or a base of it. The parser evaluates the scope by
// itself, and can only get another class by mistake. True if the bases of `scope` are not known.
[[maybe_unused]] static bool hasClassOf(const NameTree &n, QualType scope) {
  const Class *const c = n.in() && scope->isRecord() ? as<Class>(scope->record) : nullptr;
  return !c || c == n.in() || scope->is_dependent || c->is_open || n.in()->is_open || c->bases_known != State::Known ||
         isDerivedFrom(*c, *n.in());
}

bool Lookup::scopeType(const Cx &cx, const NameTree &n, QualType &type) {
  type = {};
  if (const Class *c = localClass(cx, n))
    return bool(type = c->type);
  auto complete = [&] {
    // Do not complete a class that the name is in: that can need the type of this name.
    if (type && type->isRecord() && !cx.is_encoded && !isInside(cx, *type->record))
      completeNamed(as<Class>(*type->record));
    assert(!type || hasClassOf(n, type));
    return bool(type);
  };
  if (n.scope_type())
    return type = u.type_trees.of(cx, *n.scope_type()), complete();
  if (!n.scope() || !n.scope()->id)
    return true;
  const Symbol *s = n.scope()->symbol;
  while (s && s->kind == SymbolKind::Using && s->target())
    s = s->target();
  if (s && s->kind == SymbolKind::Namespace)
    return true;
  type = u.type_trees.ofName(cx, *n.scope());
  // A template without arguments stands for a class only inside of itself.
  if (type && !n.scope()->has_args && type->kind == TypeKind::TemplateId && type->args.empty() &&
      !isInTemplate(u, cx, *type->decl)) {
    cx.fail(cx.loc(n.scope()->extent), "use of class template '" + std::string(n.scope()->id->name) +
                                           "' requires template arguments");
    type = {};
  }
  return complete();
}

Class *Lookup::openClassIn(const Cx &cx, QualType type) {
  for (const Env *env = cx.env; env; env = env->outer)
    if (env->kind == Env::OfClass && env->cls->is_open && env->cls->type->canonical == type->canonical)
      return env->cls;
  return nullptr;
}

bool Lookup::isType(const Cx &cx, const NameTree &n) {
  Attempt attempt(cx);
  Decl *const d = findType(attempt.cx, n);
  return d && isTypeDecl(d);
}

// Whether an instance of the class can have members that nobody knows now.
bool Lookup::hasOpenBase(const Class &c) {
  const ClassTree *const t = c.tree ? c.tree->definition : nullptr;
  return t && std::ranges::any_of(t->bases, [](const BaseTree &b) { return b.type->mask & ~UsesFrame; });
}

// A name behind "::" needs the complete class. What is found asks for what it needs, but without a member nobody sees
// the errors of the instance.
void Lookup::completeWithoutMember(Class &c) {
  if (!c.is_complete && !c.is_open && c.tree && u.templates.chooseDefinition(c))
    u.decls.completeUnlessTyping(c);
}

Decl *Lookup::findType(const Cx &cx, const NameTree &n, QualType scope, bool only_types) {
  Decl *d = nullptr;
  if (isBound(cx, n)) {
    d = entityOf(cx, *n.symbol, n.in());
  } else {
    if (!scope && (!scopeType(cx, n, scope) || !scope))
      return nullptr;
    Class *c = scope->isRecord() ? as<Class>(scope->record) : openClassIn(cx, scope);
    if (!c)
      return nullptr;
    bool skips_others = false;
    const Place p = placeOf(cx, *c, n.id, true, cx.loc(n.extent), n.has_args, &skips_others);
    // struct A { using t = int; }; struct B : A { int t; }; typename B::t;
    if (Found all; p.symbol && skips_others && !only_types) {
      if (!findMembers(cx, *c, n.id, all, cx.loc(n.extent)))
        return nullptr;
      if (!all.empty() && !isTypeDecl(targetOf(all[0])))
        return cx.follow(cx.loc(n.extent),
                         "typename specifier refers to non-type member '" + std::string(n.id->name) + "' in '" +
                             u.print(c->type) + "'",
                         {c->type}, /*is_lookup=*/true),
               nullptr;
    }
    d = p.symbol ? entityOf(cx, *p.symbol, p.owner) : nullptr;
    if (!d)
      completeWithoutMember(*c);
  }
  if (d && d->kind == DeclKind::Using && as<UsingDecl>(d)->target)
    if (auto &i = as<Import>(*d); n.symbol || !isTypeDecl(d))
      for (Decl *f : i.found)
        if (isTypeDecl(f))
          return f;
  return d;
}

std::string Lookup::scopeError(QualType scope) {
  Class *const c = scope->isRecord() ? as<Class>(scope->record) : nullptr;
  // The class may be incomplete because the type of one of its members is being computed. Do not complete it here.
  if (c && !c->is_complete && !c->is_open && c->completed != State::InProgress && c->completed != State::Failed &&
      u.templates.chooseDefinition(*c) && c->tree && !c->tree->definition && !c->tree->inner)
    return Nodes::isUndefinedTemplate(scope)
               ? "implicit instantiation of undefined template '" + u.print(scope) + "'"
               : "incomplete type '" + u.print(scope) + "' named in nested name specifier";
  return c || scope->isEnum() || scope->is_dependent
             ? ""
             : "type '" + u.print(scope) + "' cannot be used prior to '::' because it has no members";
}

bool Lookup::checkScope(const Cx &cx, const NameTree &n, QualType scope) {
  const std::string message = scopeError(scope);
  return message.empty() || cx.failTo(cx.loc(n.scope()        ? n.scope()->extent
                                             : n.scope_type() ? n.scope_type()->extent
                                                              : n.extent),
                                      message);
}

bool Lookup::checkTemplateKeyword(const Cx &cx, const NameTree &n, std::span<Decl *const> found) {
  return !n.has_template_keyword ||
         !std::ranges::all_of(found,
                              [](Decl *d) {
                                const DeclKind kind = targetOf(d)->kind;
                                return kind == DeclKind::Function || kind == DeclKind::Variable ||
                                       kind == DeclKind::Field;
                              }) ||
         cx.failTo(cx.loc(n.extent), "'" + u.operators.nameOf(*targetOf(found[0])) +
                                         "' following the 'template' keyword does not refer to a template");
}

bool Lookup::find(const Cx &cx, const NameTree &n, Found &out, bool may_be_missing, Class **naming) {
  const SourceLoc loc = cx.loc(n.extent);
  const size_t before = out.size();
  QualType scope;
  const bool is_bound = isBound(cx, n);
  // An enumeration around it may be private.
  const bool is_member =
      !is_bound || n.in() ||
      (n.symbol->scope && (n.symbol->scope->kind == Scope::Class || n.symbol->scope->kind == Scope::Enum));
  if ((n.isQualified() || (!is_bound && n.local_class())) && is_member && !scopeType(cx, n, scope))
    return false;
  Class *c = !scope ? nullptr : scope->isRecord() ? as<Class>(scope->record) : openClassIn(cx, scope);
  if (naming)
    *naming = c;
  if (is_bound) {
    add(cx, n.symbol, n.in(), out);
  } else if (const QualType to = c && n.function_kind == FunctionKind::Conversion && n.type()
                                     ? u.type_trees.of(cx, *n.type())
                                     : QualType();
             to && !to->is_dependent) {
    u.overloading.findConversion(cx, *c, to, out, /*deduces=*/false);
  } else if (c) {
    findMembers(cx, *c, n.id, out, loc);
    if (out.size() == before)
      completeWithoutMember(*c);
  } else if (scope && scope->isEnum()) {
    auto &e = as<EnumDecl>(*scope->enumeration);
    u.decls.complete(e);
    for (Decl *d : e.slots)
      if (d && d->name == n.id)
        addOnce(out, d);
  }
  if (cx.failed())
    return false;
  if (out.size() != before)
    return checkTemplateKeyword(cx, n, std::span(out).subspan(before));
  if (may_be_missing)
    return true;
  const QualType converted =
      n.function_kind == FunctionKind::Conversion && n.type() ? u.type_trees.of(cx, *n.type()) : QualType();
  if (!converted && u.isBroken(n.id))
    return cx.followTo(loc, {});
  const std::string word =
      converted ? "'operator " + u.print(converted) + "'" : "'" + std::string(n.id ? n.id->name : "") + "'";
  if (scope && !checkScope(cx, n, scope))
    return false;
  if (!scope && !n.is_global)
    return cx.failTo(loc, "use of undeclared identifier " + word);
  return cx.followTo(loc,
                     "no member named " + word + (scope ? " in '" + u.print(scope) + "'" : " in the global namespace"),
                     {scope}, /*is_lookup=*/true);
}

Decl *Lookup::inStd(std::string_view name) {
  Symbol *std = u.global.find(special("std"));
  while (std && std->kind != SymbolKind::Namespace)
    std = std->prev;
  if (!std)
    return nullptr;
  const Identifier *id = special(name);
  auto find_in = [&](auto &self, const Scope &s) -> Symbol * {
    Symbol *found = s.find(id);
    while (found && found->is_hidden)
      found = found->prev;
    for (const Nominated &n : s.nominated())
      if (!found && !n.order)
        found = self(self, *n.scope);
    return found;
  };
  Symbol *found = find_in(find_in, *std->members());
  Cx cx;
  cx.errors = &u.loud;
  return found ? entityOf(cx, *found) : nullptr;
}

//===----------------------------------------------------------------------===//
// Lookup by the types of arguments
//===----------------------------------------------------------------------===//

namespace {
struct Associated {
  Unit &u;
  std::vector<Scope *> scopes = {};
  std::vector<Class *> classes = {};
  // Compound types and instances of templates that were examined.
  std::vector<const Type *> types = {};

  template <class T> static bool addOnce(std::vector<T> &list, T value) {
    if (std::ranges::find(list, value) != list.end())
      return false;
    list.push_back(value);
    return true;
  }
  void add(const DeclScope *s) {
    while (s && s->kind != DeclScope::Namespace)
      s = s->parent;
    // An inline namespace and the one around it belong together.
    while (s && s->owner && as<NamespaceDecl>(s->owner)->is_inline && s->parent)
      s = s->parent;
    if (s)
      addOnce(scopes, s->owner ? as<Space>(s->owner)->names : &u.global);
  }
  void addAround(const DeclScope *s) {
    if (s && s->kind == DeclScope::Class && s->owner)
      classes.push_back(as<Class>(s->owner));
  }
  void add(std::span<const TemplateArg> args) {
    for (const TemplateArg &a : args) {
      if (a.kind == TemplateArg::Type)
        add(a.type);
      else if (a.kind == TemplateArg::Pack)
        add(a.elements());
      else if (a.kind == TemplateArg::Template)
        addAround(a.decl->scope), add(a.decl->scope);
    }
  }
  // An instance that is only an argument of a template need not be complete; without these it would change nothing.
  bool hasBasesOrFriends(Class &c) {
    if (c.is_complete || !u.templates.chooseDefinition(c) || !c.tree || !c.tree->definition)
      return false;
    const ClassTree &t = *c.tree->definition;
    return !t.bases.empty() ||
           std::ranges::any_of(t.members, [](const DeclTree *m) { return m->kind == DeclTreeKind::Friend; });
  }
  // A class and its bases, without the arguments of templates.
  void add(Class &c) {
    if (!addOnce(classes, &c))
      return;
    if (!c.instance || hasBasesOrFriends(c))
      u.decls.complete(c);
    add(scopeOf(c));
    for (const BaseClass &b : c.bases)
      add(as<Class>(*b.record));
    addAround(c.scope);
  }
  // Of a local class: that of its function.
  static const DeclScope *scopeOf(const Class &c) { return c.scope || !c.function ? c.scope : c.function->scope; }
  void add(QualType t) {
    if (!t)
      return;
    if (t->isEnum()) {
      addAround(t->enumeration->scope);
      return add(t->enumeration->scope);
    }
    if (t->isRecord()) {
      auto &c = as<Class>(*t->record);
      if (const Instance *i = c.instance; i && !i->args.empty() && addOnce(types, t.operator->()))
        add(i->args);
      return add(c);
    }
    if ((!t.element() && t->params.empty()) || !addOnce(types, t.operator->()))
      return;
    for (QualType p : t->params)
      add(p);
    if (t->isPointer() || t->isReference() || t->isArray() || t->isFunction() || t->isMemberPointer())
      add(t.element());
  }
};
} // namespace

void Lookup::byArguments(const Cx &cx, const Identifier *id, std::span<const NodeId> args, uint32_t order, Found &out) {
  Associated a{u};
  for (NodeId n : args) {
    if (n == Bad)
      return;
    const Node &e = cx.node(n);
    if (e.type && e.type->isRecord())
      u.decls.complete(as<Class>(*e.type->record));
    if (!e.is(NodeKind::OverloadSet)) {
      a.add(e.type);
      continue;
    }
    for (Decl *d : u.overloads[uint32_t(e.b)].decls) {
      d = targetOf(d);
      if (d->kind == DeclKind::Template && u.decls.typed(as<Tmpl>(*d)))
        d = as<Tmpl>(d)->function;
      if (d && d->kind == DeclKind::Function && u.decls.typed(as<Fn>(*d)))
        a.add(d->type);
    }
  }
  auto find_in = [&](auto &self, const Scope &s) -> void {
    Symbol *newest = s.find(id);
    while (newest && newest->order > order)
      newest = newest->prev;
    Found found;
    if (newest)
      add(cx, newest, nullptr, found);
    // Functions or one other declaration.
    if (!found.empty() && hir::isFunctionLike(found[0]))
      addNew(out, found);
    for (const Nominated &n : s.nominated())
      if (!n.order && n.scope->is_inline)
        self(self, *n.scope);
  };
  for (const Scope *s : a.scopes)
    find_in(find_in, *s);
  for (const Class *c : a.classes)
    for (Decl *f : c->friend_functions)
      if (f->name == id && !u.endsLater(c->type))
        addOnce(out, f);
}

void Lookup::byArguments(const Cx &cx, const NameTree &name, std::span<const NodeId> args, Found &out) {
  byArguments(cx, name.id, args, cx.is_instance && !name.has_known_operands ? ~0u : name.order, out);
}
void Lookup::byArguments(const Cx &cx, const Identifier *id, std::span<const NodeId> args, Found &out) {
  byArguments(cx, id, args, cx.is_instance ? ~0u : std::max(cx.order, cx.order_of_use), out);
}
} // namespace lamvil::front
