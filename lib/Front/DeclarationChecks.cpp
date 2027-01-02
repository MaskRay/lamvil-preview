//===- DeclarationChecks.cpp - What the types of declarations allow -------===//
#include "Front/Unit.h"

namespace lamvil::front {
using namespace hir;

static bool hasDefault(const ParamTree &p) { return p.style != InitStyle::None; }

static std::string quoted(const Identifier *name) { return "'" + std::string(name->name) + "'"; }

static const Symbol &targetOf(const Symbol &s) {
  return s.kind == SymbolKind::Using && s.target() ? targetOf(*s.target()) : s;
}

static bool namesType(const Symbol &s) {
  return !s.is_injected && (s.kind == SymbolKind::Typedef || s.kind == SymbolKind::Class || s.kind == SymbolKind::Enum);
}

//===----------------------------------------------------------------------===//
// Operators, allocation functions and main
//===----------------------------------------------------------------------===//

// Whether the operator can have one operand, or two.
static std::pair<bool, bool> operandsOf(Tok op) {
  switch (op) {
  case Tok::Tilde:
  case Tok::Exclaim:
  case Tok::Arrow:
  case Tok::CoAwait:
    return {true, false};
  case Tok::Plus:
  case Tok::Minus:
  case Tok::Star:
  case Tok::Amp:
  case Tok::PlusPlus:
  case Tok::MinusMinus:
    return {true, true};
  default:
    return {false, true};
  }
}

static bool checkAllocation(Unit &u, const Cx &cx, const Fn &f) {
  if (f.tree->has_error)
    return true;
  auto name = [&] { return quoted(f.name); };
  const Specifiers &spec = *f.tree->specifiers;
  const bool is_new = f.op == Tok::New;
  const std::span<const QualType> params = f.type->params;
  if (!f.parent && !spec.is_friend && f.tree->scope->kind != Scope::Block) {
    if (f.scope != &u.global_names)
      return cx.failTo(f.loc, name() + " cannot be declared inside a namespace");
    if (f.tree->is_static)
      return cx.failTo(f.loc, name() + " cannot be declared static in global scope");
  }
  const QualType result = f.type.element();
  if (is_new ? !result->isPointer() || !result.element()->isVoid() || result.element().quals() : !result->isVoid()) {
    const std::string type = is_new ? "'void *'" : "'void'";
    return cx.failTo(f.loc,
                     name() + (result->is_dependent ? " cannot have a dependent return type; use " + type + " instead"
                                                    : " must return type " + type));
  }
  if (f.tmpl && params.size() < 2)
    return cx.failTo(f.loc, name() + " template must have at least two parameters");
  if (params.empty())
    return cx.failTo(f.loc, name() + " must have at least one parameter");
  const QualType first = params[0];
  // C++26: std::type_identity<T>, and the others behind it.
  const Decl *const of = first->isRecord()                     ? first->record
                         : first->kind == TypeKind::TemplateId ? first->decl
                                                               : nullptr;
  if (of && of->name && of->name->name == "type_identity")
    return true;
  if (is_new && !u.overloading.isSame(first, u.types.sizeType()))
    return cx.failTo(f.loc, name() + (first->is_dependent
                                          ? " cannot take a dependent type as its 1st parameter; use size_t ('unsigned "
                                            "long') instead"
                                          : " takes type size_t ('unsigned long') as 1st parameter"));
  // The compiler has declared operator new(size_t) and operator new(size_t, std::align_val_t).
  const bool is_known =
      params.size() == 1 || (params.size() == 2 && params[1]->isEnum() && params[1]->enumeration->name &&
                             params[1]->enumeration->name->name == "align_val_t");
  if (is_new && !f.parent && f.tree->type->function->isNoexcept() && is_known)
    return cx.failTo(f.loc, "exception specification in declaration does not match previous declaration");
  if (is_new && hasDefault(*f.tree->params[0]))
    return cx.failTo(f.loc, "parameter of " + name() + " cannot have a default argument");
  // C++20: void operator delete(C *, std::destroying_delete_t).
  const bool is_destroying = f.parent && params.size() > 1 && params[1]->isRecord() && params[1]->record->name &&
                             params[1]->record->name->name == "destroying_delete_t";
  if (!is_new && !is_destroying && !first->is_dependent &&
      (!first->isPointer() || !first.element()->isVoid() || first.element().quals()))
    return cx.failTo(f.loc, "1st parameter of " + name() + " must have type 'void *'");
  if (is_destroying && !is_new) {
    if (!first->is_dependent && !(first->isPointer() && !first.element().quals() && first.element()->isRecord() &&
                                  first.element()->record == f.parent))
      return cx.failTo(f.loc,
                       "1st parameter of destroying " + name() + " must have type '" + u.print(f.parent->type) + " *'");
    // [basic.stc.dynamic.deallocation]/3: a size and an alignment can follow, in this order.
    size_t i = 2;
    i += i < params.size() && u.overloading.isSame(params[i], u.types.sizeType());
    i += i < params.size() && params[i]->isEnum() && params[i]->enumeration->name &&
         params[i]->enumeration->name->name == "align_val_t";
    if (i != params.size())
      return cx.failTo(f.loc, "destroying operator delete can have only an optional size and optional alignment "
                              "parameter");
  }
  return true;
}

static bool checkOperands(Unit &u, const Cx &cx, const Fn &f) {
  auto is_own = [&](QualType p) {
    if (p->isReference())
      p = p.element();
    return p->isRecord() || p->isEnum() || p->is_dependent || p->kind == TypeKind::PackExpansion ||
           u.init.containsAuto(p);
  };
  return f.parent || std::ranges::any_of(f.type->params, is_own) ||
         cx.failTo(f.loc,
                   "overloaded " + quoted(f.name) + " must have at least one parameter of class or enumeration type");
}

static bool checkOperator(Unit &u, const Cx &cx, const Fn &f) {
  auto name = [&] { return "overloaded " + quoted(f.name); };
  const std::span<const QualType> params = f.type->params;
  const bool is_call = f.op == Tok::LParen, is_subscript = f.op == Tok::LBracket;
  const bool is_cxx23 = u.since(LangOptions::CXX23), is_static = f.tree->is_static;
  auto is_pack = [](QualType p) { return p->kind == TypeKind::PackExpansion; };
  if (f.parent && is_static && !is_call && !is_subscript)
    return cx.failTo(f.loc, name() + " cannot be a static member function");
  if (!f.parent && (f.op == Tok::Equal || is_call || is_subscript || f.op == Tok::Arrow))
    return cx.failTo(f.loc, name() + " must be a non-static member function");
  if (!checkOperands(u, cx, f))
    return false;
  if (!is_call && !(is_subscript && is_cxx23))
    for (const ParamTree *p : f.tree->params)
      if (hasDefault(*p)) {
        cx.fail(cx.loc(p->extent), is_subscript ? name() + " cannot have a defaulted parameter before C++23"
                                                : "parameter of " + name() + " cannot have a default argument");
        if (!cx.errors->goOn())
          return false;
      }
  if (is_call || std::ranges::any_of(params, is_pack))
    return true;
  const size_t count = params.size() - f.numSizes() + (f.parent && !f.hasExplicitObject());
  if (is_subscript)
    return is_cxx23 || count == 2 ||
           cx.failTo(f.loc,
                     name() + " cannot have " + (count < 2 ? "no" : "more than one") + " parameter before C++23");
  const auto [is_unary, is_binary] = operandsOf(f.op);
  if (!(is_unary && count == 1) && !(is_binary && count == 2))
    return cx.failTo(f.loc, name() + " must be " +
                                (is_unary && is_binary ? "a unary or binary"
                                 : is_unary            ? "a unary"
                                                       : "a binary") +
                                " operator (has " + std::to_string(count) + " parameter" + (count == 1 ? ")" : "s)"));
  if (f.type->is_variadic) {
    cx.fail(f.loc, name() + " cannot be variadic");
    if (cx.errors->isQuiet() || !cx.errors->goOn())
      return false;
  }
  if ((f.op == Tok::PlusPlus || f.op == Tok::MinusMinus) && count == 2 && !params.back()->is_dependent &&
      params.back()->kind != TypeKind::Int)
    return cx.failTo(f.loc, std::string("parameter of overloaded post-") +
                                (f.op == Tok::PlusPlus ? "increment" : "decrement") +
                                " operator must have type 'int' (not '" + u.print(params.back()) + "')");
  return true;
}

static bool checkLiteralOperator(Unit &u, const Cx &cx, const Fn &f) {
  const std::span<const QualType> params = f.type->params;
  if (f.tmpl) {
    if (!params.empty())
      return cx.failTo(f.loc, "literal operator template cannot have any parameters");
    const std::span<const TemplateParam> l = f.tmpl->params;
    const bool is_text =
        l.size() == 1 && l[0].kind == TemplateParam::Value &&
        (l[0].is_pack ? l[0].type->kind == TypeKind::Char : u.since(LangOptions::CXX20) && !l[0].type->isInteger());
    const bool is_typed = l.size() == 2 && l[0].kind == TemplateParam::Type && !l[0].is_pack &&
                          l[1].kind == TemplateParam::Value && l[1].is_pack && l[1].type->is_dependent;
    return is_text || is_typed ||
           cx.failTo(f.loc,
                     "template parameter list for literal operator must be either 'char...' or 'typename T, T...'");
  }
  auto is_character = [](QualType p) {
    return p->kind == TypeKind::Char || p->kind == TypeKind::WChar || p->kind == TypeKind::Char8 ||
           p->kind == TypeKind::Char16 || p->kind == TypeKind::Char32;
  };
  auto is_text = [&](QualType p) {
    return p->isPointer() && p.element().quals() == QualType::Const && is_character(p.element());
  };
  auto wrong = [&](size_t i, const char *instead) {
    return cx.failTo(cx.loc(f.tree->params[i]->extent),
                     "invalid literal operator parameter type '" + u.print(params[i]) + "'" +
                         (instead ? std::string(", did you mean '") + instead + "'?" : ""));
  };
  if (params.empty() || params.size() > 2)
    return cx.failTo(f.loc, "non-template literal operator must have one or two parameters");
  const QualType first = params[0];
  if (params.size() == 2) {
    if (!is_text(first))
      return wrong(0, "const char *");
    if (!u.overloading.isSame(params[1], u.types.sizeType()))
      return wrong(1, nullptr);
  } else if (first->isPointer()) {
    if (!is_text(first) || first.element()->kind != TypeKind::Char)
      return wrong(0, "const char *");
  } else if (first->kind != TypeKind::ULongLong && first->kind != u.types.get(TypeKind::LongDouble)->kind &&
             !is_character(first)) {
    return wrong(0, nullptr);
  }
  for (const ParamTree *p : f.tree->params)
    if (hasDefault(*p))
      return cx.failTo(cx.loc(p->extent), "literal operator cannot have a default argument");
  return true;
}

static bool checkMain(const Cx &cx, const Fn &f) {
  if (f.tmpl)
    return cx.failTo(f.loc, "'main' cannot be a template");
  const Specifiers &spec = *f.tree->specifiers;
  const char *const word = spec.is_consteval   ? "consteval"
                           : spec.is_constexpr ? "constexpr"
                           : spec.is_inline    ? "inline"
                           : f.tree->is_static ? "static"
                                               : nullptr;
  if (word)
    return cx.failTo(f.loc, std::string("'main' is not allowed to be declared ") + word);
  const QualType result = f.type.element();
  return result->kind == TypeKind::Int || result->isAuto() || cx.failTo(f.loc, "'main' must return 'int'");
}

bool Declarations::checkInstance(const Cx &cx, const Fn &f) {
  return f.function_kind != FunctionKind::Operator || f.op == Tok::New || f.op == Tok::Delete ||
         checkOperands(u, cx, f);
}

bool Declarations::checkFunction(const Cx &cx, const Fn &f) {
  // F f; the parser has checked the others.
  if (f.tree->type->function->named && (!f.parent || f.is_static_member) &&
      (f.type->method_quals || f.type->ref_qualifier))
    return cx.failTo(f.loc, std::string(f.parent ? "static " : "non-") + "member function cannot have '" +
                                qualifiersOf(f.type->method_quals, f.type->ref_qualifier) + "' qualifier");
  if (f.function_kind == FunctionKind::Operator)
    return f.op == Tok::New || f.op == Tok::Delete ? checkAllocation(u, cx, f) : checkOperator(u, cx, f);
  // A specialization has the parameters of its template.
  if (f.function_kind == FunctionKind::Literal)
    return f.instance || f.ignores_access || checkLiteralOperator(u, cx, f);
  return !f.is_main || f.is_extern_c || checkMain(cx, f);
}

//===----------------------------------------------------------------------===//
// Members
//===----------------------------------------------------------------------===//

static bool namesEnumerator(const UsingTree &t) {
  const Symbol *target = t.symbol;
  while (target && target->kind == SymbolKind::Using)
    target = target->target();
  return target && target->kind == SymbolKind::Enumerator;
}

// Checks the access to what `t` names in the class `type`.
bool Declarations::checkUsedNames(const Cx &cx, const UsingTree &t, QualType type) {
  Lookup::Found found;
  return u.lookup.find(cx, *t.target, found, t.may_be_missing) && std::ranges::all_of(found, [&](const Decl *d) {
           return u.operators.checkAccess(cx, *d, cx.loc(t.extent), type->record);
         });
}

// Outside a class, a using-declaration can name members of classes only if they are enumerators.
bool Declarations::checkUsing(const Cx &cx, const UsingTree &t) {
  if (Expressions::isDependent(cx, t.target->mask))
    return true;
  auto check = [&](const Cx &one) {
    QualType type;
    return u.lookup.scopeType(one, *t.target, type) && (!type || !type->isRecord() || checkUsedNames(one, t, type));
  };
  return t.is_expansion ? u.exprs.expand(cx, *t.target, check) : check(cx);
}

// `type`: what the using-declaration in `c` names a member of, or null.
bool Declarations::checkUsing(const Cx &cx, Class &c, const UsingTree &t, QualType type) {
  const bool is_constructor = t.target->function_kind == FunctionKind::Constructor;
  const SourceLoc start = cx.base[t.target->extent.first].loc;
  if (type && !type->isRecord() && !type->isEnum() && !type->is_dependent)
    return cx.failTo(start, "type '" + u.print(type) + "' cannot be used prior to '::' because it has no members");
  if (!type || !type->isRecord())
    return true;
  // Before C++20 only one of a base class.
  if (namesEnumerator(t) && (u.since(LangOptions::CXX20) || isDerivedFrom(c, *type->record)))
    return c.is_open || checkUsedNames(cx, t, type);
  if (type->record == &c)
    return cx.failTo(start, "using declaration refers to its own class");
  if (!isDerivedFrom(c, *type->record))
    return cx.failTo(start, "using declaration refers into '" + u.print(type) + "', which is not a base class of '" +
                                u.print(c.type) + "'");
  if (is_constructor && std::ranges::none_of(c.bases, [&](const BaseClass &b) { return b.record == type->record; }))
    return cx.failTo(cx.base[t.extent.first - 1].loc, "'" + u.print(type) + "' is not a direct base of '" +
                                                          u.print(c.type) + "', cannot inherit constructors");
  if (is_constructor || c.is_open)
    return true;
  if (t.target->function_kind != FunctionKind::Conversion || !t.symbol)
    return checkUsedNames(cx, t, type);
  // All conversion functions have one name, and only those to the written type count.
  const Decl *const d = u.lookup.memberAt(c, *t.symbol);
  return d && std::ranges::all_of(as<Import>(*d).found, [&](const Decl *f) {
           return u.operators.checkAccess(cx, *f, cx.loc(t.extent), type->record);
         });
}

// The same in an instance, where two of the declarations can name different things.
bool Declarations::checkUsingInInstance(const Cx &cx, Class &c, const UsingTree &t) {
  if (!t.symbol)
    return true;
  if (!t.is_expansion && !t.symbol->prev)
    return u.lookup.memberAt(c, *t.symbol) || t.may_be_missing || !u.hasErrors();
  const Decl *first = nullptr;
  for (Symbol *s = t.symbol; s; s = s->prev) {
    if (s->kind != SymbolKind::Using || !s->tree || s->through())
      continue;
    const Decl *const d = u.lookup.memberAt(c, *s);
    if (!d || d->kind != DeclKind::Using)
      continue;
    for (Decl *o : as<Import>(*d).found) {
      o = targetOf(o);
      if ((o->kind != DeclKind::Field && o->kind != DeclKind::Variable && o->kind != DeclKind::Typedef) ||
          (o->kind == DeclKind::Typedef && !typed(as<Alias>(*o))))
        return true;
      if (!first)
        first = o;
      const bool is_type = o->kind == DeclKind::Typedef, is_other_type = first->kind == DeclKind::Typedef;
      if (o != first && (is_type != is_other_type || !is_type || !u.overloading.isSame(o->type, first->type)))
        return cx.failTo(cx.loc(t.extent), "target of using declaration conflicts with declaration already in scope");
    }
  }
  return true;
}

bool Declarations::checkInstance(Class &c) {
  if (!complete(c))
    return !u.hasErrors();
  const ClassTree *const t = c.tree->definition ? c.tree->definition : c.tree;
  Cx cx;
  cx.errors = &u.loud, cx.base = &u.tokens[t->base];
  for (DeclTree *m : t->members) {
    if (m->kind == DeclTreeKind::Function && m->symbol && m->symbol->prev) {
      Decl *const d = u.lookup.memberAt(c, *m->symbol);
      if (d && d->kind == DeclKind::Function && !(typed(as<Fn>(*d)) && checkOverload(cx, c, as<Fn>(*d), *m->symbol)) &&
          !u.loud.goOn())
        return false;
      continue;
    }
    const bool is_alias = m->kind == DeclTreeKind::Typedef;
    const auto *const tt = m->kind == DeclTreeKind::Template ? as<TemplateTree>(m) : nullptr;
    if (!m->symbol ||
        !(is_alias || (tt && !tt->is_specialization) || (m->kind == DeclTreeKind::Enum && !as<EnumTree>(m)->is_scoped)))
      continue;
    Decl *const d = u.lookup.memberAt(c, *m->symbol);
    if (d && !(is_alias ? d->kind != DeclKind::Typedef || typed(as<Alias>(*d))
               : tt     ? d->kind != DeclKind::Template || u.templates.checkMember(as<Tmpl>(*d))
                        : d->kind != DeclKind::Enum || complete(as<EnumDecl>(*d))))
      return false;
  }
  return true;
}

// Whether the objects of two member functions of `c` do not tell them apart, of which `f` declares its own.
bool Declarations::hasSameObject(const Class &c, const Fn &f, const Fn &g) {
  const std::span<const QualType> params = f.type->params;
  const auto is_same = [](QualType a, QualType b) { return a->canonical == b->canonical; };
  if (f.type->is_variadic != g.type->is_variadic || !std::ranges::equal(params.subspan(1), g.type->params, is_same))
    return false;
  if (g.is_static_member)
    return true;
  const QualType object = params[0], type = c.type.with(g.type->method_quals);
  const TypeKind kind = g.type->ref_qualifier == 2 ? TypeKind::RValueReference : TypeKind::LValueReference;
  if (g.type->ref_qualifier && object->kind != kind)
    return false;
  const QualType whole = object->isReference() ? object.element() : object;
  return whole->canonical == type->canonical && (!object->isReference() ? 0 : whole.quals()) == type.quals();
}

static const NameTree *autoConstraint(const TypeTree *t) {
  for (; t; t = t->element)
    if (t->kind == TypeTreeKind::Auto)
      return t->name;
  return nullptr;
}

// [basic.scope.scope]/4: of two member functions of a class that are the same but for their objects, both have a
// ref-qualifier or neither.
bool Declarations::checkRefQualifiers(const Cx &cx, const Fn &f, const Fn &g) {
  // C++23: functions for objects with other qualifiers do not correspond.
  const bool may_correspond = !u.since(LangOptions::CXX23) || f.type->method_quals == g.type->method_quals;
  if (!may_correspond || bool(f.type->ref_qualifier) == bool(g.type->ref_qualifier))
    return true;
  auto with = [](const Fn &h) {
    return h.type->ref_qualifier ? std::string("with ref-qualifier '") + (h.type->ref_qualifier == 2 ? "&&'" : "&'")
                                 : std::string("without a ref-qualifier");
  };
  return cx.failTo(f.loc, "cannot overload a member function " + with(g) + " with a member function " + with(f));
}

// `s`: the symbol of the member function `f`. Whether an earlier one of its name leaves room for it.
bool Declarations::checkOverload(const Cx &cx, Class &c, Fn &f, const Symbol &s) {
  // The requires-clauses of members of a class template are compared in the template.
  if ((f.has_requires_clause && c.instance && !c.is_open) || f.attrs.is_target || f.tree->has_error)
    return true;
  const auto has_object = [](const FunctionTree &t) { return !t.params.empty() && t.params[0]->is_object; };
  for (Symbol *o = s.prev; o; o = o->prev) {
    if (o->kind != SymbolKind::Function || o->is_hidden || as<FunctionTree>(o->tree)->has_error)
      continue;
    const FunctionTree &old = *as<FunctionTree>(o->tree);
    // The template has the error.
    if (c.instance && !c.is_open && !((old.type->mask | f.tree->type->mask) & ~UsesFrame))
      continue;
    if (has_object(old) == has_object(*f.tree) && !mayHaveSameParams(old, *f.tree))
      continue;
    const Decl *d = u.lookup.memberAt(c, *o);
    if (!d || d->kind != DeclKind::Function)
      continue;
    auto &g = const_cast<Fn &>(as<Fn>(*d));
    const bool is_mixed = has_object(old) != has_object(*f.tree);
    if (!typed(g) || g.function_kind != f.function_kind || g.has_requires_clause != f.has_requires_clause ||
        g.attrs.rare->enable_if_hash != f.attrs.rare->enable_if_hash ||
        !(is_mixed ? has_object(old) ? hasSameObject(c, g, f) : hasSameObject(c, f, g) : sameParams(f.type, g.type)) ||
        !isSameClause(f, g))
      continue;
    const QualType is = f.type.element(), was = g.type.element();
    const bool has_same_result = hasSameResult(g, f);
    if (f.function_kind == FunctionKind::Conversion) {
      if (f.has_deduced_result != g.has_deduced_result || !u.overloading.isSame(is, was))
        continue;
      const NameTree *a = autoConstraint(f.tree->converted()), *b = autoConstraint(g.tree->converted());
      if (bool(a) != bool(b) || (a && a->symbol != b->symbol))
        continue;
    }
    const bool is_static_too =
        is_mixed ? f.is_static_member && g.is_static_member : f.is_static_member != g.is_static_member;
    if (!is_static_too && !is_mixed && !checkRefQualifiers(cx, f, g))
      return false;
    if (!is_static_too && !is_mixed &&
        (f.type->method_quals != g.type->method_quals || f.type->ref_qualifier != g.type->ref_qualifier))
      continue;
    if (c.instance && !c.is_open && has_same_result && !is_static_too)
      return cx.failTo(f.loc, "multiple overloads of '" + u.operators.nameOf(f) +
                                  "' instantiate to the same signature '" + u.print(f.type) + "'");
    const std::string what = f.function_kind == FunctionKind::Constructor  ? "constructor"
                             : f.function_kind == FunctionKind::Destructor ? "destructor"
                             : f.function_kind == FunctionKind::Conversion ? "conversion function"
                                                                           : "class member";
    if (!has_same_result)
      return cx.failTo(f.loc, "functions that differ only in their return type cannot be overloaded ('" +
                                  u.print(f.type) + "' and '" + u.print(g.type) + "')");
    return cx.failTo(f.loc, is_static_too ? "static and non-static member functions with the same parameter types "
                                            "cannot be overloaded"
                                          : what + " cannot be redeclared");
  }
  return true;
}

// "= default" of a special member function: its type is that of the implicit one.
bool Declarations::checkDefaulted(const Cx &cx, Fn &f) {
  const SpecialMember kind = f.special;
  if (kind == SpecialMember::None || kind == SpecialMember::Destructor)
    return true;
  const FunctionTree *t = f.tree;
  while (!t->is_defaulted && t->next_declaration())
    t = t->next_declaration();
  const SourceLoc loc = cx.loc(t->extent);
  const std::string what = Operators::nameOf(kind);
  const bool is_default = kind == SpecialMember::DefaultConstructor;
  if (f.type->params.size() != Classes::sourceIndex(f) + !is_default)
    return cx.failTo(loc, "an explicitly-defaulted " + what + " cannot have default arguments");
  if (is_default)
    return true;
  const bool is_assignment = kind == SpecialMember::CopyAssignment || kind == SpecialMember::MoveAssignment;
  const QualType self = f.parent->type, param = Classes::sourceType(f);
  const bool is_move = kind == SpecialMember::MoveConstructor || kind == SpecialMember::MoveAssignment;
  const char *const word = !param->isReference()                  ? nullptr
                           : param.element().isVolatile()         ? "volatile"
                           : is_move && param.element().isConst() ? "const"
                                                                  : nullptr;
  if (word && t == f.tree && u.since(LangOptions::CXX20))
    f.is_deleted = true;
  else if (word)
    return cx.failTo(loc, "the parameter for an explicitly-defaulted " + what + " may not be " + word);
  if (is_assignment && !u.overloading.isSame(f.type.element(), u.types.referenceTo(self, false)))
    return cx.failTo(loc, "explicitly-defaulted " + what + " must return '" + u.print(self) + " &'");
  return param->isReference() ||
         cx.failTo(loc, "the parameter for an explicitly-defaulted " + what + " must be an lvalue reference type");
}

// The initializer of a static data member in its class.
bool Declarations::checkStaticMember(const Cx &cx, const Var &v) {
  const VariableTree &t = *v.tree;
  const QualType type = v.type;
  if (t.qualified() || type->is_dependent || u.init.containsAuto(type))
    return true;
  const bool has_init = t.style != InitStyle::None;
  if (t.specifiers->is_constexpr)
    return has_init || elementOf(type)->isRecord() ||
           cx.failTo(v.loc, "constexpr variable " + quoted(v.name) + " must be initialized by a constant expression");
  if (!has_init || t.specifiers->is_inline)
    return true;
  if (!type.isConst())
    return cx.failTo(v.loc, "non-const static data member must be initialized out of line");
  if (type.isVolatile())
    return cx.failTo(v.loc, "static const volatile data member must be initialized out of line");
  return type->isInteger() || cx.failTo(v.loc, "in-class initializer for static data member of type '" + u.print(type) +
                                                   "' requires 'constexpr' specifier");
}

//===----------------------------------------------------------------------===//
// Declarations after the first one
//===----------------------------------------------------------------------===//

bool Declarations::checkExceptions(const Fn &f, const Fn &later, Errors &errors) {
  Scratch scratch;
  return checkExceptions(contextOf(later, scratch.state, errors), f, *later.tree);
}

bool Declarations::checkExceptions(const Cx &cx, const Fn &f, const FunctionTree &t) {
  // An implicit member has no tree. As for one that is defaulted, the parts of the class tell what it does.
  const FunctionTypeTree none;
  const bool is_defaulted = !f.tree || f.tree->is_defaulted;
  const FunctionTypeTree &was = f.tree ? *f.tree->type->function : none, &is = *t.type->function;
  ExprTree *const old_value = was.noexcept_value, *const value = is.noexcept_value;
  if ((!is_defaulted && was.saysSame(is)) || was.named || is.named)
    return true;
  const bool has_types = !was.thrown.empty() || !is.thrown.empty();
  if (f.attrs.nothrow || was.is_noexcept_waiting || is.is_noexcept_waiting)
    return true;
  const DepthMask old_mask = old_value ? old_value->mask : 0, new_mask = value ? value->mask : 0,
                  mask = old_mask | new_mask;
  if (mask & HasError)
    return true;
  Scratch scratch;
  Cx old_cx = contextOf(f, scratch.state, *cx.errors), new_cx = cx;
  if (f.parent && !f.is_static_member)
    old_cx.this_type = new_cx.this_type = u.types.pointerTo(f.parent->type.with(f.type->method_quals));
  const bool is_open = Expressions::isDependent(cx, new_mask) || Expressions::isDependent(old_cx, old_mask);
  // Outside of templates all destructors are like that.
  const auto *const c = as<Class>(f.parent);
  const bool is_known_destructor = f.function_kind == FunctionKind::Destructor && !c->is_open;
  std::vector<Statements::Thrown> old_types, new_types;
  if (has_types) {
    if (!u.stmts.addThrown(old_cx, was, old_types) || !u.stmts.addThrown(new_cx, is, new_types))
      return false;
    auto are_in = [&](const auto &types, const auto &others) {
      return std::ranges::all_of(types, [&](const auto &t) {
        return std::ranges::any_of(
            others, [&](const auto &o) { return u.overloading.isSame(t.type.unqualified(), o.type.unqualified()); });
      });
    };
    if (are_in(old_types, new_types) && are_in(new_types, old_types))
      return true;
    // C++98 declared operator new with it.
    const bool is_only_one = !(was.has_noexcept || was.may_throw) || !(is.has_noexcept || is.may_throw);
    if (const auto &types = old_types.empty() ? new_types : old_types;
        f.op == Tok::New && is_only_one && types.size() == 1 && types[0].type->isRecord() &&
        types[0].type->record == targetOf(u.lookup.inStd("bad_alloc")))
      return true;
  } else if (is_open && old_value && value) {
    if (u.templates.isSameNoexcept(old_cx, *f.tree, cx, t))
      return true;
  } else if (!is_open && !(mask & UsesFrame)) {
    auto holds = [&](const Cx &in, const FunctionTypeTree &type) {
      if (!type.has_noexcept)
        return !type.may_throw && (f.op == Tok::Delete || (is_known_destructor && u.classes.destroysNoexcept(*c)) ||
                                   (is_defaulted && &type == &was && isNoexcept(f)));
      return !type.noexcept_value || u.exprs.noexceptValue(in.unevaluated(), *type.noexcept_value).value_or(false);
    };
    const bool is_same = holds(old_cx, was) == holds(new_cx, is);
    if (is_same || cx.failed())
      return is_same;
  } else if (!is_open || (mask & UsesFrame && f.tree->depth != t.depth)) {
    return true;
  }
  const bool says_nothing = !is.has_noexcept && !is.may_throw && f.op != Tok::Delete && !is_known_destructor;
  // The headers of the system may say more than a program that declares the same.
  if (says_nothing && f.is_extern_c && (f.name->builtin || u.diags.sources.isSystem(f.first_loc)))
    return true;
  if (!says_nothing)
    return cx.failTo(cx.loc(t.extent), "exception specification in declaration does not match previous declaration");
  std::string missing = "noexcept";
  if (old_value)
    missing += "(" + textOf(old_cx.base, old_value->extent) + ")";
  if (has_types) {
    missing = "throw(";
    for (const Statements::Thrown &thrown : old_types)
      missing += (missing.back() == '(' ? "" : ", ") + u.print(thrown.type);
    missing += ")";
  }
  return cx.failTo(cx.loc(t.extent),
                   "'" + u.operators.nameOf(f) + "'" + " is missing exception specification '" + missing + "'");
}

// All declarations of a function say constexpr, or consteval, or neither.
bool Declarations::checkConstexpr(const Cx &cx, const Fn &f, const FunctionTree &t) {
  auto kind_of = [](const Specifiers &s) {
    return s.is_consteval ? "consteval" : s.is_constexpr ? "constexpr" : "non-constexpr";
  };
  if (!f.tree)
    return true;
  const Specifiers &was = *f.tree->specifiers, &is = *t.specifiers;
  if ((was.is_constexpr == is.is_constexpr && was.is_consteval == is.is_consteval) ||
      (f.is_defaulted && !f.is_defaulted_later))
    return true;
  return cx.failTo(cx.loc(t.extent), std::string(kind_of(is)) + " declaration of " + "'" + u.operators.nameOf(f) + "'" +
                                         " follows " + kind_of(was) + " declaration");
}

bool Declarations::nameSameType(Symbol &a, Symbol &b) {
  auto type_of = [&](const Symbol &s) -> QualType {
    if (s.is_templated || s.is_broken || !s.tree || !s.scope || s.scope->kind != Scope::Namespace)
      return {};
    Cx cx;
    cx.errors = &u.loud;
    Decl *const d = u.lookup.entityOf(cx, const_cast<Symbol &>(s));
    return d && (d->kind != DeclKind::Typedef || typed(as<Alias>(*d))) ? d->type : QualType();
  };
  const Symbol &x = targetOf(a), &y = targetOf(b);
  if (&x == &y || x.kind != SymbolKind::Typedef || y.kind != SymbolKind::Typedef)
    return true;
  const QualType s = type_of(x), t = type_of(y);
  return !s || !t || u.overloading.isSame(s, t);
}

// Two names of a type in one scope stand for the same type.
bool Declarations::checkTypedef(const Cx &cx, Alias &a) {
  const Symbol *o = a.tree->symbol ? a.tree->symbol->prev : nullptr;
  const bool is_cxx = u.options.lang.isCXX();
  while (o &&
         ((o->is_hidden && o->is_templated) || !(is_cxx ? namesType(targetOf(*o)) : o->kind == SymbolKind::Typedef)))
    o = o->prev;
  const bool is_member = a.tree->scope->kind == Scope::Class;
  if (!o || (is_cxx && ((o->is_templated && !o->is_local) || a.type->is_dependent || u.diags.sources.isSystem(a.loc))))
    return true;
  Class *const c = a.scope && a.scope->kind == DeclScope::Class ? as<Class>(a.scope->owner) : nullptr;
  const Decl *const d = u.lookup.entityOf(cx, const_cast<Symbol &>(targetOf(*o)), classOfTarget(o, c));
  if (!d || (d->kind == DeclKind::Typedef && !typed(const_cast<Alias &>(as<Alias>(*d)))) || !d->type ||
      u.overloading.isSame(a.type, d->type) || d->type->is_dependent || isVariablyModified(a.type)) {
    if (is_member && d && d->kind == DeclKind::Typedef && d->type && !d->type->is_dependent)
      return cx.failTo(a.loc, "redefinition of " + quoted(a.name));
    if (d && d->type && isVariablyModified(a.type))
      return cx.failTo(a.loc, "redefinition of typedef for variably-modified type '" + u.print(a.type) + "'");
    // The strictest alignment of all declarations counts.
    if (const Type *old = d ? d->type.raw() : nullptr;
        old && old->kind == TypeKind::Attributed && old->align > alignOf(a.type))
      a.type = u.types.attributed(a.type, old->align, old->may_alias);
    return true;
  }
  return cx.failTo(a.loc, std::string(u.type_trees.kindOf(targetOf(*o).tree)) +
                              " redefinition with different types ('" + u.print(a.type) + "' vs '" + u.print(d->type) +
                              "')");
}

static QualType declaredResult(const Decl &d) {
  if (d.kind == DeclKind::Function) {
    const auto &f = as<Fn>(d);
    if (f.has_deduced_result && f.declared_result)
      return f.declared_result;
  }
  return d.type.element();
}

bool Declarations::hasSameResult(const Decl &old, const Decl &d) {
  if (!u.options.lang.isCXX())
    return true;
  const QualType was = declaredResult(old), is = declaredResult(d);
  if (was->is_dependent || is->is_dependent)
    return true;
  if (!u.overloading.isSame(was, is))
    return false;
  if (old.kind == DeclKind::Function && d.kind == DeclKind::Function &&
      (as<Fn>(old).has_deduced_result || as<Fn>(d).has_deduced_result)) {
    const auto &a = as<Fn>(old), &b = as<Fn>(d);
    const TypeTree *const ta = a.tree ? a.function_kind == FunctionKind::Conversion ? a.tree->converted()
                                                                                    : a.tree->type->element
                                      : nullptr;
    const TypeTree *const tb = b.tree ? b.function_kind == FunctionKind::Conversion ? b.tree->converted()
                                                                                    : b.tree->type->element
                                      : nullptr;
    const NameTree *const ca = autoConstraint(ta), *const cb = autoConstraint(tb);
    if (bool(ca) != bool(cb) || (ca && ca->symbol != cb->symbol))
      return false;
  }
  return true;
}

// `d` declares the function `old` again.
bool Declarations::checkSameResult(const Cx &cx, const Decl &old, const Decl &d) {
  if (hasSameResult(old, d))
    return true;
  if (old.kind == DeclKind::Function && as<Fn>(old).parent && d.kind == DeclKind::Function && as<Fn>(d).tree &&
      as<Fn>(d).tree->qualified())
    return cx.failTo(d.loc, "return type of out-of-line definition of '" + u.print(as<Fn>(old).parent->type) +
                                "::" + u.operators.nameOf(as<Fn>(old)) + "' differs from that in the declaration");
  return cx.failTo(d.loc, "functions that differ only in their return type cannot be overloaded ('" + u.print(d.type) +
                              "' and '" + u.print(old.type) + "')");
}

bool Declarations::isSameInC(QualType a, QualType b) {
  if (a.quals() != b.quals())
    return false;
  if (a->kind != b->kind)
    return (a->isEnum() || b->isEnum()) && u.types.areCompatible(a, b);
  switch (a->canonical == b->canonical ? TypeKind::Void : a->kind) {
  case TypeKind::Void:
    return true;
  case TypeKind::Record:
  case TypeKind::Enum:
    return isSameTag(a, b, /*is_anonymous=*/false);
  case TypeKind::Array:
    if (a->is_unbounded != b->is_unbounded || a->count != b->count || a->is_variable || b->is_variable)
      return false;
    [[fallthrough]];
  case TypeKind::Pointer:
  case TypeKind::Atomic:
    return isSameInC(a.element(), b.element());
  case TypeKind::Function:
    return a->has_prototype == b->has_prototype && a->is_variadic == b->is_variadic &&
           isSameInC(a.element(), b.element()) &&
           std::ranges::equal(a->params, b->params, [&](QualType x, QualType y) { return isSameInC(x, y); });
  default:
    return false;
  }
}

// Of two different types of the same kind. `is_anonymous`: they are members whose own members the class around has.
bool Declarations::isSameTag(QualType a, QualType b, bool is_anonymous) {
  if (a->isEnum()) {
    auto &x = as<EnumDecl>(*a->enumeration), &y = as<EnumDecl>(*b->enumeration);
    if (!x.name || x.name != y.name || !complete(x) || !complete(y) || x.is_fixed != y.is_fixed ||
        underlying(a)->canonical != underlying(b)->canonical)
      return false;
    return x.constants.size() == y.constants.size() && std::ranges::all_of(x.constants, [&](const EnumConstant *c) {
             return std::ranges::any_of(
                 y.constants, [&](const EnumConstant *d) { return c->name == d->name && c->value == d->value; });
           });
  }
  auto &x = as<Class>(*a->record), &y = as<Class>(*b->record);
  if (x.is_union != y.is_union || x.name != y.name || (!x.name && !is_anonymous))
    return false;
  // struct S { struct S *next; }; in two scopes.
  const Unit::ComparedTags tags{&x, &y};
  if (std::ranges::find(u.compared_tags, tags) != u.compared_tags.end())
    return true;
  const bool is_x_complete = complete(x), is_y_complete = complete(y);
  if (!is_x_complete || !is_y_complete)
    return (x.is_complete || x.is_being_defined) && (y.is_complete || y.is_being_defined);
  if (x.size != y.size || x.align != y.align)
    return false;
  u.compared_tags.push(tags);
  const bool is_same = std::ranges::equal(x.fields, y.fields, [&](const Field *f, const Field *g) {
    return f->name == g->name && f->is_bit_field == g->is_bit_field && f->bit_width == g->bit_width &&
           f->align == g->align && f->is_packed == g->is_packed && f->is_anonymous == g->is_anonymous &&
           (f->is_anonymous ? isSameTag(f->type, g->type, true) : isSameInC(f->type, g->type));
  });
  u.compared_tags.pop();
  return is_same;
}

bool Declarations::checkRepeated(const Cx &cx, const Decl &d, Symbol *first) {
  const Decl *const old = first ? u.lookup.entityOf(cx, *first) : nullptr;
  return !old || isSameTag(old->type, d.type, /*is_anonymous=*/false) ||
         cx.failTo(d.loc, "type '" + u.print(d.type) + "' has incompatible definitions");
}
} // namespace lamvil::front
