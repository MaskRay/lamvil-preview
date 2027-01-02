//===- ParseChecks.cpp - What a declaration cannot say --------------------===//
#include "Front/Parser.h"

namespace lamvil::front {
// A class or enumeration has its name next to others.
static bool isTag(const Symbol &s) { return s.kind == SymbolKind::Class || s.kind == SymbolKind::Enum; }

static bool isExtern(const Symbol &s) {
  return s.tree && s.tree->kind == DeclTreeKind::Variable &&
         as<VariableTree>(s.tree)->specifiers->storage == Storage::Extern;
}

static bool isExternC(const Symbol &s) {
  return s.tree && s.tree->kind == DeclTreeKind::Variable && as<VariableTree>(s.tree)->specifiers->is_extern_c;
}

// Whether the names of `a`, a using-declaration, and of `b` exclude each other in one scope.
bool Parser::conflicts(Symbol &a, Symbol &b) {
  const Symbol *const x = targetOf(&a), *const y = targetOf(&b);
  // An enumerator has a symbol in its enumeration and one around that.
  if (!x || !y || x == y || (x->tree && x->tree == y->tree) || x->kind == SymbolKind::Using ||
      y->kind == SymbolKind::Using || x->kind == SymbolKind::Invalid || y->kind == SymbolKind::Invalid)
    return false;
  if (x->kind == SymbolKind::Set)
    return std::ranges::any_of(x->set(), [&](Symbol *e) { return conflicts(*e, b); });
  if (x->kind == SymbolKind::Namespace || y->kind == SymbolKind::Namespace)
    return false;
  // A function or variable hides a class. As clang does, a template, too. checkTypedef() knows the types.
  if (isTag(*x) || isTag(*y))
    return isTag(*x) && isTag(*y);
  if (x->kind == SymbolKind::Typedef && y->kind == SymbolKind::Typedef)
    return false;
  if (!declaresFunction(*x) || !declaresFunction(*y))
    return !isExternC(*x) || !isExternC(*y);
  // The members of a class hide those that it names.
  // The implicit ::operator new has no tree.
  if (b.scope->kind == Scope::Class || y->kind != SymbolKind::Function || !y->tree)
    return false;
  // In a block it declares the function of the namespace.
  const Scope *const home = b.scope->kind == Scope::Block ? namespaceAround(b.scope) : nullptr;
  for (const Symbol *f = x; f; f = targetOf(f->prev)) {
    if (f->kind != SymbolKind::Function || !f->tree || f->is_hidden || f == y || f->scope == home)
      continue;
    const auto &g = *as<FunctionTree>(f->tree), &h = *as<FunctionTree>(y->tree);
    const Token &word = tokens[g.base + g.extent.at];
    if (!(g.specifiers->is_extern_c && h.specifiers->is_extern_c) && !f->is_templated && !y->is_templated &&
        !u.diags.sources.isSystem(word.loc) && u.decls.isSameFunction(g, nullptr, h, nullptr))
      return true;
  }
  return false;
}

static bool isDefinition(const DeclTree &tag) {
  return tag.kind == DeclTreeKind::Class ? as<ClassTree>(&tag)->is_definition
                                         : tag.kind == DeclTreeKind::Enum && as<EnumTree>(&tag)->is_definition;
}

bool definesType(const TypeTree *type) {
  while (type && type->kind == TypeTreeKind::Qualified)
    type = type->element;
  return type && type->kind == TypeTreeKind::Tag && isDefinition(*type->decl);
}

// What needs types is left to Declarations: functions, and different names of the same type. checkKind is for
// templates.
void Parser::checkRedeclared(Symbol &s, const Token *at) {
  const Scope &in = *s.scope;
  const bool is_member = in.kind == Scope::Class;
  auto is_type = [](const Symbol &o) { return isTag(o) || o.kind == SymbolKind::Typedef; };
  auto has_error = [](const Symbol &o) {
    return o.tree && o.tree->kind == DeclTreeKind::Typedef && as<TypedefTree>(o.tree)->type->mask & HasError;
  };
  // Whether the next earlier declaration has to be looked at.
  auto visit = [&](Symbol &o) {
    // Of an anonymous struct or union in the class.
    const bool is_inner = s.kind == SymbolKind::Using && s.through();
    const bool is_field = o.kind == SymbolKind::Field || (o.kind == SymbolKind::Using && o.through());
    if (o.is_injected && !declaresFunction(s) && s.kind != SymbolKind::Field && s.kind != SymbolKind::Using)
      return complain(at, "member " + quoted(s.name) + " has the same name as its class"), false;
    if (o.is_injected && is_inner)
      return complain(at, "member of anonymous union redeclares " + quoted(s.name)), false;
    // struct A { friend int f(A); };   int f;
    if (o.is_hidden && o.kind == SymbolKind::Function && !o.is_templated && !declaresFunction(s) &&
        s.kind != SymbolKind::Using && !isTag(s))
      return complain(at, "redefinition of " + quoted(s.name) + " as different kind of symbol"), false;
    if (o.is_hidden || o.is_injected || o.kind == SymbolKind::Invalid || (s.kind == SymbolKind::Using && !is_inner))
      return true;
    if (o.kind == SymbolKind::Template && !is_inner)
      return s.kind != SymbolKind::Enumerator || declaresFunction(o) ||
             (complain(at, "redefinition of " + quoted(s.name)), false);
    if (o.kind == SymbolKind::Using && !is_field) {
      if (!conflicts(o, s))
        return true;
      // As clang does, a member hides what the class names, unless that is several functions.
      const bool is_set = declaresFunction(*targetOf(&o)) &&
                          (targetOf(&o)->kind == SymbolKind::Template || (o.target() && o.target()->prev));
      if (is_member && (s.through() || (s.kind == SymbolKind::Field && !is_set)))
        return true;
      complain(at, is_member && s.kind == SymbolKind::Field ? "duplicate member " + quoted(s.name)
                   : s.kind == SymbolKind::Typedef || (is_member && s.kind == SymbolKind::Variable && is_set)
                       ? "redefinition of " + quoted(s.name) + " as different kind of symbol"
                       : "declaration conflicts with target of using declaration already in scope");
      return false;
    }
    const bool is_same = o.kind == s.kind || is_inner || (is_field && s.kind == SymbolKind::Field);
    if (o.kind == SymbolKind::Typedef && isTag(s) && isDefinition(*s.tree))
      return complain(at, "definition of type " + quoted(s.name) + " conflicts with typedef of the same name"), false;
    if (is_type(o) && is_type(s) &&
        (!(is_member && s.is_templated && s.kind == SymbolKind::Typedef && o.kind == s.kind) || has_error(o) ||
         has_error(s)))
      return true;
    if (isTag(s) && is_field && o.kind == SymbolKind::Using)
      return complain(at, "redefinition of " + quoted(s.name) + " as different kind of symbol"), false;
    if ((isTag(o) && !is_inner) || isTag(s))
      return true;
    // Placeholders: nothing can name them then.
    const bool is_object = s.kind == SymbolKind::Variable || s.kind == SymbolKind::Field;
    // [basic.scope.scope]/5: the members of an anonymous union are none.
    const bool is_data = s.kind == SymbolKind::Field || (is_inner && s.through()->key != Tok::Union);
    if (((is_object && o.kind == s.kind) || (is_field && is_data)) && s.name->name == "_" &&
        in.kind != Scope::Namespace)
      return true;
    if ((o.kind == SymbolKind::Function && o.kind == s.kind) || (isExtern(o) && isExtern(s)))
      return false;
    const bool is_enumerator = s.kind == SymbolKind::Enumerator;
    auto storage_of = [](const Symbol &x) { return as<VariableTree>(x.tree)->specifiers->storage; };
    if (s.kind == SymbolKind::Variable && o.kind == s.kind && !is_member && s.tree->kind == DeclTreeKind::Variable &&
        o.tree && o.tree->kind == s.tree->kind && storage_of(s) != storage_of(o) &&
        (in.kind == Scope::Namespace || storage_of(s) != Storage::Static || storage_of(o) == Storage::Extern)) {
      const Storage is = storage_of(s), was = storage_of(o);
      const char *const what = is == Storage::Static    ? "static declaration of X follows non-static"
                               : was == Storage::Static ? "non-static declaration of X follows static"
                               : is == Storage::Extern  ? "extern declaration of X follows non-extern"
                                                        : "non-extern declaration of X follows extern";
      const std::string_view text = what;
      const size_t name = text.find('X');
      complain(at, std::string(text.substr(0, name)) + quoted(s.name) + std::string(text.substr(name + 1)) +
                       " declaration");
      return false;
    }
    if (is_inner) {
      complain(at, std::string("member of anonymous ") + (s.through()->key == Tok::Union ? "union" : "struct") +
                       " redeclares " + quoted(s.name));
      return false;
    }
    complain(at,
             s.kind == SymbolKind::Field || (is_member && is_object && is_same) ? "duplicate member " + quoted(s.name)
             : is_same || is_enumerator
                 ? std::string("redefinition of ") + (is_same && is_enumerator ? "enumerator " : "") + quoted(s.name)
                 : "redefinition of " + quoted(s.name) + " as different kind of symbol");
    return false;
  };
  for (Symbol *o = s.prev; o; o = o->prev) {
    if (!visit(*o))
      return;
    // An earlier typedef of the name was checked against what is older.
    if (o->kind == SymbolKind::Typedef && s.kind == SymbolKind::Typedef && !o->is_hidden && !o->is_injected)
      return;
  }
  if (!in.is_body)
    return;
  // The block of a handler of a function-try-block is in the scope of the handler, which is in that of the parameters.
  const Scope *outer = &in;
  while (outer->is_body) {
    outer = outer->parent;
    for (Symbol *o = outer->findKnown(s.name); o; o = o->prev)
      if (!visit(*o))
        return;
  }
  // The captures with an initializer are in a scope around the class of the lambda.
  const DeclTree *const f = outer->kind == Scope::Params ? outer->owner : nullptr;
  const ClassTree *const of = f && f->kind == DeclTreeKind::Function ? as<FunctionTree>(f)->owner : nullptr;
  if (of && of->lambda && of->lambda->own)
    if (Symbol *o = of->inner->parent->findKnown(s.name))
      visit(*o);
}

// `s` is declared again behind `key`, which is at `first`.
bool Parser::checkTag(const Symbol &s, Tok key, const Token *first) {
  const std::string message = u.type_trees.tagError(s.tree, key, /*has_args=*/true);
  return message.empty() || noteInTrial(first, message);
}

// Whether struct A a; cannot name `s`, which was reported, so that nothing is known about the type. `word`: the name.
bool Parser::refusesTag(const Symbol &s, Tok key, const Token *first, const Token *word, bool has_args) {
  if ((s.kind == SymbolKind::TypeParam || s.kind == SymbolKind::TemplateParam) && !has_args)
    return (noteInTrial(word, "declaration of " + quoted(s.name) + " shadows template parameter") && key == Tok::Enum &&
            noteInTrial(word, no_forward_enum)),
           true;
  const std::string message = u.type_trees.tagError(s.tree, key, has_args);
  if (message.empty())
    return false;
  const bool is_mismatch = message.starts_with("use of");
  // A union that is called a class is one.
  return !noteInTrial(is_mismatch ? first : word, message) || !is_mismatch || key == Tok::Enum ||
         s.kind == SymbolKind::Enum;
}

// A class or enumeration is declared where `o`, and what is in front of that, has its name. `is_use`: struct A a;
bool Parser::checkNamesake(const Symbol *o, Tok key, const Token *first, const Token *word, bool is_use) {
  const Token *at = word;
  std::string message;
  for (; o && !trial_depth; o = o->prev) {
    const Symbol &s = *targetOf(const_cast<Symbol *>(o));
    if (o->is_injected || o->order > u.num_orders)
      continue;
    const bool is_type = isTag(s) || (s.kind == SymbolKind::Typedef && !s.is_broken);
    if (o->kind == SymbolKind::Using && !is_use &&
        (is_type || (s.kind == SymbolKind::Template && !declaresFunction(s) && !declaresVariable(s)))) {
      at = first, message = "declaration conflicts with target of using declaration already in scope";
    } else if (isTag(s)) {
      at = first, message = "use of " + quoted(s.name) + wrong_tag;
      break;
    } else if (is_type && !is_use) {
      message = "definition of type " + quoted(s.name) + " conflicts with " + u.type_trees.kindOf(s.tree) +
                " of the same name";
    } else if (s.kind == SymbolKind::Namespace) {
      message = is_use ? std::string("implicit declaration introduced by elaborated type conflicts with a non-") +
                             spelling(key) + " type of the same name"
                       : "redefinition of " + quoted(word->ident) + " as different kind of symbol";
    }
  }
  return message.empty() || (complain(at, std::move(message)), false);
}

// What struct A or enum A finds.
Parser::Found Parser::findTag(const NameTree *n, Identifier *name, bool is_friend) {
  Found found = n ? Found{n->symbol} : lookup(name, Want::Type);
  // typedef struct A A; hides nothing.
  if (Symbol *o = targetOf(found); o && o->kind == SymbolKind::Typedef && lang.isCXX())
    for (; o; o = o->prev)
      if (isTag(*o)) {
        found.symbol = o;
        break;
      }
  if (found && !n && is_friend) {
    // Not one of a namespace further out.
    const Scope *const here = namespaceAround(scope);
    for (const Scope *out = (here->real() ? here->real() : here)->parent; out; out = out->parent)
      if (found.symbol->scope == out)
        return {};
  }
  return found;
}

// Where struct A a; declares A: in the namespace or block around.
Scope *Parser::scopeOfTag(bool is_friend) const {
  Scope *place = scope;
  while (place->kind == Scope::Class || (place->kind == Scope::Params && lang.isCXX()) ||
         place->kind == Scope::TemplateParams ||
         (is_friend && place->kind != Scope::Namespace && place->kind != Scope::Block))
    place = place->parent;
  return place->real() ? place->real() : place;
}

// Another declaration of `old`, or of that in an instance, `of`. `word`: its name.
bool Parser::checkEnumAgain(const EnumTree *old, const EnumDecl *of, const EnumTree &e, const Token *word) {
  auto type_of = [&](const EnumTree &t) { return t.underlying ? knownType(*t.underlying) : u.types.intType(); };
  const bool was_scoped = of ? of->is_scoped : old->is_scoped,
             was_fixed = of ? of->is_fixed : old->underlying || was_scoped;
  if (e.is_scoped != was_scoped)
    return complain(word, std::string("enumeration previously declared as ") + (was_scoped ? "scoped" : "unscoped")),
           false;
  if ((e.underlying || e.is_scoped) != was_fixed)
    return complain(word, std::string("enumeration previously declared with ") + (was_fixed ? "" : "non") +
                              "fixed underlying type"),
           false;
  if (!was_fixed)
    return true;
  const std::string message = u.decls.underlyingError(type_of(e), of ? of->underlying : type_of(*old));
  return message.empty() ||
         (complain(message[0] == 'e' ? word : &tokens[base + e.underlying->extent.first], message), false);
}

// A member class or enumeration that the class declares again.
bool Parser::checkSameAccess(const DeclTree &old, const Token *word) {
  if (trial_depth || old.access == access || declarationScope()->kind != Scope::Class)
    return true;
  return complain(word, quoted(old.name) + " redeclared with '" +
                            (access == Access::Public      ? "public"
                             : access == Access::Protected ? "protected"
                                                           : "private") +
                            "' access");
}

// The members that struct or union { ... }; brings to the scope around it.
void Parser::checkAnonymous(const ClassTree &c) {
  const std::string what = std::string("anonymous ") + (c.key == Tok::Union ? "union" : "struct");
  for (const DeclTree *m : c.members) {
    const DeclTree *const d = m->kind == DeclTreeKind::Template ? as<TemplateTree>(m)->pattern : m;
    const Token *const at = &tokens[m->base + m->extent.at];
    if (d && d->kind == DeclTreeKind::Function && !complain(at, "functions cannot be declared in an " + what))
      return;
    if (d && d->kind == DeclTreeKind::Field && d->access != Access::Public &&
        !complain(at, what + " cannot contain a " + (d->access == Access::Private ? "private" : "protected") +
                          " data member"))
      return;
  }
}

//===----------------------------------------------------------------------===//
// Placeholders
//===----------------------------------------------------------------------===//

std::string Parser::wordsOf(const Extent &e, uint32_t base) const {
  std::string s;
  for (const Token *p = &tokens[base + e.first]; p <= &tokens[base + e.last]; ++p) {
    const std::string_view word = isPunctuator(p->kind) || isKeyword(p->kind) ? spelling(p->kind) : textOf(*p);
    if (!s.empty() && (s.back() == ',' || (isIdentifierBody(s.back()) && isIdentifierBody(word[0]))))
      s += ' ';
    s += word;
  }
  return s;
}

std::string Parser::wordsOf(const TypeTree &type, uint32_t base) const {
  const std::string inner = type.element ? wordsOf(*type.element, base) : "";
  const bool is_pointer = !inner.empty() && (inner.back() == '*' || inner.back() == '&');
  switch (type.kind) {
  case TypeTreeKind::Builtin:
    return u.print(u.types.get(type.builtin));
  case TypeTreeKind::Auto:
    return (type.name ? wordsOf(type.name->extent, base) + " " : "") +
           (type.builtin == TypeKind::DecltypeAuto ? "decltype(auto)" : "auto");
  case TypeTreeKind::Qualified: {
    const std::string quals = type.quals & QualType::Const ? "const" : "volatile";
    return is_pointer ? inner + quals : quals + " " + inner;
  }
  case TypeTreeKind::Pointer:
  case TypeTreeKind::LValueReference:
  case TypeTreeKind::RValueReference:
    return inner + (is_pointer ? "" : " ") +
           (type.kind == TypeTreeKind::Pointer           ? "*"
            : type.kind == TypeTreeKind::LValueReference ? "&"
                                                         : "&&");
  default:
    return wordsOf(type.extent, base);
  }
}

// "T *p; -p" is wrong for each T. The analysis checks what depends on no parameter.
void Parser::checkNoPointer(const ExprTree &operand, const Token *at) {
  const ExprTree *e = &operand;
  unsigned num_stars = 0;
  for (; e->kind == ExprKind::Paren || (e->kind == ExprKind::Unary && e->op == Tok::Star); e = e->a())
    num_stars += e->kind == ExprKind::Unary;
  const Symbol *const s = e->kind == ExprKind::Name ? e->name->symbol : nullptr;
  if (!s || !s->is_local || s->kind != SymbolKind::Variable || !s->tree ||
      (s->tree->kind != DeclTreeKind::Variable && s->tree->kind != DeclTreeKind::Param))
    return;
  const TypeTree *type = as<ValueTree>(s->tree)->type;
  for (;; type = type->element)
    if (!type)
      return;
    else if (num_stars && (type->kind == TypeTreeKind::Pointer || type->kind == TypeTreeKind::Array))
      --num_stars;
    else if (type->kind != TypeTreeKind::Qualified && type->kind != TypeTreeKind::LValueReference &&
             type->kind != TypeTreeKind::RValueReference)
      break;
  if (num_stars || !type->element ||
      (type->kind != TypeTreeKind::Pointer && type->kind != TypeTreeKind::MemberPointer &&
       type->kind != TypeTreeKind::Array))
    return;
  const uint32_t from = s->tree->base;
  const TypeTree &element = *type->element;
  const std::string star = type->kind == TypeTreeKind::MemberPointer ? wordsOf(type->name->extent, from) + "::*" : "*";
  const std::string words = element.kind == TypeTreeKind::Function && element.element
                                ? wordsOf(*element.element, from) + " (" + star + ")" + wordsOf(element.extent, from)
                                : wordsOf(element, from) + (element.kind == TypeTreeKind::Pointer ? "" : " ") + star;
  complain(at, "invalid argument type '" + words + "' to unary expression");
}

// The type in front of a function with another one behind its parameters, at `trailing`, is auto. Null: there is none.
bool Parser::checkTrailing(const TypeTree *result, const Declarator &d, const Token *trailing) {
  const Scope *in = scope;
  while (in->kind == Scope::TemplateParams || in->kind == Scope::Params)
    in = in->parent;
  if (result
          ? result->mask & HasError ||
                (result->kind == TypeTreeKind::Auto && !result->name && result->builtin == TypeKind::Auto)
          : !d.id || (d.id->function_kind == FunctionKind::Plain && !(cls && d.name == cls->name && in->owner == cls)))
    return true;
  const Token *at = trailing;
  const TypeTree *type = result;
  while (type && type->element)
    type = type->element;
  if (type && type->kind >= TypeTreeKind::Pointer && type->kind <= TypeTreeKind::Complex) {
    complain(&tokens[base + type->extent.first],
             "cannot specify any part of a return type in the declaration of a deduction guide");
    return false;
  }
  for (uint32_t i = type ? type->extent.first : 1, last = type ? type->extent.last : 0; i <= last && at == trailing;
       ++i)
    switch (const Token &p = tokens[base + i]; p.kind) {
    case Tok::Const:
    case Tok::Volatile:
    case Tok::Static:
    case Tok::Extern:
    case Tok::Inline:
    case Tok::Virtual:
    case Tok::Friend:
    case Tok::Constexpr:
    case Tok::Signed:
    case Tok::Unsigned:
    case Tok::Short:
    case Tok::Long:
      break;
    default:
      at = &p;
    }
  complain(at, "function with trailing return type must specify return type 'auto', not '" +
                   (result                                                            ? wordsOf(*result)
                    : d.id->function_kind == FunctionKind::Conversion && d.id->type() ? wordsOf(*d.id->type())
                                                                                      : "void") +
                   "'");
  return false;
}

//===----------------------------------------------------------------------===//
// Packs
//===----------------------------------------------------------------------===//

bool Parser::expands(DepthMask &pattern) {
  if (!at(Tok::Ellipsis))
    return false;
  if (!(pattern & (HasPack | HasError)) && lang.isCXX()) {
    complain(t, "pack expansion does not contain any unexpanded parameter packs");
    pattern |= HasError;
  }
  pattern &= ~HasPack;
  next();
  return true;
}

void Parser::checkPacks(std::span<const ArgTree> args, const char *what) {
  for (const ArgTree &a : args)
    a.value ? checkPacks(a.value, what) : checkPacks(a.type, &tokens[base + a.first], what);
}

// Of a template template parameter that is a pack, those in its parameters are expanded with it.
void Parser::checkPacks(TemplateParamTree &p) {
  if (p.constraint && p.constraint->mask & HasPack && !p.is_pack)
    checkPacks(p.constraint->args(), "type constraint");
  if (p.is_pack && p.type)
    p.type->mask &= ~HasPack;
  const uint32_t behind = p.default_at ? p.default_at - 1 : p.extent.last + 1;
  checkPacks(p.type, &tokens[base + (p.name ? p.extent.at : behind)], "non-type template parameter type");
  for (TemplateParamTree *q : p.params)
    if (!p.is_pack)
      checkPacks(*q);
}

void Parser::checkPacksInName(NameTree &n, bool is_friend, const char *what) {
  if ((n.mask & (HasPack | HasError)) != HasPack)
    return;
  const char *const in_friend = is_friend ? "friend declaration" : nullptr;
  checkPacks(n.scope(), &tokens[base + n.extent.first], in_friend ? in_friend : "qualifier");
  checkPacks(n.type(), &tokens[base + n.extent.at], "declaration type");
  if (what)
    checkPacks(n.args(), in_friend ? in_friend : what);
  n.mask = (n.mask & ~HasPack) | HasError;
}

void Parser::failPacks(DepthMask &mask, const std::function<void(NameWalker &)> &walk, const Token *at,
                       const char *what) {
  std::vector<std::pair<uint32_t, std::string_view>> names;
  NameWalker walker;
  walker.with_expansions = false;
  walker.name = [&](const NameTree &n) {
    if (!n.symbol || !n.symbol->is_pack || n.isQualified())
      return;
    if (n.symbol->order <= lambda_order)
      lambda_has_pack = true;
    else if (std::ranges::none_of(names, [&](const auto &other) { return other.second == n.id->name; }))
      names.push_back({n.extent.at, n.id->name});
  };
  walk(walker);
  if (names.empty())
    return;
  std::ranges::sort(names);
  mask = (mask & ~HasPack) | HasError;
  complain(at,
           std::string(what) + " contains unexpanded parameter pack" + (names.size() > 1 ? "s '" : " '") +
               std::string(names[0].second) + "'" +
               (names.size() > 1 ? (names.size() > 2 ? ", '" : " and '") + std::string(names[1].second) + "'" : "") +
               (names.size() > 2 ? ", ..." : ""));
}

//===----------------------------------------------------------------------===//
// Namespaces and using-declarations
//===----------------------------------------------------------------------===//

std::string Parser::wordsOf(std::span<const ArgTree> args, uint32_t base) const {
  std::string words;
  for (const ArgTree &a : args) {
    words += words.empty() ? "<" : ", ";
    words += a.type ? wordsOf(*a.type, base) : textOf(&tokens[base], a.value ? a.value->extent : a.tmpl->extent);
    words += a.is_expansion ? "..." : "";
  }
  return words + (words.empty() ? "<>" : ">");
}

std::string Parser::qualifiedName(const ClassTree &c, const std::string &behind) const {
  std::string own = c.name ? std::string(c.name->name) : "(anonymous class)";
  if (c.tmpl && c.tmpl->is_specialization && !c.tmpl->params.empty())
    own += wordsOf(c.tmpl->args, c.base);
  if (c.tmpl && !c.tmpl->is_specialization) {
    for (size_t i = 0; i != c.tmpl->params.size(); ++i) {
      const TemplateParamTree &p = *c.tmpl->params[i];
      own += i ? ", " : "<";
      own += p.name ? std::string(p.name->name)
                    : std::string(p.param_kind == SymbolKind::TypeParam    ? "type"
                                  : p.param_kind == SymbolKind::ValueParam ? "value"
                                                                           : "template") +
                          "-parameter-" + std::to_string(p.depth) + "-" + std::to_string(i);
      own += p.is_pack ? "..." : "";
    }
    own += ">";
  }
  return qualifiedName(c.scope, own + behind);
}

// Inline namespaces are not shown around something else.
std::string Parser::qualifiedName(const Scope *s, std::string name) const {
  for (const Scope *p = s; p; p = p->parent) {
    p = p->real() ? p->real() : p;
    const std::string behind = name.empty() ? "" : "::" + name;
    if (p->kind == Scope::Class)
      return qualifiedName(*as<ClassTree>(p->owner), behind);
    if (p->kind == Scope::Namespace && p->parent && !(p->is_inline && !name.empty()))
      name =
          (p->entity() && p->entity()->name ? std::string(p->entity()->name->name) : "(anonymous namespace)") + behind;
  }
  return name;
}

std::nullptr_t Parser::failInScope(const NameTree &n, std::string message, bool is_tag) {
  // template <class T> int A<T *>::f() {} without a partial specialization.
  if (const Restore<bool> own(is_own_name, true);
      n.scope() && n.scope()->mask & ~UsesFrame && scopeOf(*n.scope()).kind == ScopeRef::Dependent) {
    if (n.mask & HasError)
      return failSilently();
    if (is_tag && !(n.scope()->symbol && n.scope()->symbol->kind == SymbolKind::TypeParam))
      return fail(&tokens[base + n.scope()->extent.first],
                  "nested name specifier for a declaration cannot depend on a template parameter");
    Extent name = n.scope()->extent;
    name.last = n.scope()->has_args ? name.at : name.last;
    return fail(&tokens[base + n.extent.at], "nested name specifier '" + textOf(&tokens[base], name) +
                                                 (n.scope()->has_args ? wordsOf(n.scope()->args(), base) : "") +
                                                 "' for declaration does not refer into a class, class template or "
                                                 "class template partial specialization");
  }
  // A class that is only declared was not entered.
  const Symbol *const of = n.scope() ? targetOf(n.scope()->symbol) : nullptr;
  const DeclTree *const pattern = of ? patternOf(*of) : nullptr;
  const ClassTree *in = cls && scope->kind != Scope::Namespace            ? cls
                        : pattern && pattern->kind == DeclTreeKind::Class ? as<ClassTree>(pattern)
                                                                          : nullptr;
  if (!in) {
    const std::string name = qualifiedName(scope);
    return failFor(n, message + " in " + (name.empty() ? "the global namespace" : "namespace '" + name + "'"), is_tag);
  }
  const std::string name = "'" + qualifiedName(*in) + "'";
  if (in->inner || (in->depth && is_tag))
    return failFor(n, message + " in " + name, is_tag);
  if (in->depth)
    return failFor(n, "out-of-line definition of '" + wordsOf(n) + "' from class " + name + " without definition");
  return n.mask & HasError ? failSilently()
                           : fail(&tokens[base + n.scope()->extent.first],
                                  "incomplete type " + name + " named in nested name specifier");
}

// The class in front of the last "::" of `n`, which is behind `lists`. `friend_at`: where a friend is.
bool Parser::checkMemberScope(const NameTree &n, const std::vector<TemplateList> &lists, const Token *friend_at) {
  const NameTree *s = n.scope();
  if (!s || trial_depth || lists.empty() || !(s->mask & ~UsesFrame) || s->mask & HasError)
    return true;
  const Symbol *const of = targetOf(s->symbol);
  if (!friend_at) {
    // template <> template <class U> void A<int>::B<U>::f() {}
    if (!of || of->kind != SymbolKind::Template || !of->is_templated || !s->in() || !s->has_args ||
        !lists.front().params.empty() || ownTreeIn(*s->in(), *s->symbol, s->args()))
      return true;
    const DeclTree *const pattern = as<TemplateTree>(of->tree)->pattern;
    if (pattern->kind != DeclTreeKind::Class)
      return true;
    failFor(n, "out-of-line definition of '" + wordsOf(n) + "' from class '" + qualifiedName(*as<ClassTree>(pattern)) +
                   "' without definition");
    return false;
  }
  // Lists of a class around the friend declaration are not its own.
  if (lists.front().params.empty() || !(s->mask & listAt(lists.front().params[0]->depth)))
    return true;
  // A<T>::A is the class itself.
  if (!s->has_args && s->scope() && s->scope()->id == s->id)
    s = s->scope();
  if (of && of->kind == SymbolKind::TypeParam)
    return bool(fail(friend_at, "friend declaration does not name a member of a class template specialization"));
  const DeclTree *const pattern = of && of->kind == SymbolKind::Template ? patternOf(*of) : nullptr;
  if (!s->has_args || (pattern && pattern->kind == DeclTreeKind::Typedef))
    return (!s->scope() && !s->has_args) ||
           fail(friend_at, "'" + wordsOf(s->extent) + "' does not name a class template");
  size_t num_lists = 0, num_undeduced = 0;
  for (const NameTree *p = s; p; p = p->scope())
    num_lists += p->has_args;
  // Not deduced: T in A<typename T::x>.
  std::vector<const NameTree *> named, scopes;
  NameWalker walker;
  walker.name = [&](const NameTree &x) { named.push_back(&x), scopes.push_back(x.scope()); };
  walker.walk(s->args());
  for (size_t i = 0; i != std::min(num_lists, lists.size()); ++i)
    for (const TemplateParamTree *p : lists[i].params)
      num_undeduced += std::ranges::none_of(named, [&](const NameTree *x) {
        return x->symbol == p->symbol && std::ranges::find(scopes, x) == scopes.end();
      });
  return !num_undeduced ||
         fail(friend_at, std::string("template parameter") + (num_undeduced == 1 ? "" : "s") +
                             " of friend declaration cannot be deduced from '" + wordsOf(s->extent) + "'");
}

// The message if the alias `word` cannot name the namespace. `s`: what it was declared as in the scope before.
std::string Parser::aliasError(const Symbol *s, const Scope &members, const Token *word) {
  while (s && s->is_hidden && s->is_templated)
    s = s->prev;
  if (s && s->kind == SymbolKind::Using && (!s->target() || targetOf(s->target())->kind == SymbolKind::Invalid))
    return {};
  if (!s || (s->kind == SymbolKind::Namespace && s->members() == &members))
    return {};
  return "redefinition of " + quoted(word->ident) +
         (s->kind != SymbolKind::Namespace ? " as different kind of symbol"
          : s->members()->symbol() != s    ? " as an alias for a different namespace"
                                           : "");
}

// `place`: what the declaration is; null if it has neither objects nor a class.
void Parser::checkAlignas(AttributeTrees attributes, const char *place) {
  for (const AttributeTree &a : attributes)
    if (const Token *const word = a.is_alignas ? &tokens[base + a.extent.first] : nullptr)
      complain(word, "'" + std::string(textOf(*word)) + "' attribute " +
                         (place          ? "cannot be applied to " + std::string(place)
                          : lang.isCXX() ? "only applies to variables, data members and tag types"
                                         : "only applies to variables and fields"));
}

// Whether they, which several namespaces have under one name and are not all functions, differ. Types can be the same.
bool Parser::isAmbiguous(std::span<Symbol *const> found) {
  auto is_type = [](const Symbol &s) {
    return s.kind == SymbolKind::Class || s.kind == SymbolKind::Enum || s.kind == SymbolKind::Typedef;
  };
  Symbol &x = *targetOf(found[0]);
  bool is_different = false;
  for (Symbol *const s : found) {
    Symbol &y = *targetOf(s);
    if (y.kind == SymbolKind::Using || y.kind == SymbolKind::Invalid)
      return false;
    // An enumerator of an unscoped enumeration has a symbol in the enumeration, which `using enum` names, and one
    // around.
    if (&x == &y || is_different || (x.kind == SymbolKind::Enumerator && x.tree == y.tree))
      continue;
    if (is_type(x) && is_type(y)) {
      const QualType a = knownType(*nameOf(x, t)), b = knownType(*nameOf(y, t));
      if (!a || !b)
        return false;
      is_different = a->canonical != b->canonical || a.quals() != b.quals();
    } else {
      is_different = x.kind != SymbolKind::Namespace || y.kind != SymbolKind::Namespace || x.members() != y.members();
    }
  }
  return is_different;
}

// A class that is no template is a Tree in the bases of a local class and an Instance in those of an instance.
bool Parser::isSameClass(const ScopeRef &a, const ScopeRef &b) {
  if (a.kind == ScopeRef::Instance && b.kind == ScopeRef::Instance)
    return a.cls == b.cls;
  auto tree = [](const ScopeRef &r) {
    const ClassTree *const t = r.kind == ScopeRef::Instance ? r.cls->tree : r.tree;
    return t && t->definition ? t->definition : t;
  };
  return tree(a) == tree(b);
}

// Each base with whether it is virtual. Leaves out those that depend on template parameters.
SmallVector<std::pair<Parser::ScopeRef, bool>> Parser::basesOf(const ScopeRef &r) {
  SmallVector<std::pair<ScopeRef, bool>> bases;
  if (r.kind == ScopeRef::Instance) {
    if (u.decls.completeBases(*r.cls))
      for (const BaseClass &b : r.cls->bases)
        bases.push_back({{.kind = ScopeRef::Instance, .cls = as<Class>(b.record)}, b.is_virtual});
  } else if (const ClassTree *const c = r.kind != ScopeRef::Tree ? nullptr
                                        : r.tree->definition     ? r.tree->definition
                                                                 : r.tree) {
    for (const BaseTree &b : c->bases)
      if (b.type)
        if (const ScopeRef base = scopeOf(*b.type, c->base);
            base.kind == ScopeRef::Instance || base.kind == ScopeRef::Tree)
          bases.push_back({base, b.is_virtual});
  }
  return bases;
}

bool Parser::hasVirtualBase(const ScopeRef &r, const ScopeRef &base) {
  return std::ranges::any_of(basesOf(r), [&](const auto &b) {
    return (b.second && isSameClass(b.first, base)) || hasVirtualBase(b.first, base);
  });
}

// Lookup::search for a class that can be local and has no Class yet.
void Parser::findMembers(const ScopeRef &r, const Identifier *id, Want want, const ScopeRef &virtual_base,
                         SmallVector<BaseMember> &found) {
  const ClassTree *c = r.kind == ScopeRef::Tree ? r.tree : r.cls->tree;
  if (c && c->definition)
    c = c->definition;
  Symbol *s = r.kind == ScopeRef::Instance && want == Want::Any ? u.findEnumerator(*r.cls, id) : nullptr;
  if (!s && c && c->inner)
    s = visible(newestIn(*c->inner, id), want);
  if (!s) {
    for (const auto &[base, is_virtual] : basesOf(r))
      findMembers(base, id, want, is_virtual ? base : virtual_base, found);
    return;
  }
  if (std::ranges::none_of(found, [&](const BaseMember &m) {
        return isSameClass(m.in, r) && m.virtual_base.kind == virtual_base.kind &&
               (virtual_base.kind == ScopeRef::None || isSameClass(m.virtual_base, virtual_base));
      }))
    found.push_back({r.kind == ScopeRef::Instance ? importIn(*r.cls, s) : s, r, virtual_base});
}

// `found`: the first of two members with that name in bases of the class `r`. The other one can hide it, if it is in a
// virtual base: struct C : virtual A, B {}, where B has the virtual base A. Sets `is_ambiguous` if none hides the
// other.
void Parser::chooseBase(const ScopeRef &r, const Identifier *id, Want want, Found &found) {
  Errors errors(u);
  Scratch scratch;
  Cx cx;
  cx.state = &scratch.state, cx.errors = &errors, cx.base = &tokens[base], cx.ignores_access = true;
  Class *const c = r.kind == ScopeRef::Tree ? u.lookup.classOfTree(cx, *r.tree) : r.cls;
  if (!c) {
    // A local class.
    SmallVector<BaseMember> members;
    findMembers(r, id, want, {}, members);
    const SmallVector<BaseMember> all = members;
    erase_if(members, [&](const BaseMember &m) {
      return m.virtual_base.kind != ScopeRef::None && std::ranges::any_of(all, [&](const BaseMember &o) {
               return !isSameClass(o.in, m.in) && hasVirtualBase(o.in, m.virtual_base);
             });
    });
    if (members.empty())
      return;
    found.symbol = members[0].symbol, found.in = members[0].in.cls;
    // Two typedefs can name one type, and what `using T::x;` names is not known here.
    auto kind_of = [](Symbol *e) { return targetOf(e)->kind; };
    found.is_ambiguous = std::ranges::any_of(members, [&](const BaseMember &m) {
      return targetOf(m.symbol) != targetOf(found.symbol) && kind_of(m.symbol) != SymbolKind::Using &&
             kind_of(found.symbol) != SymbolKind::Using &&
             (kind_of(m.symbol) != SymbolKind::Typedef || kind_of(found.symbol) != SymbolKind::Typedef);
    });
    return;
  }
  if (errors.has_failed)
    return;
  const Lookup::Place place = u.lookup.placeOf(cx, *c, id, want != Want::Any, 0);
  found.is_ambiguous = !place.owner && errors.has_failed;
  if (Symbol *const s = place.symbol ? visible(place.symbol, want) : nullptr; s && s != found.symbol)
    found.symbol = importIn(*place.owner, s), found.in = place.owner->is_open ? nullptr : place.owner;
}

std::string Parser::ambiguity(const Identifier &name, const Found &found) {
  return found.in_two_bases ? "member " + quoted(&name) + " found in multiple base classes of different types"
                            : "reference to " + quoted(&name) + " is ambiguous";
}

// Whether the scope has nothing else with the name of the using-declaration. Otherwise the name stays what it was.
bool Parser::checkConflicts(Symbol &s, const Token *at) {
  auto fail_for = [&](Symbol &old, std::string message) {
    Symbol::Rare &rare = s.ownRare(arena);
    rare.target = targetOf(&old), rare.target_class = classOfTarget(&old, nullptr);
    return complain(at, std::move(message)), false;
  };
  auto scope_of = [](const Symbol &u) {
    const NameTree *const n = u.tree ? as<UsingTree>(u.tree)->target->scope() : nullptr;
    return n && !n->has_args ? targetOf(n->symbol) : nullptr;
  };
  auto has_same_scope = [&](const Symbol &o) {
    if (o.kind != SymbolKind::Using || o.scope->kind != Scope::Class || !o.tree)
      return false;
    const auto &x = *as<UsingTree>(o.tree), &y = *as<UsingTree>(s.tree);
    const Token *const word = &tokens[x.base + x.target->extent.at], *a = &tokens[x.base + x.target->extent.first],
                       *b = &tokens[base + y.target->extent.first];
    if (x.is_typename != y.is_typename || x.is_expansion != y.is_expansion ||
        (y.target->function_kind == FunctionKind::Constructor && y.target->mask & ~UsesFrame))
      return false;
    if (y.target->function_kind == FunctionKind::Conversion &&
        textOf(&tokens[x.base], x.target->type()->extent) != textOf(&tokens[base], y.target->type()->extent))
      return false;
    if (scope_of(s) && scope_of(s) == scope_of(o))
      return true;
    // The names mean the same in the class.
    if (word - a != at - b)
      return false;
    while (a != word && a->kind == b->kind && (isPunctuator(a->kind) || textOf(*a) == textOf(*b)))
      ++a, ++b;
    return a == word;
  };
  for (Symbol *o = s.prev; o; o = o->prev) {
    const Symbol *const target = targetOf(&s);
    if (o->is_hidden && (o->is_templated || (declaresFunction(*o) && declaresFunction(*target))))
      continue;
    if (o->through() && (target->kind == SymbolKind::Using || isTag(*target)))
      continue;
    if (has_same_scope(*o))
      return fail_for(*o, "redeclaration of using declaration");
    if (target->kind == SymbolKind::Using)
      continue;
    const bool is_function = declaresFunction(*target);
    if (o->is_injected) {
      if (is_function || target->kind == SymbolKind::Typedef)
        return fail_for(*o, "member " + quoted(s.name) + " has the same name as its class");
      continue;
    }
    // A call is ambiguous only if it could be of both functions.
    if (o->kind == SymbolKind::Using && is_function && !o->through())
      continue;
    if (o->through() || conflicts(s, *o) || (o->scope->kind != Scope::Class && !u.decls.nameSameType(s, *o)))
      return fail_for(*o, "target of using declaration conflicts with declaration already in scope");
  }
  return true;
}

// Whether the scope can have what the using-declaration names.
bool Parser::checkUsing(const NameTree &n, const Token *at, const Token *word, bool is_typename) {
  const bool is_in_class = declarationScope()->kind == Scope::Class;
  const Symbol *const target = targetOf(n.symbol);
  if (n.has_args && n.function_kind == FunctionKind::Plain)
    return complain(at, "using declaration cannot refer to a template specialization");
  const char *const not_here = "using declaration cannot refer to class member";
  // Without "typename" it may name an enumerator.
  if (!target && !is_in_class &&
      (n.mask & ~UsesFrame ? is_typename : n.function_kind != FunctionKind::Plain && n.scope()))
    return complain(word, not_here);
  if (!target || !target->scope)
    return true;
  if (target->kind == SymbolKind::Namespace)
    return complain(word, "using declaration cannot refer to a namespace");
  const Scope &home = target->scope->real() ? *target->scope->real() : *target->scope;
  const bool is_enumerator = target->kind == SymbolKind::Enumerator;
  if (is_enumerator && u.since(LangOptions::CXX20))
    return true;
  if (home.kind == Scope::Class && !is_in_class)
    return complain(word, not_here);
  if ((home.kind == Scope::Namespace || home.kind == Scope::Enum) && is_in_class)
    return complain(at, "using declaration in class refers into '" +
                            (home.parent ? qualifiedName(&home) : std::string("::")) + "', which is not a class");
  return true;
}

std::string Parser::missingName(const NameTree &n, const char *what) {
  // A template without arguments has no members to name, outside of its definition.
  for (const NameTree *q = n.scope(); q; q = q->scope())
    if (q->symbol && !q->has_args && targetOf(q->symbol)->kind == SymbolKind::Template)
      return "use of class template '" + wordsOf(*q) + "' requires template arguments";
  if (const QualType known = n.scope() ? knownType(*n.scope()) : QualType())
    if (std::string message = u.lookup.scopeError(known); !message.empty())
      return message;
  return std::string("no ") + what + " named '" + wordsOf(n) + "'" + placeOf(n);
}

std::string Parser::placeOf(const NameTree &n) {
  const Restore<bool> own(is_own_name, true);
  const ScopeRef r = n.scope()     ? scopeOf(*n.scope())
                     : n.is_global ? ScopeRef{ScopeRef::Namespace, &u.global}
                                   : ScopeRef();
  if (r.kind == ScopeRef::Namespace)
    return r.space->parent ? " in namespace '" + qualifiedName(r.space) + "'" : " in the global namespace";
  if (r.kind == ScopeRef::Tree && r.tree->inner)
    return " in '" + qualifiedName(*r.tree) + "'";
  if (r.kind == ScopeRef::Instance)
    return " in '" + u.print(r.cls->type) + "'";
  if (const QualType known = n.scope()        ? knownType(*n.scope())
                             : n.scope_type() ? knownType(*n.scope_type())
                                              : QualType())
    return " in '" + u.print(known) + "'";
  return n.scope() && n.scope()->id ? " in " + quoted(n.scope()->id) : "";
}

std::string Parser::missingScope(const NameTree &n, const ScopeRef &r) {
  if (n.isQualified() ? lookupIn(r, n.id, Want::Any) : lookup(n.id, Want::Any))
    return quoted(n.id) + " is not a class, namespace, or enumeration";
  return missing(n);
}

std::string Parser::missing(const NameTree &n) {
  return n.isQualified() || n.is_global
             ? missingName(n)
             : std::string("use of undeclared ") + (n.function_kind == FunctionKind::Plain ? "identifier " : "") + "'" +
                   wordsOf(n) + "'";
}

//===----------------------------------------------------------------------===//
// Functions
//===----------------------------------------------------------------------===//

std::string qualifiersOf(unsigned quals, unsigned ref_qualifier) {
  std::string s;
  auto add = [&](bool has, const char *word) {
    if (has)
      s += (s.empty() ? "" : " ") + std::string(word);
  };
  add(quals & QualType::Const, "const");
  add(quals & QualType::Volatile, "volatile");
  add(quals & QualType::Restrict, "__restrict");
  add(ref_qualifier, ref_qualifier == 1 ? "&" : "&&");
  return s;
}

// f(void), and perhaps f(T), have none.
static bool hasParams(const FunctionTypeTree &f) {
  if (f.is_variadic || f.params.size() > 1)
    return true;
  if (f.params.empty())
    return false;
  const ParamTree &p = *f.params[0];
  const bool may_be_void = p.type->kind == TypeTreeKind::Name ||
                           (p.type->kind == TypeTreeKind::Builtin && p.type->builtin == TypeKind::Void);
  return !p.is_object && (p.name || !may_be_void);
}

void Parser::checkStatic(FunctionTree &f) {
  auto &type = *const_cast<FunctionTypeTree *>(f.type->function);
  if (f.type->kind != TypeTreeKind::Function ||
      (!type.has_trailing_result && !type.requires_clause && !type.noexcept_value))
    return;
  const DeclTree *known = f.symbol && declaresFunction(*f.symbol) ? patternOf(*f.symbol) : nullptr;
  if (!f.isStaticMember() && !(known && as<FunctionTree>(known)->isStaticMember()))
    return;
  if (type.noexcept_value && !checkNoThis(nullptr, type.noexcept_value))
    type.noexcept_value = nullptr;
  if (type.has_trailing_result && !checkNoThis(f.type->element, nullptr))
    f.type->element = invalidType(&tokens[base + f.type->extent.first]), f.type->mask |= HasError;
  else if (type.requires_clause && !checkNoThis(nullptr, type.requires_clause))
    type.requires_clause = nullptr;
}

bool Parser::checkNoThis(const TypeTree *type, const ExprTree *value) {
  const Token *at = nullptr;
  const char *word = "";
  // A field, or functions of which none is static, of this class or a base.
  auto needs_object = [&](const NameTree &n) {
    const Symbol *s = n.symbol ? targetOf(n.symbol) : nullptr;
    if (!s || (s->kind != SymbolKind::Field && !declaresFunction(*s)) || !s->scope || s->scope->kind != Scope::Class)
      return false;
    for (const Symbol *f = s->kind == SymbolKind::Field ? nullptr : s; f; f = f->prev)
      if (!declaresFunction(*f) || as<FunctionTree>(patternOf(*f))->isStaticMember())
        return false;
    Symbol *const own = findInTree(*cls, n.id, Want::Any);
    return own && targetOf(own)->tree == s->tree;
  };
  NameWalker walker;
  walker.name = [](const NameTree &) {};
  walker.expression = [&](const ExprTree &e) {
    // &A::x is no use of it.
    if (at ||
        (e.kind == ExprKind::Unary && e.op == Tok::Amp && e.a()->kind == ExprKind::Name && e.a()->name->isQualified()))
      return false;
    if (e.kind == ExprKind::This || (e.kind == ExprKind::Name && needs_object(*e.name)))
      at = &tokens[base + e.extent.at], word = e.kind == ExprKind::This ? "" : "implicitly ";
    return !at;
  };
  walker.walk(type), walker.walk(value);
  if (at)
    complain(at, "'this' cannot be " + std::string(word) + "used in a static member function declaration");
  return !at;
}

bool Parser::checkObjectIsFirst(std::span<ParamTree *const> params, const char *whole) {
  for (size_t i = 1; i < params.size(); ++i)
    if (params[i]->is_object)
      return complain(&tokens[base + params[i]->extent.first],
                      std::string("an explicit object parameter can only appear as the first parameter of the ") +
                          whole);
  return true;
}

bool Parser::checkGuide(const FunctionTree &f, const Declarator &d) {
  const Specifiers &s = *f.specifiers;
  const char *const word = s.storage == Storage::Static   ? "static"
                           : s.storage == Storage::Extern ? "extern"
                           : s.is_inline                  ? "inline"
                           : s.is_consteval               ? "consteval"
                           : s.is_constexpr               ? "constexpr"
                                                          : nullptr;
  if (word && !complain(d.at, std::string("deduction guide cannot be declared '") + word + "'"))
    return false;
  return !f.is_definition || complain(d.at, "deduction guide cannot have a function definition");
}

// What only the kind of the function and its scope allow. What is wrong is taken out of the declaration.
bool Parser::checkFunction(FunctionTree &f, const Declarator &d) {
  auto &type = *const_cast<FunctionTypeTree *>(d.type->function);
  const FunctionKind kind = f.function_kind;
  if (const TypeTree *const t = f.specifiers->type;
      t && t->kind == TypeTreeKind::Tag && !checkMayDefine(t->decl->name, "the result type of a function", d.at))
    return false;
  if (lang.standard < LangOptions::CXX14 && !type.has_trailing_result && kind != FunctionKind::Conversion) {
    const TypeTree *result = d.type->element;
    while (result && result->element &&
           (result->kind == TypeTreeKind::Qualified ||
            (result->kind >= TypeTreeKind::Pointer && result->kind <= TypeTreeKind::RValueReference)))
      result = result->element;
    if (result && result->kind == TypeTreeKind::Auto &&
        !note(d.at, "'auto' return without trailing return type; deduced return types are a C++14 extension"))
      return false;
  }
  const bool has_object = std::ranges::any_of(f.params, &ParamTree::is_object);
  if (!type.quals && !type.ref_qualifier && (kind == FunctionKind::Plain || kind == FunctionKind::Operator) &&
      !has_object)
    return true;
  const Scope &place = *declarationScope();
  const bool is_friend = f.specifiers->is_friend, is_unqualified_friend = is_friend && !f.qualified();
  // Of a scope that depends on parameters nothing is known.
  const bool is_member =
      f.qualified() ? place.kind != Scope::Namespace || !place.real() : place.kind == Scope::Class && !is_friend;
  const bool is_structor = kind == FunctionKind::Constructor || kind == FunctionKind::Destructor;
  const bool is_static =
      f.is_static || (is_member && kind == FunctionKind::Operator && (f.op == Tok::New || f.op == Tok::Delete));
  if (has_object && !checkObjectIsFirst(f.params, "function"))
    return false;
  if (has_object && f.params[0]->is_object) {
    const ParamTree &p = *f.params[0];
    const Token *const at = &tokens[base + p.extent.first];
    const char *const owner = !is_member                          ? "non-member function"
                              : kind == FunctionKind::Constructor ? "constructor"
                              : kind == FunctionKind::Destructor  ? "destructor"
                              : is_static                         ? "static function"
                              : f.specifiers->is_virtual          ? "virtual function"
                                                                  : nullptr;
    if (owner) {
      f.has_error = true;
      if (!complain(at, std::string("an explicit object parameter cannot appear in a ") + owner))
        return false;
    }
    if (!owner && (type.quals || type.ref_qualifier) &&
        !complain(at, "explicit object member function cannot have '" + qualifiersOf(type.quals, type.ref_qualifier) +
                          "' qualifier"))
      return false;
    if (p.style != InitStyle::None && !complain(at, "the explicit object parameter cannot have a default argument"))
      return false;
  }
  const char *const what = kind == FunctionKind::Constructor  ? "constructor"
                           : kind == FunctionKind::Destructor ? "destructor"
                                                              : "conversion operator";
  if (is_unqualified_friend && (is_structor || kind == FunctionKind::Conversion))
    return fail(d.at, std::string("must use a qualified name when declaring a ") + what + " as a friend"), false;
  if (is_structor && f.is_static) {
    f.is_static = false;
    if (!complain(d.at, std::string(what) + " cannot be declared 'static'"))
      return false;
  }
  const char *const ref = type.ref_qualifier == 1 ? "&" : "&&";
  f.has_error |= is_structor && (type.quals || type.ref_qualifier);
  if (is_structor && type.quals) {
    if (!complain(d.at, "'" + qualifiersOf(type.quals, 0) + "' qualifier is not allowed on a " + what))
      return false;
    type.quals = 0;
  }
  if (is_structor && type.ref_qualifier) {
    if (!complain(d.at, std::string("ref-qualifier '") + ref + "' is not allowed on a " + what))
      return false;
    type.ref_qualifier = 0;
  }
  if ((type.quals || type.ref_qualifier) && (!is_member || is_static)) {
    if (!complain(d.at, std::string(is_member ? "static " : "non-") + "member function cannot have '" +
                            qualifiersOf(type.quals, type.ref_qualifier) + "' qualifier"))
      return false;
    type.quals = type.ref_qualifier = 0;
  }
  if (kind == FunctionKind::Constructor && std::exchange(f.specifiers->type, nullptr)) {
    if (!complain(d.at, "constructor cannot have a return type"))
      return false;
    d.type->element = nullptr;
  }
  if (kind == FunctionKind::Destructor && hasParams(type))
    return fail(d.at, "destructor cannot have any parameters"), false;
  // Of the class in "friend T::S::~S();" nothing is known, and `place` is the class around the declaration.
  const NameTree *const of = is_friend && f.qualified() ? f.qualified()->scope() : nullptr;
  const bool is_dependent_friend = of && scopeOf(*of).kind == ScopeRef::Dependent;
  if (kind == FunctionKind::Destructor && place.kind == Scope::Class && place.owner && !is_dependent_friend) {
    const TypeTree *const type_name = d.id->type();
    const NameTree *const name = type_name && type_name->kind == TypeTreeKind::Name ? type_name->name : nullptr;
    if (!name || name->id != place.owner->name) {
      f.has_error = true;
      if (!complain(d.at, name && !name->symbol
                              ? "undeclared identifier '" + std::string(name->id->name) + "' in destructor name"
                              : "expected the class name after '~' to name the enclosing class"))
        return false;
    }
  }
  if (kind == FunctionKind::Conversion) {
    if (f.specifiers->type && !complain(d.at, "conversion function cannot have a return type"))
      return false;
    if (!is_member && !is_friend)
      return fail(d.at, "conversion function must be a non-static member function"), false;
    if (f.is_static)
      return fail(d.at, "conversion function must be a non-static member function"), false;
    if (hasParams(type))
      return fail(d.at, "conversion function cannot have any parameters"), false;
  }
  if (kind == FunctionKind::Literal) {
    if (place.kind != Scope::Namespace && !is_friend)
      return fail(d.at, "literal operator " + quoted(d.name) + " must be in a namespace or global scope"), false;
    if (is_extern_c)
      return fail(d.at, "literal operator must have C++ linkage"), false;
  }
  return true;
}

// The requires-clause of a function. `tt`: its template or specialization.
void Parser::checkRequires(FunctionTree &f, const Declarator &d, const TemplateTree *tt, bool is_member,
                           const Token *first) {
  ExprTree *&clause = const_cast<FunctionTypeTree *>(f.type->function)->requires_clause;
  const Token *const at = &tokens[base + clause->extent.first];
  const bool is_friend = f.specifiers->is_friend;
  if (f.specifiers->is_virtual)
    complain(at, "virtual function cannot have a requires clause");
  else if (tt && !tt->params.empty())
    return;
  else if (tt || d.id->has_args)
    complain(at, std::string(is_friend ? "friend" : "explicit") +
                     " specialization cannot have a trailing requires clause unless it declares a function template");
  else if (is_friend && f.is_templated && !f.is_definition)
    complain(first, "non-template friend declaration with a requires clause must be a definition");
  else if (!f.is_templated || !(is_member || f.is_definition))
    complain(at, "non-templated function cannot have a requires clause");
  else
    return;
  clause = nullptr;
}

// A friend with a list of template parameters.
void Parser::checkFriendTemplate(const FunctionTree &f, const Declarator &d, const TemplateTree &tt) {
  if (tt.params.empty() && !tt.is_member)
    return void(complain(d.at, "cannot declare an explicit specialization in a friend"));
  if (tt.params.empty() || f.is_definition || !cls || d.has_scope)
    return;
  if (!(Templates::maskOfConstraints(&tt, f) & listsBelow(cls->depth)))
    return;
  const Token *at = d.at;
  while (!at->is(Tok::Friend))
    --at;
  complain(at,
           "friend declaration with a constraint that depends on an enclosing template parameter must be a definition");
}

// A function or extern variable that a block declares is the one of the namespace around.
void Parser::checkLocalExtern(const Symbol &s, const Token *at) {
  if (!lang.isCXX() || trial_depth || !s.name)
    return;
  const Symbol *o = namespaceAround(scope)->find(s.name);
  while (o && o->is_hidden)
    o = o->prev;
  if (!o || o->kind == s.kind || o->order > s.order)
    return;
  // An alias of a namespace does not count, as in clang.
  if (o->kind == SymbolKind::Namespace  ? o->members()->symbol() == o
      : o->kind == SymbolKind::Template ? s.kind != SymbolKind::Function || !declaresFunction(*o)
                                        : o->kind == SymbolKind::Variable || o->kind == SymbolKind::Function)
    complain(at, "redefinition of " + quoted(s.name) + " as different kind of symbol");
}

// A requires-clause of a function type that declares no function, or behind the declarator of something else.
void Parser::refuseRequires(const FunctionTree *f) {
  const Token *word = t;
  if (f && f->type && f->type->function->requires_clause)
    for (word = &tokens[base + f->type->function->requires_clause->extent.first]; !word->is(Tok::Requires);)
      --word;
  else if (accept(Tok::Requires))
    parseConstraint();
  else
    return;
  complain(word, "trailing requires clause can only be used when declaring a function");
}

// The requires-clause of f, whose declarator is in parentheses, is behind the parameters outside: void (*f(T))(int).
void Parser::moveRequires(const FunctionTree *outer, const FunctionTree *f) {
  if (f && f->type && f->type->function->requires_clause && f != outer)
    complain(&tokens[base + f->type->function->requires_clause->extent.first] - 1,
             "trailing requires clause should be placed outside parentheses");
  if (!outer || outer == f || !outer->type || !outer->type->function->requires_clause)
    return;
  if (!f || !f->type)
    return refuseRequires(outer);
  const_cast<FunctionTypeTree *>(f->type->function)->requires_clause =
      std::exchange(const_cast<FunctionTypeTree *>(outer->type->function)->requires_clause, nullptr);
}

// override and final behind the declarator of a function, or of something that cannot have them (null).
void Parser::parseVirtSpecifiers(const Specifiers &s, FunctionTree *f, bool has_scope, bool is_template) {
  const bool is_in_class = !has_scope && declarationScope()->kind == Scope::Class;
  const bool may_be_virtual = f && !is_template && !f->is_static && f->function_kind != FunctionKind::Constructor;
  for (; lang.isCXX() && at(Tok::Identifier) && (t->ident == id_override || t->ident == id_final); next()) {
    const std::string word = quoted(t->ident);
    if (!is_in_class)
      complain(t, word + " specifier is not allowed outside a class definition");
    else if (s.is_friend)
      complain(t, word + " is invalid in friend declarations");
    else if (!may_be_virtual)
      complain(t, "only virtual member functions can be marked " + word);
    else if (std::exchange(t->ident == id_override ? f->is_override : f->is_final, true))
      complain(t, "class member already marked " + word);
  }
}

// [x = 1]. `first`: the "=" or bracket. False after an error that ends the lambda.
bool Parser::checkCaptureInit(const VariableTree &v, const Token *first) {
  const ExprTree *const list = v.init.size() == 1 && v.init[0]->kind == ExprKind::BracedList ? v.init[0] : nullptr;
  const std::string capture = "lambda capture " + quoted(v.name);
  if (v.style == InitStyle::CopyList)
    return list && list->list().empty()
           ? fail(&tokens[base + v.extent.at], "cannot deduce type for " + capture + " from initializer list"),
           false : true;
  const auto &values = v.style == InitStyle::List && list ? list->list() : v.init;
  if (values.empty())
    return note(first, "initializer missing for " + capture);
  if (values.size() > 1)
    return note(&tokens[base + values[1]->extent.first],
                "initializer for " + capture + " contains multiple expressions");
  if (v.style != InitStyle::Copy && values[0]->kind == ExprKind::BracedList)
    return note(first, "cannot deduce type for " + capture + " from " +
                           (v.style == InitStyle::List ? "nested" : "parenthesized") + " initializer list");
  return true;
}

// [x] and [&x], which name `s`. False after an error: then there is none.
bool Parser::checkCapture(const LambdaTree &l, const CaptureTree &c, Symbol &found, const Token *word) {
  const Symbol &s = *targetOf(&found);
  std::string message;
  const auto *const v = s.kind == SymbolKind::Variable && s.tree && s.tree->kind == DeclTreeKind::Variable
                            ? as<VariableTree>(s.tree)
                            : nullptr;
  if (c.by_reference ? l.captures_by_reference : l.captures_by_copy)
    message = c.by_reference ? "'&' cannot precede a capture when the capture default is '&'"
                             : "'&' must precede a capture when the capture default is '='";
  else if (s.kind == SymbolKind::Field && !found.through())
    message = "class member " + quoted(s.name) + " cannot appear in capture list as it is not a variable";
  else if (found.through() ||
           (s.kind != SymbolKind::Variable && s.kind != SymbolKind::Using && s.kind != SymbolKind::Invalid))
    message = quoted(s.name) + " in capture list does not name a variable";
  else if (v && (!s.is_local || v->specifiers->storage == Storage::Static || v->specifiers->is_thread ||
                 v->specifiers->storage == Storage::Extern))
    message = quoted(s.name) + " cannot be captured because it does not have automatic storage duration";
  if (!message.empty())
    complain(word, std::move(message));
  return message.empty();
}

// Those of the parameters must be others than those of the captures.
void Parser::checkCaptureNames(const LambdaTree &l, std::span<TemplateParamTree *const> params) {
  auto captureOf = [&](const Identifier *id) -> const CaptureTree * {
    const auto it = std::ranges::find_if(l.captures, [&](const CaptureTree &c) { return c.id() == id; });
    return id && it != l.captures.end() ? &*it : nullptr;
  };
  for (const ParamTree *p : l.call->params)
    if (captureOf(p->name))
      complain(&tokens[base + p->extent.at], "a lambda parameter cannot shadow an explicitly captured entity");
  for (const TemplateParamTree *p : params)
    if (const CaptureTree *c = p->is_invented ? nullptr : captureOf(p->name))
      complain(&tokens[base + c->extent.at], "declaration of " + quoted(p->name) + " shadows template parameter");
}

// Whether a lambda here is surely in no function and has no object, as in the initializer of a global variable.
bool Parser::isOutside() const {
  const Scope *s = scope;
  bool is_in_head = false;
  for (; s->kind == Scope::TemplateParams || s->kind == Scope::Params || s->kind == Scope::Enum; s = s->parent)
    is_in_head |= s->kind == Scope::Params;
  if (s->kind != Scope::Class)
    return s->kind == Scope::Namespace;
  // The type of a member function can use its object, and the head of a lambda can be anywhere.
  return !is_in_head && !has_object && !(s->owner->kind == DeclTreeKind::Class && as<ClassTree>(s->owner)->is_lambda);
}

// mutable, static, constexpr and consteval, in any order.
void Parser::parseLambdaSpecifiers(LambdaTree &l) {
  const Token *seen[4] = {};
  const Token *&is_mutable = seen[0], *&is_static = seen[1], *&is_constexpr = seen[2], *&is_consteval = seen[3];
  for (;; next()) {
    const int i = at(Tok::Mutable) ? 0 : at(Tok::Static) ? 1 : at(Tok::Constexpr) ? 2 : at(Tok::Consteval) ? 3 : -1;
    if (i < 0)
      break;
    if (seen[i])
      complain(t, "'" + std::string(spelling(t->kind)) + "' cannot appear multiple times in a lambda declarator");
    seen[i] = t;
  }
  FunctionTree &f = *l.call;
  Specifiers &s = *f.specifiers;
  l.is_mutable = is_mutable, s.is_constexpr = is_constexpr, s.is_consteval = is_consteval;
  if (is_constexpr && is_consteval)
    complain(is_consteval, "cannot combine with previous 'constexpr' declaration specifier");
  if (is_static)
    s.storage = Storage::Static, f.is_static = true;
  if (is_static && is_mutable)
    complain(is_static, "lambda cannot be both mutable and static");
  if (is_static && (l.captures_by_copy || l.captures_by_reference || !l.captures.empty()))
    complain(is_static, "a static lambda cannot have any captures");
  if ((is_static || is_mutable) && !f.params.empty() && f.params[0]->is_object)
    complain(&tokens[base + f.params[0]->extent.first],
             is_static ? "an explicit object parameter cannot appear in a static lambda"
                       : "a lambda with an explicit object parameter cannot be mutable");
}

// A friend that has a body here, or default arguments. `is_known`: there is an earlier declaration.
bool Parser::checkFriend(const FunctionTree &f, const Declarator &d, bool has_body, bool is_known) {
  if (trial_depth)
    return true;
  if (has_body && d.id->has_args)
    return complain(d.at, "friend function specialization cannot be defined");
  if (d.id->has_args && !d.id->isQualified()) {
    Symbol *s = d.id->symbol ? d.id->symbol : lookup(f.name, Want::Any);
    auto may_be_template = [](Symbol *o) {
      o = targetOf(o);
      return o->kind != SymbolKind::Function && declaresFunction(*o);
    };
    while (s && !may_be_template(s))
      s = s->prev;
    if (!s)
      return complain(d.at,
                      f.type->mask & ~UsesFrame || d.id->mask & ~UsesFrame
                          ? "no candidate function template was found for dependent friend function template "
                            "specialization"
                          : "no function template matches function template specialization '" + wordsOf(*d.id) + "'");
  }
  if (has_body && f.qualified()) {
    const NameTree *const s = d.id->scope();
    return complain(d.at, "friend function definition cannot be qualified with '" +
                              (s && s->id ? std::string(s->id->name) : "::") + "'");
  }
  // In a local class it is one that the block declares. A template was reported.
  if (cls && cls->function && depth == cls->depth && !f.qualified() && !d.id->has_args) {
    const Scope *s = scope;
    while (!has_body && s->kind != Scope::Namespace && !s->findKnown(f.name))
      s = s->parent;
    const Symbol *const outer = f.symbol && f.symbol->is_hidden ? f.symbol->prev : f.symbol;
    std::string message = "cannot define friend function in a local class definition";
    if (!has_body && outer) {
      const std::string space = qualifiedName(s);
      message = "cannot define friend function " + quoted(f.name) +
                " in a local class definition; did you mean '::" + (space.empty() ? "" : space + "::") +
                std::string(f.name->name) + "'?";
    }
    if (has_body || s->kind == Scope::Namespace)
      return complain(d.at, message);
  }
  if (std::ranges::none_of(f.params, [](const ParamTree *p) { return p->style != InitStyle::None; }) ||
      (has_body && !is_known))
    return true;
  return complain(d.at, std::string("friend declaration specifying a default argument must be ") +
                            (is_known ? "the only declaration" : "a definition"));
}

// They come from all declarations of the function: each parameter behind one that has one needs one, too.
bool Parser::checkDefaultArguments(const FunctionTree &f) {
  auto has = [](const FunctionTree &g, size_t i) {
    return i < g.params.size() && g.params[i]->style != InitStyle::None;
  };
  const bool is_in_block = f.symbol && f.symbol->scope->kind == Scope::Block;
  // Those of the block itself, of which each has a symbol.
  auto is_known_in_block = [&](size_t i) {
    for (const Symbol *o = f.symbol->prev; o; o = o->prev)
      if (o->kind == SymbolKind::Function && has(*as<FunctionTree>(o->tree), i) &&
          (o->is_templated ? as<FunctionTree>(o->tree)->params.size() == f.params.size()
                           : u.decls.isSameFunction(*as<FunctionTree>(o->tree), nullptr, f, nullptr)))
        return true;
    return false;
  };
  const DeclTree *first = f.symbol ? f.symbol->tree : nullptr;
  const bool is_template = first && first->kind == DeclTreeKind::Template;
  if (is_template)
    first = as<TemplateTree>(first)->pattern;
  if (first && first->kind != DeclTreeKind::Function)
    first = nullptr;
  bool is_behind = false;
  for (size_t i = 0; i != f.params.size(); ++i) {
    const ParamTree &p = *f.params[i];
    bool is_known = is_in_block && is_known_in_block(i);
    for (auto *g = as<FunctionTree>(first); g && g != &f; g = g->next_declaration())
      is_known |= has(*g, i);
    const bool is_given = has(f, i);
    const Token *const at = &tokens[base + p.extent.at];
    if (is_known && is_given && !complain(at, "redefinition of default argument"))
      return false;
    // [dcl.fct.default]/4: only a function that is not a template gets more of them later.
    if (is_template && first && first != &f && is_given && !is_known && !f.qualified() &&
        !complain(at, "default arguments cannot be added to a function template that has already been declared"))
      return false;
    if (is_behind && !is_known && !is_given && !p.is_pack && !p.sized &&
        !complain(at, "missing default argument on parameter" + (p.name ? " " + quoted(p.name) : "")))
      return false;
    is_behind |= is_known || is_given;
  }
  return true;
}

// The parameters are those of a type, not of a function that is declared.
bool Parser::checkNoDefaultArguments(const FunctionTree &f) {
  for (ParamTree *p : f.params)
    if (std::exchange(p->style, InitStyle::None) != InitStyle::None &&
        !complain(&tokens[base + p->extent.at],
                  "default arguments can only be specified for parameters in a function declaration"))
      return false;
  return true;
}

//===----------------------------------------------------------------------===//
// Specifiers
//===----------------------------------------------------------------------===//

// The first of the words `kinds` among the specifiers, or their beginning.
const Token *Parser::wordOf(const Specifiers &s, std::initializer_list<Tok> kinds) const {
  const Token *const first = &tokens[base + s.extent.first];
  for (const Token *p = first; p <= &tokens[base + s.extent.last]; p = after(p))
    if (std::ranges::find(kinds, p->kind) != kinds.end())
      return p;
  return first;
}

const Token *Parser::storageOf(const Specifiers &s) const {
  // In the order of Storage.
  static constexpr Tok words[] = {Tok::Mutable, Tok::Extern, Tok::Static, Tok::Auto, Tok::Register, Tok::Typedef};
  return s.storage == Storage::None && !s.is_mutable ? wordOf(s, {Tok::Thread, Tok::ThreadLocal})
                                                     : wordOf(s, {words[unsigned(s.storage)]});
}

// That something with "inline", "_Noreturn", "virtual" or "explicit" is no function.
std::string Parser::noFunction(Tok specifier) const {
  const bool may_be_variable = lang.isCXX() && lang.standard >= LangOptions::CXX17;
  return "'" + std::string(spelling(specifier)) + "' can only appear on " +
         (specifier == Tok::Noreturn ? "functions"
          : specifier != Tok::Inline ? "non-static member functions"
          : may_be_variable          ? "functions and non-local variables"
                                     : "functions");
}

// Takes out what a type name or a parameter can not have.
void Parser::refuseSpecifiers(Specifiers &s, SpecifierPlace place) {
  if (s.isPlain())
    return;
  const bool is_type = place == SpecifierPlace::TypeName || place == SpecifierPlace::Condition;
  const char *const message = is_type ? "type name does not allow storage class to be specified"
                                      : "invalid storage class specifier in function declarator";
  if (is_type || s.is_mutable || !(s.storage == Storage::Register || (lang.isCXX() && s.storage == Storage::Auto))) {
    if (s.storage != Storage::None || s.is_mutable)
      complain(storageOf(s), message);
    s.storage = Storage::None, s.is_mutable = false;
  }
  refuseRegister(s);
  if (std::exchange(s.is_thread, false)) {
    const Token *const word = wordOf(s, {Tok::Thread, Tok::ThreadLocal});
    complain(word, place != SpecifierPlace::Param
                       ? message
                       : "'" + std::string(textOf(*word)) + "' is only allowed on variable declarations");
  }
  const std::pair<bool *, Tok> words[] = {{&s.is_inline, Tok::Inline},       {&s.is_noreturn, Tok::Noreturn},
                                          {&s.is_virtual, Tok::Virtual},     {&s.is_explicit, Tok::Explicit},
                                          {&s.is_constexpr, Tok::Constexpr}, {&s.is_consteval, Tok::Consteval},
                                          {&s.is_constinit, Tok::Constinit}};
  for (const auto &[is_set, word] : words) {
    const bool is_constant = word == Tok::Constexpr || word == Tok::Consteval || word == Tok::Constinit;
    // if (constexpr int n = f())
    if ((is_constant && place == SpecifierPlace::Condition) || !std::exchange(*is_set, false))
      continue;
    const std::string name = is_constant ? spelling(word) : "function";
    complain(wordOf(s, {word}), is_type       ? "type name does not allow " + name + " specifier to be specified"
                                : is_constant ? "function parameter cannot be " + name
                                              : noFunction(word));
  }
}

void Parser::refuseInFriend(Specifiers &s) {
  auto refuse = [&](const Token *word) {
    complain(word, "'" + std::string(textOf(*word)) + "' is invalid in friend declarations");
  };
  if (s.storage != Storage::None || s.is_mutable || s.is_thread)
    refuse(s.is_thread ? wordOf(s, {Tok::Thread, Tok::ThreadLocal}) : storageOf(s));
  if (s.is_virtual || s.is_explicit)
    refuse(wordOf(s, {s.is_virtual ? Tok::Virtual : Tok::Explicit}));
  s.storage = Storage::None;
  s.is_mutable = s.is_thread = s.is_virtual = s.is_explicit = false;
}

void Parser::refuseRegister(const Specifiers &s) {
  if (const SourceLoc loc = tokens[base + s.extent.first].loc;
      s.storage == Storage::Register && lang.isCXX() && lang.standard >= LangOptions::CXX17 &&
      !u.diags.sources.isSystem(loc) && !u.diags.sources.ignores(RegisterVariables, loc))
    complain(storageOf(s), "ISO C++17 does not allow 'register' storage class specifier");
}

// The places where static, auto and register can not be.
void Parser::checkStorage(Specifiers &s, const Declarator &d, const Scope &home) {
  const bool is_static = s.storage == Storage::Static;
  if (lang.isCXX() && d.has_scope && scope->kind == Scope::Class && !s.is_friend && s.storage != Storage::None &&
      s.storage != Storage::Typedef) {
    const bool is_function = d.function && d.type->kind == TypeTreeKind::Function;
    if (is_static) {
      const NameTree *const qualifier = d.id ? d.id->scope() : nullptr;
      if (!(is_function && qualifier && qualifier->has_args && qualifier->mask))
        complain(storageOf(s), "'static' can only be specified inside the class definition"), s.storage = Storage::None;
      return;
    }
    if (!is_function && (s.storage != Storage::Extern || storageOf(s)->is(Tok::Extern))) {
      refuseRegister(s);
      complain(storageOf(s), "static data member definition cannot specify a storage class"), s.storage = Storage::None;
      return;
    }
  }
  if ((!is_static && s.storage != Storage::Auto && s.storage != Storage::Register) ||
      (home.kind == Scope::Class && !d.has_scope && !s.is_friend))
    return;
  const bool is_local = home.kind == Scope::Block && !d.has_scope;
  if (d.function && d.type->kind == TypeTreeKind::Function) {
    if (!is_static || is_local)
      complain(storageOf(s), is_static ? "function declared in block scope cannot have 'static' storage class"
                                       : "illegal storage class on function");
  } else if (d.asm_name.empty()) {
    refuseRegister(s);
    if (!is_static && !is_local)
      complain(d.at, "illegal storage class on file-scoped variable"), s.storage = Storage::None;
  }
}

// Of a range-based for.
void Parser::checkLoopVariable(Specifiers &s, const Declarator &d, const char *what) {
  if (s.storage == Storage::Typedef)
    return void(complain(d.at, "for range declaration must declare a variable"));
  checkStorage(s, d, *scope);
  if (!checkSpecifiers(s, d, *scope, /*is_template=*/false) || (s.storage == Storage::None && !s.is_thread))
    return;
  const Token *const word = s.is_thread ? wordOf(s, {Tok::Thread, Tok::ThreadLocal}) : storageOf(s);
  complain(&tokens[base + s.extent.first], what + std::string(" variable ") + quoted(d.name) +
                                               " may not be declared '" + std::string(textOf(*word)) + "'");
}

// `tag`: the class or enumeration that the specifiers declare, or null.
bool Parser::checkEmptyDeclaration(const Specifiers &s, const DeclTree *tag) {
  if (const Tok word = s.constantWord(); word != Tok::Eof) {
    const std::string key = spelling(tag && tag->kind == DeclTreeKind::Class ? as<ClassTree>(tag)->key : Tok::Enum);
    if (!complain(wordOf(s, {word}), tag ? key + " cannot be marked " + spelling(word)
                                         : spelling(word) + std::string(" can only be used in variable and function "
                                                                        "declarations")))
      return false;
  }
  if (s.is_inline && !complain(wordOf(s, {Tok::Inline}), noFunction(Tok::Inline)))
    return false;
  if (s.is_noreturn && !complain(wordOf(s, {Tok::Noreturn}), noFunction(Tok::Noreturn)))
    return false;
  if (const Tok word = s.is_virtual ? Tok::Virtual : Tok::Explicit;
      (s.is_virtual || s.is_explicit) && !complain(wordOf(s, {word}), noFunction(word)))
    return false;
  if (s.is_friend && s.type) {
    unsigned quals = 0;
    for (const TypeTree *p = s.type; p && p->kind == TypeTreeKind::Qualified; p = p->element)
      quals |= p->quals;
    for (const auto &[bit, word] : std::initializer_list<std::pair<unsigned, Tok>>{
             {QualType::Const, Tok::Const}, {QualType::Volatile, Tok::Volatile}, {QualType::Restrict, Tok::Restrict}})
      if (quals & bit &&
          !complain(wordOf(s, {word}), "'" + std::string(spelling(word)) + "' is invalid in friend declarations"))
        return false;
  }
  return !s.is_mutable || complain(wordOf(s, {Tok::Mutable}), "'mutable' can only be applied to member variables");
}

bool Parser::checkQualifiedTag(const Scope &place, const NameTree &n, const Specifiers &s, const Token *word,
                               bool is_special) {
  if (trial_depth || s.is_friend || n.mask & (HasError | HasPack))
    return true;
  if (place.kind == Scope::Class && !is_special) {
    const bool is_own = n.scope() && classTreeOf(scopeOf(*n.scope())) == place.owner;
    return complain(word, is_own ? "extra qualification on member " + quoted(n.id)
                                 : "non-friend class member " + quoted(n.id) + " cannot have a qualified name");
  }
  if (place.kind == Scope::Block && !(scope->kind == Scope::Class && cls->function == function)) {
    const bool is_global = n.is_global && !n.scope();
    return complain(word, "definition or redeclaration of " + quoted(n.id) + " " +
                              (is_global ? "cannot name the global scope" : "not allowed inside a function"));
  }
  return is_special || n.has_args || checkEnclosed(n, std::string(n.id->name), place, word);
}

// Specifiers that only functions, or only members, have. What is wrong is taken out of `s`.
bool Parser::checkSpecifiers(Specifiers &s, const Declarator &d, const Scope &home, bool is_template) {
  const bool is_linked = s.storage == Storage::Extern || s.storage == Storage::Register || s.storage == Storage::Auto;
  if (!s.is_friend && !s.is_virtual && !s.is_explicit && !s.is_mutable && !s.is_inline && !s.is_noreturn &&
      !s.is_thread && !s.is_constinit && !s.is_consteval && !is_linked &&
      !(s.is_constexpr && (s.storage == Storage::Typedef || lang.standard < LangOptions::CXX20)))
    return true;
  const bool is_function = d.function && d.type->kind == TypeTreeKind::Function;
  const bool is_in_class = home.kind == Scope::Class && !d.has_scope;
  const bool is_member = is_in_class && !s.is_friend;
  const bool is_local = home.kind == Scope::Block && !d.has_scope;
  const FunctionKind kind = is_member && !s.type && d.name == home.owner->name ? FunctionKind::Constructor
                            : d.id                                             ? d.id->function_kind
                                                                               : FunctionKind::Plain;
  auto wrong = [&](bool &flag, std::string message, std::initializer_list<Tok> words) {
    flag = false;
    return complain(wordOf(s, words), std::move(message));
  };
  if (const Tok word = s.constantWord(); word != Tok::Eof) {
    const std::string name = spelling(word);
    const std::string message = s.storage == Storage::Typedef    ? "typedef cannot be " + name
                                : s.is_constinit && is_function  ? name + " can only be used in variable declarations"
                                : s.is_consteval && !is_function ? name + " can only be used in function declarations"
                                : d.id && d.id->function_kind == FunctionKind::Destructor &&
                                        (s.is_consteval || lang.standard < LangOptions::CXX20)
                                    ? "destructor cannot be declared " + name
                                    : "";
    if (!message.empty()) {
      // Clang takes a variable for one with constexpr.
      s.is_constexpr = s.is_consteval && !is_function && s.storage != Storage::Typedef;
      s.is_consteval = s.is_constinit = false;
      if (!complain(wordOf(s, {word}), message))
        return false;
    }
  }
  if (s.is_virtual) {
    const bool is_alloc =
        is_member && kind == FunctionKind::Operator && d.id && (d.id->op == Tok::New || d.id->op == Tok::Delete);
    const char *const message =
        is_function && d.has_scope                       ? "'virtual' can only be specified inside the class definition"
        : is_member && kind == FunctionKind::Constructor ? "constructor cannot be declared 'virtual'"
        : !is_function || !is_member || s.storage == Storage::Static || is_alloc
            ? "'virtual' can only appear on non-static member functions"
        : is_template                                  ? "'virtual' cannot be specified on member function templates"
        : as<ClassTree>(home.owner)->key == Tok::Union ? "unions cannot have virtual functions"
        : s.is_constexpr && lang.standard < LangOptions::CXX20 && at(Tok::LBrace)
            ? "virtual function cannot be constexpr"
            : nullptr;
    if (message) {
      if (!wrong(s.is_virtual, message, {Tok::Virtual}))
        return false;
    } else {
      const TypeTree *result = kind == FunctionKind::Conversion ? d.id->type() : d.type->element;
      while (result && result->kind != TypeTreeKind::Auto)
        result = result->element;
      if (result && !complain(wordOf(s, {Tok::Virtual}), "function with deduced return type cannot be virtual"))
        return false;
    }
  }
  if (s.is_explicit) {
    const char *const message = !is_function ? "'explicit' can only appear on non-static member functions"
                                : !is_member ? "'explicit' can only be specified inside the class definition"
                                : kind != FunctionKind::Constructor && kind != FunctionKind::Conversion
                                    ? "'explicit' can only be applied to a constructor or conversion function"
                                    : nullptr;
    if (message && !(d.id && d.id->function_kind == FunctionKind::Plain && !s.type && !is_member) &&
        !wrong(s.is_explicit, message, {Tok::Explicit}))
      return false;
  }
  if (s.is_mutable) {
    const TypeTreeKind type = d.type->kind;
    const bool is_reference = type == TypeTreeKind::LValueReference || type == TypeTreeKind::RValueReference;
    const char *const message =
        is_function    ? is_member ? "'mutable' cannot be applied to functions" : "illegal storage class on function"
        : !is_member   ? "'mutable' can only be applied to member variables"
        : is_reference ? "'mutable' cannot be applied to references"
        : type == TypeTreeKind::Qualified && d.type->quals & QualType::Const ? "'mutable' and 'const' cannot be mixed"
                                                                             : nullptr;
    if (message && !is_member && !is_function)
      complain(d.at, message), s.is_mutable = false;
    else if (message && !wrong(s.is_mutable, message, {Tok::Mutable}))
      return false;
  }
  if (is_linked && is_member && !complain(storageOf(s), "storage class specified for a member declaration"))
    return false;
  const bool is_static = s.storage == Storage::Static;
  if (s.is_thread && (is_function || (is_member && !is_static)) &&
      !wrong(s.is_thread, "'thread_local' is only allowed on variable declarations", {Tok::Thread, Tok::ThreadLocal}))
    return false;
  const bool is_automatic = is_local && !is_function && !is_static && s.storage != Storage::Extern;
  if (s.is_thread && !s.may_run_code && is_automatic) {
    const Token *const word = wordOf(s, {Tok::Thread, Tok::ThreadLocal});
    if (!wrong(s.is_thread, "'" + std::string(textOf(*word)) + "' variables must have global storage", {word->kind}))
      return false;
  }
  if (s.is_noreturn && !(is_function && s.storage != Storage::Typedef) &&
      !wrong(s.is_noreturn, noFunction(Tok::Noreturn), {Tok::Noreturn}))
    return false;
  if (s.is_inline && is_member && !is_function && !is_static &&
      !wrong(s.is_inline, noFunction(Tok::Inline), {Tok::Inline}))
    return false;
  if (s.is_constinit && is_automatic && !s.is_thread &&
      !wrong(s.is_constinit, "local variable cannot be declared 'constinit'", {Tok::Constinit}))
    return false;
  return !s.is_inline || !is_local ||
         wrong(s.is_inline, "inline declaration of " + quoted(d.name) + " not allowed in block scope", {Tok::Inline});
}
} // namespace lamvil::front
