//===- ParseTypes.cpp - Specifiers, declarators, attributes ---------------===//
#include "Front/Parser.h"

namespace lamvil::front {
TypeTree *Parser::typeTree(TypeTreeKind kind, const Token *first, TypeTree *element) {
  TypeTree *type = arena.create<TypeTree>();
  type->kind = kind, type->element = element;
  type->mask = element ? element->mask : 0;
  type->extent = extent(first);
  return type;
}

TypeTree *Parser::qualified(TypeTree *type, unsigned quals, const Token *first) {
  if (!type || !quals)
    return type;
  TypeTree *q = typeTree(TypeTreeKind::Qualified, first, type);
  q->quals = quals;
  return q;
}

//===----------------------------------------------------------------------===//
// Attributes
//===----------------------------------------------------------------------===//

bool Parser::atAttributeName() const {
  if (at(Tok::Identifier) || isKeyword(t->kind))
    return true;
  // [[and]]. Brackets have no text.
  static constexpr Tok brackets[] = {Tok::LParen, Tok::RParen, Tok::LBracket, Tok::RBracket, Tok::LBrace, Tok::RBrace};
  return isPunctuator(t->kind) && std::ranges::find(brackets, t->kind) == std::end(brackets) &&
         isIdentifierBody(textOf(*t)[0]);
}

// Behind the name. Arguments are only read where the analysis uses them.
static bool hasStringArgAt(std::string_view name, unsigned arg) {
  if (name == "annotate" || name == "annotate_type")
    return arg == 0;
  if (name == "enable_if")
    return arg == 1;
  if (name == "diagnose_if")
    return arg == 1 || arg == 2;
  static constexpr std::string_view names[] = {"abi_tag",
                                               "alias",
                                               "btf_decl_tag",
                                               "btf_type_tag",
                                               "cfi_salt",
                                               "deprecated",
                                               "error",
                                               "ifunc",
                                               "no_sanitize",
                                               "no_specializations",
                                               "nodiscard",
                                               "pcs",
                                               "section",
                                               "suppress",
                                               "swift_attr",
                                               "swift_name",
                                               "target",
                                               "target_clones",
                                               "target_version",
                                               "tls_model",
                                               "type_visibility",
                                               "unavailable",
                                               "unsafe_buffer_usage",
                                               "visibility",
                                               "warn_unused_result",
                                               "warning",
                                               "weakref"};
  return std::ranges::find(names, name) != std::end(names);
}

static const Token *suffixedStringArg(std::string_view name, std::span<const Token> list) {
  if (list.size() <= 2)
    return nullptr;
  unsigned arg = 0, depth = 0;
  bool only_strings = true;
  for (const Token &tok : list.subspan(1, list.size() - 2)) {
    if (tok.is(Tok::LParen)) {
      ++depth;
    } else if (tok.is(Tok::RParen)) {
      --depth;
    } else if (tok.is(Tok::LBracket) || tok.is(Tok::LBrace)) {
      ++depth, only_strings = false;
    } else if (tok.is(Tok::RBracket) || tok.is(Tok::RBrace)) {
      --depth;
    } else if (!depth && tok.is(Tok::Comma)) {
      ++arg, only_strings = true;
    } else if (tok.is(Tok::String)) {
      if (only_strings && hasStringArgAt(name, arg) && textOf(tok).back() != '"')
        return &tok;
    } else {
      only_strings = false;
    }
  }
  return nullptr;
}

bool Parser::parseAttribute(std::vector<AttributeTree> &out, const Identifier *space, bool in_brackets,
                            uint32_t place) {
  const Token *const first = in_brackets && t[-1].is(Tok::ColonColon) ? t - 2 : t;
  if (!atAttributeName())
    return expected("identifier"), false;
  AttributeTree a;
  a.scope = space, a.in_brackets = in_brackets;
  a.name = at(Tok::Identifier) ? t->ident : &u.identifiers.get(textOf(*t));
  next();
  const std::span<const Token> list = at(Tok::LParen) ? std::span(t, after(t)) : std::span<const Token>();
  const WrittenAttribute w = a.written();
  // "int *__attribute__((a)) x" is about x.
  if (!in_brackets && (place == AttributePlaces::OnType || place == AttributePlaces::OnChunk))
    place = 0;
  a.rule = w.rule(lang.isCXX()), a.is_placed = place;
  std::string error = a.rule ? w.checkArguments(*a.rule, list) : "";
  if (a.rule && error.empty())
    error = w.checkPlace(*a.rule, place);
  if (!error.empty() || (in_brackets && !a.rule && (!space || !w.spelling()))) {
    t += list.size();
    if (!error.empty())
      complain(first, error);
    return true;
  }
  const std::string_view name = plainAttribute(a.name->name);
  if (a.rule || ((!in_brackets || (space && plainAttribute(space->name) == "clang")) && name == "annotate"))
    if (const Token *const bad = suffixedStringArg(name, list)) {
      t += list.size();
      complain(bad, "string literal with user-defined suffix cannot be used here");
      return true;
    }
  if (at(Tok::LParen)) {
    const Token *const end = after(t);
    static constexpr std::string_view with_values[] = {"aligned",
                                                       "vector_size",
                                                       "ext_vector_type",
                                                       "neon_vector_type",
                                                       "neon_polyvector_type",
                                                       "constructor",
                                                       "destructor",
                                                       "init_priority",
                                                       "enable_if",
                                                       "assume",
                                                       "visibility",
                                                       "section",
                                                       "alias",
                                                       "ifunc",
                                                       "tls_model",
                                                       "abi_tag",
                                                       "target",
                                                       "cleanup",
                                                       "weakref",
                                                       "unavailable",
                                                       "pass_object_size",
                                                       "pass_dynamic_object_size",
                                                       "type_visibility",
                                                       "alloc_size"};
    if (peek().is(Tok::Identifier))
      a.word = t[1].ident;
    if (std::find(std::begin(with_values), std::end(with_values), name) != std::end(with_values)) {
      next();
      const InBrackets brackets(*this);
      SmallVector<ExprTree *> args;
      if (!parseList(args, Tok::RParen))
        return false;
      for (const ExprTree *e : args)
        a.mask |= e->mask;
      a.args = save(args);
    }
    if (is_failed)
      return false;
    t = end, is_half_read = false;
  }
  a.extent = extent(first);
  out.push_back(a);
  return true;
}

void Parser::checkPlaces(std::span<AttributeTree> attributes, uint32_t place) {
  for (AttributeTree &a : attributes)
    if (a.rule && !std::exchange(a.is_placed, true))
      if (const std::string error = a.written().checkPlace(*a.rule, place); !error.empty())
        complain(&tokens[base + a.extent.first], error);
}

const Token *Parser::afterAttributes(const Token *p) const {
  for (;;)
    if ((p->is(Tok::Attribute) || p->is(Tok::Alignas)) && p[1].is(Tok::LParen))
      p = after(p + 1);
    else if (p->is(Tok::LBracket) && p[1].is(Tok::LBracket))
      p = after(p);
    else
      return p;
}

void Parser::refuseLists() {
  const Token *const first = t;
  while (atList())
    t = after(at(Tok::Alignas) ? t + 1 : t);
  if (t != first)
    complain(first, "an attribute list cannot appear here");
}

void Parser::refuseInFront() {
  const Token *const first = t, *const p = afterAttributes(t);
  const bool is_gnu = at(Tok::Attribute);
  if (p->is(Tok::Using) || p->is(Tok::Namespace) || p->is(Tok::Template) || p->is(Tok::StaticAssert) ||
      (p->is(Tok::Asm) && !is_gnu) || (p->is(Tok::Inline) && p[1].is(Tok::Namespace)) ||
      (p->is(Tok::Extern) && (p[1].is(Tok::Template) || (p[1].is(Tok::String) && !is_gnu))))
    t = p;
  if (t != first && !at(Tok::Using))
    complain(first, "an attribute list cannot appear here");
  else if (t != first && first->is(Tok::Alignas))
    complain(first, "'alignas' attribute only applies to variables, data members and tag types");
}

// All that follow, alignas as well.
void Parser::readAttributes(std::vector<AttributeTree> &out, uint32_t place, bool takes_lists) {
  while (atAttribute() && !is_failed) {
    if (!takes_lists && atList()) {
      refuseLists();
      continue;
    }
    const Token *const first = t;
    if (accept(Tok::Alignas)) {
      AttributeTree a;
      a.is_alignas = true, a.name = &u.identifiers.get("alignas");
      if (!expect(Tok::LParen))
        return;
      const InBrackets brackets(*this);
      if (!(a.type = parseTypeBefore({Tok::RParen, Tok::Ellipsis}))) {
        ExprTree *e = parseAssignment();
        if (!e)
          return;
        a.args = save(std::vector<ExprTree *>{e});
      }
      DepthMask &own = a.type ? a.type->mask : a.args[0]->mask;
      if (!expands(own)) {
        checkPacks(a.type, &tokens[base + (a.type ? a.type->extent.first : 0)], "expression");
        if (!a.type)
          checkPacks(a.args[0]);
      } else {
        a.is_expansion = a.type;
        if (!a.type)
          a.args = save(std::vector<ExprTree *>{exprTree(ExprKind::Expansion, first, first, a.args[0])});
      }
      a.mask = own;
      expect(Tok::RParen);
      a.extent = extent(first);
      out.push_back(a);
      continue;
    }
    if (accept(Tok::Attribute)) {
      const Token *const end = after(t);
      if (!expect(Tok::LParen) || !expect(Tok::LParen))
        return;
      while (!is_failed && !at(Tok::RParen)) {
        if (accept(Tok::Comma))
          continue;
        if (!atAttributeName()) {
          if (!note(t, "expected ')'"))
            return;
          t = end;
          break;
        }
        Part part(*this);
        if (!parseAttribute(out, nullptr, false, place) && !part.skip(Tok::RParen))
          return;
      }
      if (t != end && (!expect(Tok::RParen) || !expect(Tok::RParen)))
        return;
      continue;
    }
    const Token *const end = after(t);
    next(), next();
    // The macro __clang__ stands for _Clang.
    auto scope_at = [&](const Token &p) -> const Identifier * {
      return p.is(Tok::Identifier)                   ? p.ident
             : p.is(Tok::Number) && textOf(p) == "1" ? &u.identifiers.get("_Clang")
                                                     : nullptr;
    };
    const Identifier *common = nullptr;
    if (at(Tok::Using) && scope_at(peek())) {
      common = scope_at(peek());
      next(), next();
      if (!expect(Tok::Colon))
        return;
    }
    while (!is_failed && !at(Tok::RBracket)) {
      if (accept(Tok::Comma))
        continue;
      if (!atAttributeName() && !(peek().is(Tok::ColonColon) && scope_at(*t))) {
        if (!note(t, "expected ']'"))
          return;
        break;
      }
      const Identifier *space = common;
      if (peek().is(Tok::ColonColon)) {
        space = scope_at(*t);
        next(), next();
      }
      Part part(*this);
      const Token *const word = t;
      if (!parseAttribute(out, space, true, place) && !part.skip(end))
        return;
      if (t == end)
        break;
      if (at(Tok::Ellipsis))
        complain(t, "attribute '" + std::string(textOf(*word)) + "' cannot be used as an attribute pack"), next();
    }
    if (!is_failed)
      t = end;
  }
}

//===----------------------------------------------------------------------===//
// Specifiers
//===----------------------------------------------------------------------===//

TypeTree *Parser::invalidType(const Token *first) {
  TypeTree *type = typeTree(TypeTreeKind::Builtin, first);
  type->builtin = TypeKind::Int, type->mask = HasError;
  return type;
}

TypeTree *Parser::builtinType(TypeKind kind, const Token *first) {
  TypeTree *type = typeTree(TypeTreeKind::Builtin, first);
  type->builtin = kind;
  return type;
}

bool Parser::atHalfVector(const Specifiers &s) const {
  if (s.storage != Storage::Typedef || !atWord("__fp16"))
    return false;
  const Token *p = t;
  while (!p->is(Tok::Semi) && !p->is(Tok::Eof) &&
         !(p->is(Tok::Identifier) && plainAttribute(p->ident->name) == "vector_size"))
    ++p;
  return p->is(Tok::Identifier);
}

// "T x" and the like, where T names no type.
bool Parser::isUnknownTypeAhead() {
  const Token *p = t;
  if (p->is(Tok::ColonColon))
    ++p;
  while (p->is(Tok::Identifier)) {
    ++p;
    if (p->is(Tok::Less) && !(p = afterArgs(p)))
      return false;
    if (!p->is(Tok::ColonColon) || !p[1].is(Tok::Identifier))
      break;
    ++p;
  }
  if (p == t)
    return false;
  while (p->is(Tok::Star) || p->is(Tok::Amp) || p->is(Tok::AmpAmp) || p->isQualifier())
    ++p;
  if (p->is(Tok::LParen))
    return p[1].is(Tok::Star) || (lang.isCXX() && (p[1].is(Tok::Amp) || p[1].is(Tok::AmpAmp)));
  return p->is(Tok::Identifier) || p->is(Tok::Operator);
}

// The same at the beginning of a statement: "T x" and "T<...> x".
bool Parser::isUnknownDeclaration() {
  if (!at(Tok::Identifier) || !(peek().is(Tok::Identifier) || peek().is(Tok::Less)))
    return false;
  const Token *p = peek().is(Tok::Less) ? afterArgs(t + 1) : t + 1;
  // Unknown<int>::type *x
  while (p && p != t + 1 &&
         ((p->is(Tok::ColonColon) && p[1].is(Tok::Identifier)) || p->is(Tok::Star) || p->is(Tok::Amp) ||
          p->is(Tok::AmpAmp)))
    p += p->is(Tok::ColonColon) ? 2 : 1;
  const Symbol *s = p && p->is(Tok::Identifier) ? lookup(t->ident, Want::Any).symbol : nullptr;
  if (!p || !p->is(Tok::Identifier) || (s && s->kind != SymbolKind::Invalid && s->kind != SymbolKind::Template))
    return false;
  if (!s || p == t + 1 || !(p[-1].is(Tok::Star) || p[-1].is(Tok::Amp) || p[-1].is(Tok::AmpAmp)))
    return true;
  // is_known<T> && x
  Trial trial(*this);
  const NameTree *n = parseName(NameUse::Type);
  return !n || !n->symbol || namesType(n->symbol) || namesTemplate(n->symbol) != n->has_args;
}

TypeTree *Parser::parseUnknownType(NameUse use) {
  const Token *const first = t;
  NameTree *outer = nullptr;
  ScopeRef r;
  if (accept(Tok::ColonColon)) {
    outer = make<NameTree>(first);
    outer->is_global = true;
    r = {ScopeRef::Namespace, &u.global};
  }
  // Of A::B<int>::C, the first that nothing declares.
  std::string message;
  const Token *at_name = t;
  bool is_known = false;
  while (at(Tok::Identifier)) {
    NameTree *n = make<NameTree>(first, t);
    n->id = t->ident, n->is_global = outer && !outer->id;
    if (outer && !n->is_global)
      n->ownRare(arena).scope = outer;
    const Token *const word = t;
    next();
    if (message.empty()) {
      at_name = word;
      const Found found = outer ? lookupIn(r, n->id, Want::Any) : lookup(n->id, Want::Any);
      n->symbol = found, n->setIn(found.in, arena);
      n->mask = outer ? outer->mask : 0;
      if (n->symbol && !n->in())
        n->mask |= maskOf(n->symbol);
      if (found.is_ambiguous)
        message = ambiguity(*n->id, found);
    }
    if (at(Tok::Less) && message.empty() && n->symbol && namesTemplate(n->symbol)) {
      // A template with an error in its arguments.
      if (!parseTemplateArgs(*n))
        return nullptr;
      is_known |= (n->mask & HasError) != 0;
    } else if (at(Tok::Less)) {
      if (message.empty() && !n->symbol && r.kind == ScopeRef::Dependent)
        message = "use 'template' keyword to treat " + quoted(n->id) + " as a dependent template name";
      else if (message.empty() && !n->symbol)
        message =
            use == NameUse::Base && outer ? "unknown template name " + quoted(n->id) : missingName(*n, "template");
      const Token *const end = afterArgs(t);
      if (!end)
        break;
      t = end;
    }
    const bool is_scope = at(Tok::ColonColon);
    if (message.empty() && !(is_scope && n->symbol && visible(n->symbol, Want::Scope))) {
      message = is_scope ? missingScope(*n, r) : outer ? missingName(*n, "type") : "unknown type name " + quoted(n->id);
    }
    if (!is_scope)
      break;
    next();
    if (message.empty())
      r = scopeOf(*n);
    outer = n;
  }
  is_known |= at_name->is(Tok::Identifier) && u.isBroken(at_name->ident);
  has_noted |= is_known;
  return is_known || note(at_name, std::move(message)) ? invalidType(first) : nullptr;
}

// A type specifier in clang's words: `basic`, or the first token of `type`.
std::string Parser::specifierOf(const TypeTree *type, Tok basic) const {
  if (!type)
    return basic == Tok::Bool && lang.standard < LangOptions::C23 ? "_Bool" : spelling(basic);
  const Token &first = tokens[base + type->extent.first];
  switch (first.kind) {
  case Tok::Decltype:
    return type->kind == TypeTreeKind::Auto ? "decltype(auto)" : "(decltype)";
  case Tok::Class:
  case Tok::Struct:
  case Tok::Union:
  case Tok::Enum:
  case Tok::Atomic:
  case Tok::Typeof:
  case Tok::TypeofUnqual:
    return spelling(first.kind);
  default:
    return type->kind == TypeTreeKind::Auto        ? first.is(Tok::AutoType) ? "__auto_type" : "auto"
           : type->kind == TypeTreeKind::Transform ? std::string(textOf(first))
                                                   : "type-name";
  }
}

// `may_lack_type`: constructors, conversions and destructors have none.
bool Parser::parseSpecifiers(Specifiers &s, bool is_type_only, bool may_lack_type, Typename rule, bool is_single,
                             NameTree *read) {
  const Token *const first = read ? &tokens[base + read->extent.first] : t;
  const char *const place = std::exchange(place_of_type, nullptr);
  unsigned quals = 0, num_long = 0;
  // Where the first of these words is, for errors.
  const Token *sign = nullptr, *width = nullptr, *complex = nullptr;
  bool is_signed = false, is_unsigned = false, is_short = false, is_complex = false, is_atomic = false;
  TypeTree *type = nullptr;
  Tok basic = Tok::Eof;
  ExprTree *bit_width = nullptr;
  std::vector<AttributeTree> attributes;
  auto has_type = [&] {
    return type || basic != Tok::Eof || is_signed || is_unsigned || is_short || num_long || is_complex;
  };
  // Of two words of a kind the first one counts.
  auto refuse_second = [&](const Token *at, const std::string &old) {
    complain(at, "cannot combine with previous '" + old + "' declaration specifier");
  };
  const unsigned num_errors = u.diags.num_earlier;
  // What it defines has to be known.
  auto declares = [](const TypeTree *q) {
    return definesType(q) && (q->decl->name || q->decl->kind == DeclTreeKind::Enum);
  };
  auto set_type = [&](const Token *at, TypeTree *q) {
    if (!type && basic == Tok::Eof)
      type = q;
    else if (q && !(q->mask & HasError) && !(type && type->mask & HasError) && !errorsSince(num_errors))
      refuse_second(at, specifierOf(type, basic));
    if (declares(q))
      type = q, basic = Tok::Eof;
  };
  Tok storage_word = Tok::Eof;
  auto set_storage = [&](Storage storage) {
    if (storage_word != Tok::Eof && storage_word != t->kind)
      return refuse_second(t, spelling(storage_word));
    storage_word = t->kind;
    if (storage == Storage::None)
      s.is_mutable = true;
    else
      s.storage = storage;
  };
  auto set_constant = [&](bool &is_set) {
    if (const Tok old = s.constantWord(); old != Tok::Eof && !is_set)
      return refuse_second(t, spelling(old));
    is_set = true;
  };
  // [[ ]] behind something belongs to the type and can only be at the end.
  const Token *list = nullptr;
  size_t num_before = 0, num_behind = 0;
  auto refuse_list = [&] {
    if (list)
      complain(std::exchange(list, nullptr), "an attribute list cannot appear here");
  };
  auto type_of = [&](NameTree *n) {
    return namesConcept(*n) ? parseAuto(checkConcept(n)) : parseTypeOfName(false, NameUse::Type, n);
  };
  if (read)
    type = type_of(read);
  for (bool goes_on = true; goes_on && !is_failed;) {
    if (is_single)
      goes_on = false;
    switch (t->kind) {
    case Tok::Typedef:
      set_storage(Storage::Typedef);
      break;
    case Tok::Extern:
      set_storage(Storage::Extern);
      if (textOf(*t) == "__private_extern__") {
        AttributeTree a;
        a.name = &u.identifiers.get("private_extern"), a.extent = extent(t);
        attributes.push_back(a);
      }
      break;
    case Tok::Static:
      set_storage(Storage::Static);
      break;
    case Tok::Register:
      set_storage(Storage::Register);
      break;
    case Tok::Auto:
      if (!lang.isCXX()) {
        const Token *behind = t + 1;
        while (behind->is(Tok::Const) || behind->is(Tok::Volatile))
          ++behind;
        if (const Restore<const Token *> here(t, behind);
            lang.standard < LangOptions::C23 || has_type() || startsType()) {
          set_storage(Storage::Auto);
          break;
        }
      } else if (!is_single && isTypeWord(t[1].kind) && !type) {
        // Like clang, which only warns.
        set_storage(Storage::Auto);
        break;
      }
      if (type || basic != Tok::Eof) {
        refuse_second(t, specifierOf(type, basic));
        break;
      }
      type = parseAuto(nullptr);
      continue;
    case Tok::Thread:
    case Tok::ThreadLocal:
      s.is_thread = true, s.may_run_code = at(Tok::ThreadLocal) && textOf(*t) != "_Thread_local";
      break;
    case Tok::Constexpr:
      set_constant(s.is_constexpr);
      break;
    case Tok::Consteval:
      set_constant(s.is_consteval);
      break;
    case Tok::Constinit:
      set_constant(s.is_constinit);
      break;
    case Tok::Virtual:
      s.is_virtual = true;
      break;
    case Tok::Friend:
      if (is_type_only || declarationScope()->kind != Scope::Class)
        complain(t, "'friend' used outside of class");
      else
        s.is_friend = true;
      break;
    case Tok::Mutable:
      set_storage(Storage::None);
      break;
    case Tok::Explicit:
      s.is_explicit = true;
      if (peek().is(Tok::LParen) && (u.since(LangOptions::CXX20) || !isParenthesizedName(t + 2))) {
        next(), next();
        const InBrackets brackets(*this);
        s.explicit_value = parseConstant();
        if (!s.explicit_value || !expect(Tok::RParen))
          return false;
        continue;
      }
      break;
    case Tok::Inline:
      s.is_inline = true;
      break;
    case Tok::Noreturn: {
      s.is_noreturn = true;
      AttributeTree a;
      a.name = &u.identifiers.get("noreturn"), a.extent = extent(t);
      attributes.push_back(a);
      break;
    }
    case Tok::Extension:
    case Tok::Nullability:
      break;
    case Tok::Const:
      quals |= QualType::Const;
      break;
    case Tok::Volatile:
      quals |= QualType::Volatile;
      break;
    case Tok::Restrict:
      quals |= QualType::Restrict;
      break;
    case Tok::LBracket:
      if (!peek().is(Tok::LBracket)) {
        goes_on = false;
        continue;
      }
      if (t != first + first->is(Tok::Extension))
        refuse_list(), list = t, num_before = attributes.size();
      parseAttributes(attributes);
      num_behind = attributes.size();
      continue;
    case Tok::Alignas:
      if (lang.isCXX() && t != first + first->is(Tok::Extension) && textOf(*t) == "alignas")
        refuse_list(), list = t, num_before = num_behind = attributes.size();
      [[fallthrough]];
    case Tok::Attribute:
      parseAttributes(attributes);
      continue;
    case Tok::Atomic:
      if (peek().is(Tok::LParen)) {
        const Token *const start = t;
        next(), next();
        const InBrackets brackets(*this);
        TypeTree *q = parseTypeName();
        if (!q || !expect(Tok::RParen))
          return false;
        TypeTree *atomic = typeTree(TypeTreeKind::Atomic, start, q);
        atomic->is_atomic_specifier = true;
        set_type(start, atomic);
        continue;
      }
      is_atomic = true;
      break;
    case Tok::Signed:
    case Tok::Unsigned:
      if (sign && sign->kind != t->kind)
        refuse_second(t, spelling(sign->kind));
      else
        sign = sign ? sign : t, (at(Tok::Signed) ? is_signed : is_unsigned) = true;
      break;
    case Tok::Short:
      if (num_long)
        refuse_second(t, num_long == 1 ? "long" : "long long");
      else
        width = width ? width : t, is_short = true;
      break;
    case Tok::Long:
      if (is_short || num_long == 2)
        refuse_second(t, is_short ? "short" : "long long");
      else
        width = width ? width : t, ++num_long;
      break;
    case Tok::Complex:
      complex = t, is_complex = true;
      break;
    case Tok::BitInt: {
      if (!type && basic == Tok::Eof)
        basic = t->kind;
      else if (!(type && type->mask & HasError))
        refuse_second(t, specifierOf(type, basic));
      next();
      if (!expect(Tok::LParen))
        return false;
      const InBrackets brackets(*this);
      if (!(bit_width = parseConstant()) || !expect(Tok::RParen))
        return false;
      continue;
    }
    case Tok::Void:
    case Tok::Bool:
    case Tok::BoolCXX:
    case Tok::CharType:
    case Tok::Int:
    case Tok::Float:
    case Tok::Double:
    case Tok::Float16:
    case Tok::BFloat16:
    case Tok::Float128:
    case Tok::Int128:
    case Tok::WChar:
    case Tok::Char8:
    case Tok::Char16:
    case Tok::Char32:
      if (!type && basic == Tok::Eof)
        basic = t->kind;
      else if (!(type && type->mask & HasError))
        refuse_second(t, specifierOf(type, basic));
      break;
    case Tok::Class:
    case Tok::Struct:
    case Tok::Union: {
      const Token *const key = t;
      set_type(key, parseClass(s, is_type_only, place));
      while (at(Tok::PragmaBegin) && !is_failed)
        parsePragma();
      goes_on = t != cut_at && !isSemicolonMissing();
      continue;
    }
    case Tok::Enum: {
      const Token *const key = t;
      set_type(key, parseEnum(s, is_type_only, place));
      goes_on = !isSemicolonMissing();
      continue;
    }
    case Tok::Typename: {
      next();
      const Token *const name = t;
      const bool is_plain = at(Tok::Identifier) && !peek().is(Tok::ColonColon) && !peek().is(Tok::Less);
      TypeTree *named = nullptr;
      if (is_plain && !lookup(name->ident, Want::Type))
        next();
      else if (!(named = parseTypeOfName(true)))
        return false;
      const bool is_wrong = name->is(Tok::Identifier) && !(named && (!named->name || named->name->isQualified()));
      if (is_wrong && !note(name, "expected a qualified name after 'typename'"))
        return false;
      if (!is_wrong || !has_type())
        set_type(name, named ? named : invalidType(name));
      continue;
    }
    case Tok::Decltype:
      if (has_type()) {
        goes_on = false;
        continue;
      }
      type = !isDecltypeAuto(t) && after(t + 1)->is(Tok::ColonColon) ? parseTypeOfName(true) : parseDecltype(true);
      continue;
    case Tok::Typeof:
    case Tok::TypeofUnqual: {
      const Token *const start = t;
      set_type(start, parseTypeof());
      continue;
    }
    case Tok::AutoType: {
      TypeTree *q = typeTree(TypeTreeKind::Auto, t);
      q->builtin = TypeKind::Auto;
      set_type(t, q);
      next();
      continue;
    }
    case Tok::ColonColon:
    case Tok::Identifier: {
      if (has_type() || (may_lack_type && isConstructorAhead())) {
        goes_on = false;
        continue;
      }
      if (atDecltype() && startsType()) {
        type = parseDecltype();
        continue;
      }
      if (at(Tok::Identifier) && peek().is(Tok::LParen) && Traits::transformNamed(t->ident->name) >= 0) {
        const Token *const start = t;
        const std::string_view name = t->ident->name;
        next(), next();
        const InBrackets brackets(*this);
        TypeTree *q = parseTypeName();
        if (!q || !expect(Tok::RParen))
          return false;
        type = typeTree(TypeTreeKind::Transform, start, q);
        type->transform = Traits::transformNamed(name);
        continue;
      }
      if (atHalfVector(s)) {
        next();
        type = builtinType(TypeKind::Float16, t - 1);
        continue;
      }
      const bool is_implied =
          is_type_only || (rule == Typename::ByScope ? num_param_lists || !isLocalScope() : rule == Typename::Implied);
      const Token *const name = t;
      Trial trial(*this);
      const TypeStart start = startsType(is_implied, /*is_kept=*/true);
      if (!start && !(start.names_dependent && (start.lacks_typename || name != first || rule == Typename::Needed))) {
        goes_on = false;
        continue;
      }
      trial.keep();
      type = type_of(start.name);
      if (type && !start)
        complain(name, "missing 'typename' prior to dependent type name '" + wordsOf(*type) + "'");
      continue;
    }
    default:
      goes_on = false;
      continue;
    }
    if (!is_failed)
      next(), refuse_list();
  }
  if (is_failed)
    return false;
  if ((sign || width || complex) && !(type && type->mask & HasError)) {
    auto is_one_of = [&](std::initializer_list<Tok> kinds) {
      return !type && std::ranges::find(kinds, basic) != kinds.end();
    };
    if (sign && !is_one_of({Tok::Eof, Tok::Int, Tok::CharType, Tok::Int128, Tok::BitInt})) {
      complain(sign, "'" + specifierOf(type, basic) + "' cannot be signed or unsigned");
      is_signed = is_unsigned = false;
    }
    if (width && !is_one_of({Tok::Eof, Tok::Int}) && !(num_long == 1 && is_one_of({Tok::Double}))) {
      complain(width, std::string("'") +
                          (is_short        ? "short "
                           : num_long == 1 ? "long "
                                           : "long long ") +
                          specifierOf(type, basic) + "' is invalid");
      if (!declares(type))
        type = nullptr, basic = Tok::Int;
    }
    if (complex &&
        !is_one_of({Tok::Eof, Tok::Int, Tok::CharType, Tok::Float, Tok::Double, Tok::Float16, Tok::Float128})) {
      complain(complex, "'_Complex " + specifierOf(type, basic) + "' is invalid");
      is_complex = false;
    }
  }
  const bool has_modifier = is_signed || is_unsigned || is_short || num_long;
  if (type) {
    // It is what the declaration has.
  } else if (basic == Tok::Eof && !has_modifier && !is_complex && u.diags.sources.ignores(ImplicitInts, first->loc) &&
             !is_type_only && !lang.isCXX() && declarationScope()->kind != Scope::Class &&
             (trial_depth || !(at(Tok::Identifier) && isUnknownTypeAhead()))) {
    type = builtinType(TypeKind::Int, first);
  } else if (basic == Tok::BitInt) {
    type = typeTree(TypeTreeKind::BitInt, first);
    type->value = bit_width, type->mask = bit_width->mask, type->is_unsigned_bit_int = is_unsigned;
  } else if (basic == Tok::Eof && !has_modifier && !is_complex) {
    if (!trial_depth && (at(Tok::Identifier) || at(Tok::ColonColon)) && (!may_lack_type || !isConstructorAhead()) &&
        isUnknownTypeAhead()) {
      type = parseUnknownType();
      while (!is_failed && t->isQualifier())
        next();
    } else if (may_lack_type && !trial_depth && at(Tok::Identifier) &&
               (peek().is(Tok::Equal) || peek().is(Tok::Semi) || peek().is(Tok::Comma) || peek().is(Tok::LBracket))) {
      if (!note(t, missingType()))
        return false;
      type = invalidType(t);
    } else if (!may_lack_type) {
      if (!lang.isCXX() && lang.standard < LangOptions::C23 && !is_type_only && t != first && !trial_depth &&
          (at(Tok::Identifier) || at(Tok::Star) || at(Tok::LParen) || at(Tok::RParen) || at(Tok::Comma) ||
           at(Tok::LBracket))) {
        if (!note(t, missingType()))
          return false;
        type = builtinType(TypeKind::Int, t);
      } else if (at(Tok::Identifier) && !peek().is(Tok::ColonColon) && !peek().is(Tok::Less)) {
        const Found found = lookup(t->ident, Want::Any);
        return fail(t, found.is_ambiguous ? ambiguity(*t->ident, found) : "unknown type name " + quoted(t->ident)),
               false;
      } else if (!trial_depth && (at(Tok::Identifier) || at(Tok::ColonColon))) {
        return parseUnknownType(), failSilently(), false;
      } else {
        return expected("a type"), false;
      }
    }
  } else {
    TypeKind kind = TypeKind::Int;
    switch (basic) {
    case Tok::Eof:
      if (is_complex && !has_modifier) {
        kind = TypeKind::Double;
        break;
      }
      [[fallthrough]];
    case Tok::Int:
      kind = is_short        ? TypeKind::Short
             : num_long == 1 ? TypeKind::Long
             : num_long == 2 ? TypeKind::LongLong
                             : TypeKind::Int;
      kind = TypeKind(unsigned(kind) + is_unsigned);
      break;
    case Tok::CharType:
      kind = is_signed ? TypeKind::SChar : is_unsigned ? TypeKind::UChar : TypeKind::Char;
      break;
    case Tok::Int128:
      kind = is_unsigned ? TypeKind::UInt128 : TypeKind::Int128;
      break;
    case Tok::Double:
      kind = num_long ? TypeKind::LongDouble : TypeKind::Double;
      break;
    default:
      kind = basic == Tok::Void       ? TypeKind::Void
             : basic == Tok::Float    ? TypeKind::Float
             : basic == Tok::Float16  ? TypeKind::Float16
             : basic == Tok::BFloat16 ? TypeKind::BFloat16
             : basic == Tok::Float128 ? TypeKind::Float128
             : basic == Tok::WChar    ? TypeKind::WChar
             : basic == Tok::Char8    ? TypeKind::Char8
             : basic == Tok::Char16   ? TypeKind::Char16
             : basic == Tok::Char32   ? TypeKind::Char32
                                      : TypeKind::Bool;
      break;
    }
    type = typeTree(TypeTreeKind::Builtin, first);
    type->builtin = kind;
    if (is_complex)
      type = typeTree(TypeTreeKind::Complex, first, type);
  }
  if (type && is_atomic)
    type = typeTree(TypeTreeKind::Atomic, first, type);
  if (may_lack_type && (type || quals) && !trial_depth && !s.is_friend) {
    // What has no type can have none in front of it. int ~A; is a variable with a wrong name.
    const bool is_named = at(Tok::Identifier) && cls && cls->name == t->ident && peek().is(Tok::LParen);
    const char *const what = at(Tok::Tilde) && !t[2].is(Tok::Semi) ? "destructor"
                             : is_named && isConstructorAhead()    ? "constructor"
                                                                   : nullptr;
    if (what && !note(first, std::string(what) + " cannot have a return type"))
      return false;
    if (!type && !what && isConstructorOutside() && !note(first, "constructor cannot have a return type"))
      return false;
    if (what || !type)
      type = nullptr, quals = 0;
  }
  if (list && list->is(Tok::Alignas))
    complain(list, "'alignas' attribute cannot be applied to types");
  else if (list)
    checkPlaces(std::span(attributes).subspan(num_before, num_behind - num_before), AttributePlaces::OnType);
  type = qualified(type, quals, first);
  s.attributes = save(attributes);
  DepthMask mask = 0;
  for (const AttributeTree &a : attributes)
    mask |= a.mask;
  // Those that change the type, such as vector_size, are applied to it with the declaration.
  s.extent = extent(first);
  if (s.is_thread && storage_word != Tok::Eof && storage_word != Tok::Extern && storage_word != Tok::Static) {
    const Token *const thread = wordOf(s, {Tok::Thread, Tok::ThreadLocal}), *const storage = wordOf(s, {storage_word});
    refuse_second(std::max(thread, storage), std::string(textOf(*std::min(thread, storage))));
  }
  if (is_type_only)
    refuseSpecifiers(s, SpecifierPlace::TypeName);
  if (s.is_friend)
    refuseInFriend(s);
  s.type = type;
  if (type && mask & ~type->mask) {
    TypeTree *q = typeTree(TypeTreeKind::Qualified, first, type);
    q->mask |= mask;
    s.type = q;
  }
  return true;
}

// "auto", or decltype(auto), with the concept in front of it.
TypeTree *Parser::parseAuto(NameTree *constraint) {
  const Token *const first = t;
  if (at(Tok::Decltype)) {
    TypeTree *type = parseDecltype(true);
    if (type && type->kind != TypeTreeKind::Auto)
      return complain(t, "expected 'auto' or 'decltype(auto)' after concept name"), invalidType(first);
    if (type && constraint)
      type->name = constraint, type->mask = constraint->mask;
    return type;
  }
  next();
  TypeTree *type = typeTree(TypeTreeKind::Auto, first);
  type->builtin = TypeKind::Auto, type->name = constraint;
  type->mask = constraint ? constraint->mask : 0;
  if (!invented)
    return type;
  // In a parameter: a parameter of a template that nobody has written. "auto (*)() -> int" is none.
  for (const Token *p = t; !p->is(Tok::Eof) && !p->is(Tok::Comma) && !p->is(Tok::RParen) && !p->is(Tok::Equal);
       p = after(p))
    if (p->is(Tok::Arrow))
      return type;
  auto *param = declTree<TemplateParamTree>(first, first, nullptr);
  param->is_invented = true, param->constraint = constraint;
  Symbol *s = arena.create<Symbol>();
  s->kind = SymbolKind::TypeParam, s->tree = param, s->depth = depth - 1, s->is_templated = true;
  s->slot = invented->size(), s->order = ++u.num_orders, s->name = &u.identifiers.get("auto");
  param->symbol = s;
  invented->push_back(param);
  type->slot = s->slot + 1;
  type->mask |= listAt(depth - 1);
  type->kind = TypeTreeKind::Name;
  type->name = nameOf(*s, first);
  return type;
}

// T...[index]
NameTree *Parser::parsePackElement(ExprTree *&index) {
  Symbol *const s = lookup(t->ident, Want::Any);
  if (!s || !s->is_pack)
    return fail(t, quoted(t->ident) + " does not refer to the name of a parameter pack");
  NameTree *const n = nameOf(*s, t);
  next(), next(), next();
  const InBrackets brackets(*this);
  index = parseConstant();
  return index && expect(Tok::RBracket) ? n : nullptr;
}

TypeTree *Parser::parseDecltype(bool allow_auto) {
  const Restore<bool> operand(is_unevaluated, true);
  const Token *const first = t;
  if (isPackElement(t)) {
    ExprTree *index = nullptr;
    NameTree *const n = parsePackElement(index);
    if (!n)
      return nullptr;
    if (!namesType(n->symbol))
      return fail(first, quoted(n->id) + " does not name a type");
    TypeTree *const element = typeTree(TypeTreeKind::Name, first);
    element->name = n, element->mask = n->mask;
    TypeTree *const type = typeTree(TypeTreeKind::PackElement, first, element);
    type->value = index, type->mask = (n->mask & ~HasPack) | index->mask;
    return type;
  }
  next();
  if (!expect(Tok::LParen))
    return nullptr;
  const InBrackets brackets(*this);
  if (at(Tok::Auto) && peek().is(Tok::RParen)) {
    next(), next();
    if (!allow_auto)
      return fail(first, "'decltype(auto)' not allowed here");
    TypeTree *type = typeTree(TypeTreeKind::Auto, first);
    type->builtin = TypeKind::DecltypeAuto;
    return type;
  }
  ExprTree *e = parseExpression();
  if (!e || !expect(Tok::RParen))
    return nullptr;
  TypeTree *type = typeTree(TypeTreeKind::Decltype, first);
  type->value = e, type->mask = e->mask;
  return type;
}

TypeTree *Parser::parseTypeof() {
  const Restore<bool> operand(is_unevaluated, true);
  const Token *const first = t;
  const bool is_unqualified = at(Tok::TypeofUnqual);
  next();
  if (!at(Tok::LParen)) {
    // GNU: typeof x
    ExprTree *const e = parseUnary();
    if (!e)
      return nullptr;
    TypeTree *type = typeTree(TypeTreeKind::Typeof, first);
    type->value = e, type->mask = e->mask, type->is_unqualified = is_unqualified;
    return type;
  }
  next();
  const InBrackets brackets(*this);
  TypeTree *type;
  if (TypeTree *const element = parseTypeBefore({Tok::RParen})) {
    type = typeTree(TypeTreeKind::TypeofType, first, element);
  } else {
    ExprTree *e = is_failed ? nullptr : parseExpression();
    if (!e)
      return nullptr;
    type = typeTree(TypeTreeKind::Typeof, first);
    type->value = e, type->mask = e->mask;
  }
  if (!expect(Tok::RParen))
    return nullptr;
  type->is_unqualified = is_unqualified;
  return type;
}

// Reads a type with one of `ends` behind it. Otherwise goes back and returns null, without an error. In C, what begins
// like a type is one, and it is not read in a trial, as it can declare structures.
TypeTree *Parser::parseTypeBefore(std::initializer_list<Tok> ends) {
  if (!lang.isCXX())
    return startsType() ? parseTypeName() : nullptr;
  Trial trial(*this);
  const TypeStart start = startsType(/*is_typename_implied=*/false, /*is_kept=*/true);
  TypeTree *const type =
      start ? parseTypeName(/*is_new=*/false, "a type specifier", Typename::ByScope, start.name) : nullptr;
  return type && std::ranges::find(ends, t->kind) != ends.end() && trial.keep() ? type : nullptr;
}

TypeTree *Parser::parseTypeName(bool is_new, const char *place, Typename rule, NameTree *read) {
  const Token *const first = read ? &tokens[base + read->extent.first] : t;
  Specifiers s;
  if (!read)
    refuseLists();
  place_of_type = is_new ? "" : place;
  if (!parseSpecifiers(s, /*is_type_only=*/true, /*may_lack_type=*/false, Typename::ByScope, /*is_single=*/false, read))
    return nullptr;
  Declarator d;
  d.is_type_only = true, d.rule = rule;
  if (is_new)
    return withAttributes(parsePointers(s.type, d), s, d, first);
  if (!parseDeclarator(s.type, d, /*is_abstract_allowed=*/true))
    return nullptr;
  if (d.id)
    return fail(d.at, "a type has no name here");
  // It expands what the type is an argument of.
  if (d.is_pack && t[-1].is(Tok::Ellipsis))
    --t;
  return withAttributes(d.type, s, d, first);
}

// A type without a declaration, which would have the attributes.
TypeTree *Parser::withAttributes(TypeTree *of, const Specifiers &s, const Declarator &d, const Token *first) {
  std::vector<AttributeTree> attributes(s.attributes.begin(), s.attributes.end());
  attributes.insert(attributes.end(), d.attributes.begin(), d.attributes.end());
  if (attributes.empty() || !of)
    return of;
  TypeTree *type = typeTree(TypeTreeKind::Qualified, first, of);
  const AttributeTrees saved = save(attributes);
  type->first_attribute = saved.data(), type->num_attributes = saved.size();
  for (const AttributeTree &a : attributes)
    for (const ExprTree *e : a.args)
      type->mask |= e->mask;
  return type;
}

//===----------------------------------------------------------------------===//
// Declarators
//===----------------------------------------------------------------------===//

unsigned Parser::parseQualifiers(std::vector<AttributeTree> *attributes, bool *is_atomic) {
  unsigned quals = 0;
  for (;;) {
    if (t->isQualifier()) {
      quals |= at(Tok::Const)      ? QualType::Const
               : at(Tok::Volatile) ? QualType::Volatile
               : at(Tok::Restrict) ? QualType::Restrict
                                   : 0;
      next();
    } else if (attributes && at(Tok::Attribute)) {
      parseAttributes(*attributes);
    } else if (at(Tok::Atomic) && !peek().is(Tok::LParen)) {
      if (is_atomic)
        *is_atomic = true;
      next();
    } else {
      return quals;
    }
  }
}

// A::A( in front of a definition outside of the class.
bool Parser::isConstructorOutside() const {
  const Token *p = t;
  while (p->is(Tok::Identifier) && p[1].is(Tok::ColonColon) && p[2].is(Tok::Identifier)) {
    if (p[2].ident == p->ident && p[3].is(Tok::LParen))
      return true;
    p += 2;
  }
  return false;
}

// Whether `type` is a name of a function type, or decltype or typeof of a function.
bool Parser::namesFunctionType(const TypeTree &type) const {
  if (type.kind == TypeTreeKind::TypeofType || type.kind == TypeTreeKind::Qualified)
    return type.element->kind == TypeTreeKind::Function || namesFunctionType(*type.element);
  const ExprTree *e = type.value;
  while (e && type.kind == TypeTreeKind::Typeof && e->kind == ExprKind::Paren)
    e = e->a();
  const bool is_of_value = type.kind == TypeTreeKind::Decltype || type.kind == TypeTreeKind::Typeof;
  const NameTree *const n = type.kind == TypeTreeKind::Name                 ? type.name
                            : is_of_value && e && e->kind == ExprKind::Name ? e->name
                                                                            : nullptr;
  const Symbol *const s = n ? targetOf(n->symbol) : nullptr;
  if (!s || !s->tree)
    return false;
  // decltype(f), where f is no member that needs an object.
  if (is_of_value)
    return s->kind == SymbolKind::Function &&
           (s->scope->kind != Scope::Class || as<FunctionTree>(s->tree)->specifiers->storage == Storage::Static);
  const DeclTree *const pattern = s->kind == SymbolKind::Template ? as<TemplateTree>(s->tree)->pattern : s->tree;
  if (!pattern || pattern->kind != DeclTreeKind::Typedef || (s->kind == SymbolKind::Template && !n->has_args))
    return false;
  // __builtin_va_list has none.
  const TypeTree *const own = as<TypedefTree>(pattern)->type;
  return own && (own->kind == TypeTreeKind::Function || namesFunctionType(*own));
}

// Whether A::* is at `p`.
bool Parser::isMemberPointer(const Token *p) {
  if (p->is(Tok::Decltype)) {
    if (isDecltypeAuto(p))
      return false;
    p = after(p + 1);
  }
  if (p->is(Tok::ColonColon)) {
    ++p;
    if (p->is(Tok::Star))
      return true;
  }
  while (p->is(Tok::Identifier)) {
    ++p;
    if (p->is(Tok::Less) && !(p = afterArgs(p)))
      return false;
    if (!p->is(Tok::ColonColon))
      return false;
    ++p;
    if (p->is(Tok::Star))
      return true;
    if (p->is(Tok::Template))
      ++p;
  }
  return false;
}

TypeTree *Parser::parsePointers(TypeTree *type, Declarator &d) {
  // * [[a]] const
  auto skip_attributes = [&] {
    std::vector<AttributeTree> ignored;
    if (at(Tok::LBracket) && peek().is(Tok::LBracket))
      parseAttributes(ignored, AttributePlaces::OnChunk);
  };
  while (!is_failed) {
    const Token *const first = t;
    if (at(Tok::Star)) {
      next();
      skip_attributes();
      type = typeTree(TypeTreeKind::Pointer, first, type);
      bool is_atomic = false;
      const unsigned quals = parseQualifiers(&d.attributes, &is_atomic);
      type = qualified(is_atomic && !lang.isCXX() ? typeTree(TypeTreeKind::Atomic, first, type) : type, quals, first);
    } else if (at(Tok::Amp) || at(Tok::AmpAmp)) {
      const bool is_rvalue = at(Tok::AmpAmp);
      next();
      skip_attributes();
      if (const unsigned quals = parseQualifiers(&d.attributes) & ~QualType::Restrict; quals && lang.isCXX())
        complain(first, "'" + qualifiersOf(quals, 0) + "' qualifier may not be applied to a reference");
      // Not that of a typedef.
      if (type && type == d.reference)
        d.second_reference = first;
      type = typeTree(is_rvalue ? TypeTreeKind::RValueReference : TypeTreeKind::LValueReference, first, type);
      d.reference = type;
    } else if (at(Tok::Attribute)) {
      parseAttributes(d.attributes);
    } else if ((at(Tok::Identifier) || at(Tok::ColonColon) || at(Tok::Decltype)) && isMemberPointer(t)) {
      TypeTree *element = type;
      if (at(Tok::Decltype)) {
        TypeTree *of = parseDecltype();
        if (!of)
          return nullptr;
        type = typeTree(TypeTreeKind::MemberPointer, first, element);
        NameTree *n = make<NameTree>(first);
        n->ownRare(arena).scope_type = of, n->mask = of->mask;
        type->name = n;
      } else {
        const NameTree *of = parseName(NameUse::Type);
        if (!of)
          return nullptr;
        type = typeTree(TypeTreeKind::MemberPointer, first, element);
        type->name = const_cast<NameTree *>(of);
      }
      type->mask |= type->name->mask;
      if (!expect(Tok::ColonColon) || !expect(Tok::Star))
        return nullptr;
      skip_attributes();
      type = qualified(type, parseQualifiers(&d.attributes), first);
    } else {
      break;
    }
  }
  if (accept(Tok::Ellipsis))
    d.is_pack = true;
  return is_failed ? nullptr : type;
}

bool Parser::isNestedDeclarator(const Token *p, bool is_abstract_allowed) {
  switch (p->kind) {
  case Tok::Star:
  case Tok::Amp:
  case Tok::AmpAmp:
  case Tok::Operator:
  case Tok::Tilde:
    return true;
  case Tok::Attribute:
    return isNestedDeclarator(after(p + 1), is_abstract_allowed);
  case Tok::Identifier: {
    if (isMemberPointer(p))
      return true;
    if (!is_abstract_allowed)
      return true;
    // "int (x)" names x; "int (T)" has a parameter.
    const Restore<const Token *> here(t, p);
    return !startsType(true);
  }
  case Tok::Decltype:
    return isMemberPointer(p);
  case Tok::ColonColon:
    return isMemberPointer(p) || !is_abstract_allowed;
  case Tok::LParen:
    return true;
  case Tok::LBracket:
    // "int ([[maybe_unused]] int x)" has a parameter.
    return !p[1].is(Tok::LBracket);
  case Tok::Ellipsis:
    return p[1].is(Tok::Identifier);
  default:
    return false;
  }
}

bool Parser::parseDeclarator(TypeTree *type, Declarator &d, bool is_abstract_allowed) {
  type = parsePointers(type, d);
  if (is_failed)
    return false;
  d.type = parseDirect(type, d, is_abstract_allowed);
  if (d.second_reference && !is_failed)
    complain(std::exchange(d.second_reference, nullptr),
             (d.name ? quoted(d.name) : "type name") + " declared as a reference to a reference");
  return !is_failed;
}

TypeTree *Parser::parseDirect(TypeTree *type, Declarator &d, bool is_abstract_allowed) {
  if (at(Tok::LParen) && isNestedDeclarator(t + 1, is_abstract_allowed) &&
      !(is_abstract_allowed && isParameterClause(t, Typename::ByScope))) {
    // The suffixes behind the parentheses belong to the type inside.
    const Token *const open = t;
    t = after(open);
    Declarator outer;
    outer.is_param = d.is_param, outer.is_type_only = d.is_type_only, outer.rule = d.rule;
    outer.is_nested = d.is_nested;
    if (!is_abstract_allowed && declarationScope()->kind != Scope::Class &&
        std::none_of(open, t, [](const Token &x) { return x.is(Tok::ColonColon); }))
      outer.rule = Typename::Needed;
    TypeTree *element = parseSuffixes(type, outer, false);
    if (is_failed)
      return nullptr;
    const Token *const end = t;
    t = open + 1;
    const InBrackets brackets(*this);
    parseAttributes(d.attributes);
    // int &(&r) is a reference to a reference, int &(&r)(int) is none.
    if (element != d.reference)
      d.reference = nullptr;
    // A name in parentheses only: the parameters are its own.
    const Restore<bool> nested(d.is_nested, true);
    if (!parseDeclarator(element, d, is_abstract_allowed) || !expect(Tok::RParen))
      return nullptr;
    // Those behind the parameter lists out here are about what is declared, too.
    d.attributes.insert(d.attributes.end(), outer.attributes.begin(), outer.attributes.end());
    if (!d.function && d.type == element)
      d.function = outer.function;
    moveRequires(outer.function, d.function);
    if (outer.function && outer.function != d.function && !checkNoDefaultArguments(*outer.function))
      return nullptr;
    t = end;
    return d.type;
  }
  d.at = t;
  const bool has_no_name = d.is_type_only && (atWord("override") || atWord("final"));
  if ((at(Tok::Identifier) && !has_no_name) || at(Tok::ColonColon) || at(Tok::Operator) || at(Tok::Tilde) ||
      (at(Tok::Decltype) && !isDecltypeAuto(t) && peek().is(Tok::LParen) && after(t + 1)->is(Tok::ColonColon))) {
    {
      const Restore<bool> own(is_own_name, declarationScope()->kind == Scope::Namespace);
      const Arena::Mark mark = arena.mark();
      const uint32_t num_kept = u.num_kept;
      d.id = parseName(NameUse::Declarator);
      if (d.id && !d.id->isQualified() && !d.id->has_args && arena.isLast(d.id) && num_kept == u.num_kept) {
        d.plain_id = *d.id, d.id = &d.plain_id;
        arena.rewind(mark);
      }
    }
    if (!d.id)
      return nullptr;
    d.name = d.id->id;
    d.at = &tokens[base + d.id->extent.at];
    if (d.id->isQualified())
      enterDeclaratorScope(*d.id), d.has_scope = true;
  } else if (!is_abstract_allowed) {
    return expected("unqualified-id");
  }
  parseAttributesBehind(d.attributes);
  return parseSuffixes(type, d, d.id != nullptr || is_abstract_allowed);
}

TypeTree *Parser::parseSuffixes(TypeTree *type, Declarator &d, bool is_direct) {
  if (is_failed)
    return nullptr;
  if (at(Tok::LBracket) && !peek().is(Tok::LBracket)) {
    type = parseArray(type, d.id && d.id->id ? d.id->extent.at + 1 : 0);
    if (at(Tok::Alignas) && lang.isCXX())
      complain(t, "'alignas' attribute cannot be applied to types");
    return type;
  }
  // Members and parameters have no value in parentheses, but a template argument can be bool(T::value).
  const bool is_member =
      (declarationScope()->kind == Scope::Class && !d.has_scope && d.rule != Typename::Needed) || d.is_param;
  // int A<T>::x(B<T>::y); where x is known to be a variable or the template of one.
  const Symbol *const known = d.has_scope ? targetOf(d.id->symbol) : nullptr;
  auto is_variable = [](const Symbol &o) {
    const DeclTree *const pattern =
        o.kind == SymbolKind::Template && o.tree ? as<TemplateTree>(o.tree)->pattern : nullptr;
    return o.kind == SymbolKind::Variable || (pattern && pattern->kind == DeclTreeKind::Variable);
  };
  // A x(x); refers to x itself.
  const bool is_itself = d.name && !d.has_scope && peek().is(Tok::Identifier) && peek().ident == d.name;
  const Typename rule = !d.id || isLocalScope() || is_itself || (known && is_variable(*known)) ? Typename::ByScope
                        : d.id->isQualified()                                                  ? Typename::Implied
                                                                                               : Typename::Needed;
  bool has_parameters = is_member || !lang.isCXX();
  // In a type, no value follows "(*)", so the first parameter is not read twice: (int (*)(decltype((int (*)(T))0)))0
  if (!has_parameters && d.is_type_only && !is_direct)
    has_parameters = true, d.rule = Typename::Needed;
  if (at(Tok::LParen) && (has_parameters || isParameterClause(t, rule)))
    return parseFunction(type, d, is_direct || !d.function);
  return type;
}

TypeTree *Parser::parseArray(TypeTree *element, uint32_t declared) {
  const Token *const first = t;
  next();
  ExprTree *bound = nullptr;
  bool is_star = false, is_static = false;
  unsigned quals = 0;
  {
    const InBrackets brackets(*this);
    quals = parseQualifiers();
    const Token *const static_at = at(Tok::Static) ? t : nullptr;
    if (static_at) {
      next(), is_static = true;
      quals |= parseQualifiers();
    }
    if (at(Tok::Star) && peek().is(Tok::RBracket) && !lang.isCXX())
      next(), is_star = true;
    else if (!at(Tok::RBracket) && !(bound = lang.isCXX() ? parseConditional() : parseAssignment()))
      return nullptr;
    if (lang.isCXX() && (static_at || quals))
      complain(first + 1, std::string(static_at ? "static array size" : "qualifier in array size") +
                              " is a C99 feature, not permitted in C++");
    else if (static_at && !bound)
      complain(static_at, is_star ? "'static' may not be used with an unspecified variable length array size"
                                  : "'static' may not be used without an array size");
  }
  if (!expect(Tok::RBracket))
    return nullptr;
  std::vector<AttributeTree> ignored;
  if (at(Tok::LBracket) && peek().is(Tok::LBracket))
    parseAttributes(ignored, AttributePlaces::OnChunk);
  if (at(Tok::LBracket))
    element = parseArray(element, declared);
  if (is_failed)
    return nullptr;
  TypeTree *type = typeTree(TypeTreeKind::Array, first, element);
  type->value = bound, type->is_star = is_star, type->is_static = is_static, type->bracket_quals = quals,
  type->slot = declared;
  if (bound)
    type->mask |= bound->mask;
  return type;
}

// Whether the parentheses have parameters, not the value of a variable. `may_be_value`: something in front of `open`
// is a type only if it lacks its "typename".
bool Parser::isParameterClause(const Token *open, Typename rule, bool may_be_value) {
  const Token *const p = open + 1;
  if (p->is(Tok::RParen) || p->is(Tok::Ellipsis))
    return true;
  if (p->isQualifier() || p->is(Tok::Alignas) || isStorageWord(p->kind))
    return true;
  const Restore<const Token *> here(t, p + p->is(Tok::This));
  std::vector<AttributeTree> ignored;
  if (at(Tok::LBracket) && peek().is(Tok::LBracket))
    return true;
  const TypeStart start = startsType(rule == Typename::Implied);
  if (start.lacks_typename)
    return true;
  if (!start && !start.names_dependent) {
    // What is said about an unknown type is better if the clause is read.
    // int *p(__null); and int i(__builtin_abs(-1)); use names that no declaration has.
    const bool is_name = rule != Typename::ByScope && at(Tok::Identifier) && !t->ident->builtin &&
                         t->ident->name != "__null" && !isTrait(t);
    const Symbol *s = is_name ? lookup(t->ident, Want::Any).symbol : nullptr;
    // int i(f<int>(x)); calls a function that is found by its arguments.
    const Token *const behind = is_name && !s && peek().is(Tok::Less) ? afterArgs(t + 1) : nullptr;
    return is_name && (!s || s->kind == SymbolKind::Invalid) && !(behind && behind->is(Tok::LParen));
  }
  // "T(x)" and "T{}" can be values, "T x" can not.
  const Token &second = peek();
  if (start && !at(Tok::Typename) && !at(Tok::ColonColon) && !second.is(Tok::LParen) && !second.is(Tok::LBrace) &&
      !second.is(Tok::Less) && !second.is(Tok::ColonColon))
    return true;
  Trial trial(*this);
  const Restore<ParserState> outer(*this);
  if (!function)
    function = arena.create<FunctionTree>();
  enter(Scope::Params);
  std::vector<TemplateParamTree *> autos;
  invented = &autos, ++num_param_lists;
  Specifiers specifiers;
  if (!parseSpecifiers(specifiers, /*is_type_only=*/false, /*may_lack_type=*/false, Typename::Needed))
    return p->is(Tok::Typename);
  Declarator d;
  d.is_param = true, d.rule = Typename::Needed;
  // int i(int(v<char>)); converts a variable of a template, as v<char> cannot be the name of a parameter.
  if (!parseDeclarator(specifiers.type, d, /*is_abstract_allowed=*/true) ||
      (d.id && (d.id->isQualified() || d.id->has_args)))
    return false;
  const bool has_parens = std::any_of(p, t, [](const Token &x) { return x.is(Tok::LParen); });
  may_be_value |= !start;
  if (may_be_value && at(Tok::Equal))
    while (!at(Tok::Comma) && !at(Tok::RParen) && !at(Tok::Eof))
      t = after(t);
  if (at(Tok::Comma) && (has_parens || !start))
    return isParameterClause(t, rule, may_be_value);
  if (may_be_value && (has_parens || !start)) {
    // What only functions have behind their parameters.
    const Token &behind = peek();
    return at(Tok::RParen) &&
           (behind.is(Tok::Amp) || behind.is(Tok::AmpAmp) || behind.is(Tok::Const) || behind.is(Tok::Volatile) ||
            behind.is(Tok::Throw) || behind.is(Tok::Noexcept) || behind.is(Tok::LBracket) || behind.is(Tok::LBrace) ||
            behind.is(Tok::Try) || behind.is(Tok::Equal) || behind.is(Tok::Arrow));
  }
  return at(Tok::Comma) || at(Tok::RParen) || at(Tok::Equal) || at(Tok::Ellipsis) || (d.id && !has_parens) ||
         isKeywordAsName();
}

const AttributeTree *sizeAttribute(const ParamTree &p) {
  for (const AttributeTree &a : p.attributes())
    if (a.name && !a.args.empty()) {
      const std::string_view name = plainAttribute(a.name->name);
      if (name == "pass_object_size" || name == "pass_dynamic_object_size")
        return &a;
    }
  return nullptr;
}

ParamTree *Parser::parseParam(FunctionTree &f, Params &params, Typename rule) {
  const Token *const first = t;
  auto *p = arena.create<ParamTree>();
  std::vector<AttributeTree> attributes;
  parseAttributes(attributes);
  p->is_object = accept(Tok::This);
  if (p->is_object && lang.standard < LangOptions::CXX23 &&
      !complain(first, "explicit object parameters are incompatible with C++ standards before C++2b"))
    return nullptr;
  const size_t num_invented = invented ? invented->size() : 0;
  Specifiers specifiers;
  place_of_type = "a parameter type";
  if (is_failed || !parseSpecifiers(specifiers, /*is_type_only=*/false, /*may_lack_type=*/false, rule))
    return nullptr;
  refuseSpecifiers(specifiers, SpecifierPlace::Param);
  Declarator d;
  d.is_param = true, d.rule = rule;
  if (!parseDeclarator(specifiers.type, d, /*is_abstract_allowed=*/true))
    return nullptr;
  if (d.id && d.id->isQualified())
    return fail(d.at, "parameter declarator cannot be qualified");
  if (d.id && d.id->has_args)
    return fail(d.at, "parameter name cannot have template arguments");
  if (d.id && d.id->function_kind != FunctionKind::Plain)
    return fail(d.at, "'" + wordsOf(*d.id) + "' cannot be the name of a parameter");
  if (d.function && !checkNoDefaultArguments(*d.function))
    return nullptr;
  refuseRequires(d.function);
  p->type = d.type;
  // An ellipsis in front of the closing parenthesis can be that of the function.
  // "int..." has the ellipsis of the function.
  if (d.is_pack && !d.id && num_invented == (invented ? invented->size() : 0) && !(d.type->mask & HasPack) &&
      at(Tok::RParen))
    --t, d.is_pack = false;
  p->is_pack = d.is_pack;
  if (d.is_pack)
    d.type->mask &= ~HasPack;
  for (size_t i = num_invented; invented && i != invented->size(); ++i) {
    TemplateParamTree &q = *(*invented)[i];
    q.name = d.name;
    if (d.is_pack)
      q.is_pack = q.symbol->is_pack = true;
    checkPacks(q);
  }
  p->name = d.name;
  // C forbids to take the address.
  if (specifiers.storage == Storage::Register && !lang.isCXX())
    p->specifiers = arena.create<Specifiers>(specifiers);
  attributes.insert(attributes.end(), specifiers.attributes.begin(), specifiers.attributes.end());
  attributes.insert(attributes.end(), d.attributes.begin(), d.attributes.end());
  parseAttributes(attributes);
  checkPlaces(attributes, AttributePlaces::OnParam | AttributePlaces::OnFnPtr);
  p->setAttributes(save(attributes), arena);
  checkAlignas(p->attributes(), "a function parameter");
  if (d.id)
    checkShadow(p->name, d.at);
  const bool is_repeated =
      p->name && (scope->find(p->name) || (scope->has_waiting_params && createSymbolOf(*scope, p->name)));
  declareParam(*p, f, params);
  if (is_repeated && !complain(d.at, "redefinition of parameter '" + std::string(d.name->name) + "'"))
    return nullptr;
  if (p->is_pack && at(Tok::Equal) && !complain(d.at, "parameter pack cannot have a default argument"))
    return nullptr;
  if (!lang.isCXX() && at(Tok::Equal))
    return fail(t, "expected ')'");
  if (at(Tok::Equal)) {
    // It says whether the argument has an error.
    if (!p->symbol)
      createSymbol(*p);
    next();
    if (delayed && !trial_depth) {
      createSymbolsOfParams();
      delayed->push({Delayed::Default, t, *this, p});
      p->style = InitStyle::Copy;
      // (int n = 0...) has an ellipsis behind the argument.
      while (!is_failed && !at(Tok::Comma) && !at(Tok::RParen) && !at(Tok::Eof) &&
             !(at(Tok::Ellipsis) && peek().is(Tok::RParen)))
        skipDelayed();
    } else {
      const Restore<bool> greater(is_greater_end, false);
      ExprTree *e = parseClause(/*is_initializer=*/false, offer({p->type, base}));
      if (!e)
        return nullptr;
      checkPacks(e, "default argument");
      p->style = InitStyle::Copy;
      p->init = save(std::vector<ExprTree *>{e});
    }
  }
  if (p->style != InitStyle::None && p->type->kind == TypeTreeKind::Builtin && p->type->builtin == TypeKind::Void &&
      !complain(first, "'void' must be the first and only parameter if specified"))
    return nullptr;
  p->extent = extent(first, d.id ? d.at : first);
  return p;
}

void Parser::declareParam(ParamTree &p, FunctionTree &f, Params &params) {
  p.depth = depth, p.base = base, p.is_templated = depth, p.scope = scope;
  p.list_depth = num_param_lists;
  // No lookup finds one without a name, and a new number would keep the names around it from being cached.
  p.order = p.name ? ++u.num_orders : u.num_orders;
  params.push_back(&p);
  f.params = std::span<ParamTree *const>(params);
  if (p.name && params.size() > max_waiting_params)
    createSymbol(p);
  else if (p.name)
    scope->has_waiting_params = true;
}

void Parser::createSymbol(ParamTree &p) {
  u.createSymbol(p);
  // The trial does not take it back.
  if (trial_depth)
    ++u.num_lasting;
}

void Parser::createSymbolsOfParams() {
  for (Scope *s = scope; s->kind != Scope::Namespace; s = s->parent)
    if (std::exchange(s->has_waiting_params, false))
      for (ParamTree *p : waitingParams(*as<FunctionTree>(s->owner)))
        if (p->name && !p->symbol)
          createSymbol(*p);
}

ParamTree *Parser::invalidParam(FunctionTree &f, Params &params, const Token *name) {
  auto *p = arena.create<ParamTree>();
  p->type = invalidType(t), p->name = name ? name->ident : nullptr;
  declareParam(*p, f, params);
  return p;
}

// Behind the parenthesis.
bool Parser::parseParams(FunctionTree &f, FunctionTypeTree &type, Typename rule) {
  Params params;
  const Restore<uint32_t> lists(num_param_lists, num_param_lists + 1);
  const InBrackets brackets(*this);
  if (!lang.isCXX()) {
    type.has_prototype = !at(Tok::RParen) || lang.standard == LangOptions::C23;
    if (lang.standard < LangOptions::C23 && at(Tok::Identifier) && (peek().is(Tok::Comma) || peek().is(Tok::RParen)) &&
        !startsType()) {
      type.has_prototype = false;
      do {
        if (!at(Tok::Identifier))
          return expected("the name of a parameter"), false;
        auto *p = arena.create<ParamTree>();
        p->type = builtinType(TypeKind::Int, t);
        p->name = t->ident, p->extent = extent(t, t);
        declareParam(*p, f, params);
        next();
      } while (accept(Tok::Comma));
      f.params = type.params = save(params);
      return expect(Tok::RParen);
    }
  }
  while (!is_failed && !at(Tok::RParen)) {
    if (accept(Tok::Ellipsis)) {
      type.is_variadic = true;
      break;
    }
    if (at(Tok::Void) && peek().is(Tok::RParen) && params.empty()) {
      next();
      break;
    }
    Part part(*this);
    const size_t num_params = params.size();
    if (!parseParam(f, params, rule)) {
      params.resize(num_params);
      f.params = {};
      if (!part.skip(Tok::RParen))
        return false;
      invalidParam(f, params, part.lastName());
    }
    if (isKeywordAsName()) {
      if (!trial_depth && !note(t, std::string("invalid parameter name: '") + spelling(t->kind) + "' is a keyword"))
        return false;
      next();
    }
    if (at(Tok::Ellipsis)) {
      if (!lang.isCXX() && !complain(t, "C requires a comma prior to the ellipsis in a variadic function type"))
        return false;
      next();
      type.is_variadic = true;
      break;
    }
    if (!accept(Tok::Comma))
      break;
  }
  for (size_t i = 0, n = params.size(); i != n; ++i)
    if (sizeAttribute(*params[i])) {
      auto *size = arena.create<ParamTree>();
      size->type = builtinType(TypeKind::ULong, t), size->extent = params[i]->extent, size->sized = params[i];
      declareParam(*size, f, params);
      // One without a name is not stored.
      size->name = &u.identifiers.get("<object size>");
      ++type.num_sizes;
    }
  f.params = type.params = save(params);
  return !is_failed && expect(Tok::RParen);
}

// The declarations between the names of the parameters and the body.
bool Parser::parseOldStyleParams(FunctionTree &f) {
  const Restore<ParserPlace> outer(*this, {f.params_scope, &f, cls, depth});
  std::vector<const ParamTree *> declared;
  while (!is_failed && !at(Tok::LBrace)) {
    const Token *const first = t;
    Specifiers &s = *arena.create<Specifiers>();
    if (at(Tok::Eof) || !parseSpecifiers(s))
      return is_failed ? false : (expected("the body of a function"), false);
    refuseSpecifiers(s, SpecifierPlace::OldParam);
    do {
      Declarator d;
      if (!parseDeclarator(s.type, d))
        return false;
      const auto it = std::ranges::find_if(f.params, [&](const ParamTree *p) { return p->name == d.name; });
      if (it == f.params.end() || std::ranges::find(declared, *it) != declared.end())
        return fail(d.at, "'" + std::string(d.name->name) + "' is not a parameter"), false;
      ParamTree &p = **it;
      declared.push_back(&p);
      std::vector<AttributeTree> attributes(s.attributes.begin(), s.attributes.end());
      attributes.insert(attributes.end(), d.attributes.begin(), d.attributes.end());
      parseAttributes(attributes);
      checkPlaces(attributes, AttributePlaces::OnParam | AttributePlaces::OnFnPtr);
      p.specifiers = &s, p.type = d.type, p.setAttributes(save(attributes), arena);
      checkAlignas(p.attributes(), "a function parameter");
      p.extent = extent(first, d.at);
      if (p.symbol)
        p.symbol->is_broken = p.type->mask & HasError;
    } while (accept(Tok::Comma));
    if (!expect(Tok::Semi))
      return false;
  }
  for (const ParamTree *p : f.params)
    if (!u.diags.sources.ignores(ImplicitInts, tokens[base + p->extent.at].loc) &&
        std::ranges::find(declared, p) == declared.end() &&
        !note(&tokens[base + p->extent.at],
              "parameter '" + std::string(p->name->name) + "' was not declared, defaults to 'int'"))
      return false;
  return !is_failed;
}

bool Parser::parseNoexcept(FunctionTypeTree &type) {
  if (accept(Tok::Noexcept)) {
    type.has_noexcept = true;
    if (!at(Tok::LParen))
      return true;
    if (delayed) {
      type.is_noexcept_waiting = true;
      createSymbolsOfParams();
      delayed->push({Delayed::Noexcept, t + 1, *this, nullptr, &type});
      t = after(t);
      return true;
    }
    next();
    const InBrackets brackets(*this);
    type.noexcept_value = parseConstant();
    checkPacks(type.noexcept_value);
    return type.noexcept_value && expect(Tok::RParen);
  }
  if (at(Tok::Throw)) {
    next();
    if (!at(Tok::LParen))
      return expect(Tok::LParen);
    type.has_noexcept = type.is_empty_throw = peek().is(Tok::RParen);
    type.may_throw = !type.has_noexcept;
    if (type.may_throw && lang.standard >= LangOptions::CXX17 && !u.diags.sources.isSystem(t->loc))
      complain(t, "ISO C++17 does not allow dynamic exception specifications");
    if (type.may_throw && !peek().is(Tok::Ellipsis)) {
      if (!delayed) {
        next();
        return parseThrown(type);
      }
      delayed->push({Delayed::Noexcept, t + 1, *this, nullptr, &type});
    }
    t = after(t);
  }
  return true;
}

bool Parser::parseThrown(FunctionTypeTree &type) {
  const InBrackets brackets(*this);
  std::vector<ArgTree> types;
  do {
    ArgTree a{.first = uint32_t(t - &tokens[base])};
    a.type = parseTypeName();
    if (!a.type)
      return false;
    a.is_expansion = expands(a.type->mask);
    types.push_back(a);
  } while (accept(Tok::Comma));
  checkPacks(types, "exception type");
  type.thrown = save(types);
  return expect(Tok::RParen);
}

// At the parenthesis.
TypeTree *Parser::parseFunction(TypeTree *result, Declarator &d, bool is_direct) {
  const Token *const first = t;
  next();
  auto *f = arena.create<FunctionTree>();
  auto *type = arena.create<FunctionTypeTree>();
  type->tree = f;
  f->depth = depth, f->base = base, f->is_templated = depth, f->scope = scope, f->owner = cls;
  // C++20 needs no typename in the parameters of members and of functions with a qualified name.
  const bool is_free = result && (d.rule == Typename::Needed || (!d.is_param && d.id && !d.id->isQualified() &&
                                                                 declarationScope()->kind != Scope::Class));
  const Restore<ParserPlace> outer(*this);
  function = f;
  enter(Scope::Params, f);
  f->params_scope = scope;
  {
    // Only the parameters of the function itself can make it a template.
    const Restore<decltype(invented)> own(invented, d.is_param ? nullptr : invented);
    if (!parseParams(*f, *type, is_free ? Typename::Needed : Typename::ByScope))
      return nullptr;
    refuseAuto(type->params, "function prototype", TypeKind::DecltypeAuto);
  }
  // The type says what is wrong with the function: int f()(), int f()[3].
  if (is_direct && d.id && result && !trial_depth &&
      (at(Tok::LParen) || (at(Tok::LBracket) && !peek().is(Tok::LBracket))))
    result = at(Tok::LBracket) ? parseArray(result) : parseFunction(result, d, /*is_direct=*/false);
  if (is_failed)
    return nullptr;
  // In C they begin the declarations of a K&R function.
  if (lang.isCXX())
    type->quals = parseQualifiers();
  if (at(Tok::Amp) || at(Tok::AmpAmp)) {
    type->ref_qualifier = at(Tok::Amp) ? 1 : 2;
    next();
  }
  std::vector<AttributeTree> attributes;
  if (!parseNoexcept(*type))
    return nullptr;
  parseAttributesBehind(attributes, AttributePlaces::OnChunk);
  type->is_noreturn = !lang.isCXX() && std::ranges::any_of(attributes, [](const AttributeTree &a) {
    return !a.in_brackets && a.name && (a.name->name == "noreturn" || a.name->name == "__noreturn__");
  });
  if (accept(Tok::Arrow)) {
    if (d.is_nested && !complain(t, "trailing return type may not be nested within parentheses"))
      return nullptr;
    type->has_trailing_result = true;
    const Restore<uint32_t> lists(num_param_lists, num_param_lists + 1);
    // That of a function in a parameter is a parameter of the template, too: void f(auto (*)() -> auto).
    const Restore<decltype(invented)> own_auto(invented, d.is_param ? invented : nullptr);
    const TypeTree *const written = result;
    const Token *const trailing = t;
    result = parseTypeName(/*is_new=*/false, /*place=*/"");
    if (!result)
      return nullptr;
    if (!checkTrailing(written, d, trailing) && !written)
      result = nullptr, type->has_trailing_result = false;
  }
  // Functions that return functions are written in parentheses; arrays, too.
  if (is_direct && at(Tok::Requires) && !d.is_type_only) {
    next();
    const Restore<uint32_t> lists(num_param_lists, num_param_lists + 1);
    type->requires_clause = parseConstraint();
    if (!type->requires_clause)
      return nullptr;
    checkPacks(type->requires_clause, "requires clause");
  }
  if (is_failed)
    return nullptr;
  d.attributes.insert(d.attributes.end(), attributes.begin(), attributes.end());
  if (is_direct && !d.function)
    d.function = f;
  TypeTree *tree = typeTree(TypeTreeKind::Function, first, result);
  tree->function = type;
  for (const ParamTree *p : type->params)
    tree->mask |= p->type->mask;
  if (type->noexcept_value)
    tree->mask |= type->noexcept_value->mask;
  // The conditions that are read later can depend on everything around.
  else if (type->is_noexcept_waiting)
    tree->mask |= listsBelow(depth);
  f->type = tree;
  return tree;
}
} // namespace lamvil::front
