//===- ParseNames.cpp - Names with their scopes and arguments -------------===//
#include "Front/Parser.h"

namespace lamvil::front {
// The token behind the arguments of a template that begin at "<", or null. A guess: it only counts brackets.
const Token *Parser::afterArgs(const Token *open) {
  unsigned level = 0;
  for (const Token *p = open; !p->is(Tok::Eof); p = after(p)) {
    switch (p->kind) {
    case Tok::Less:
      ++level;
      break;
    case Tok::Greater:
      if (!--level)
        return p + 1;
      break;
    case Tok::GreaterGreater:
      if (level <= 2)
        return level == 2 ? p + 1 : p;
      level -= 2;
      break;
    case Tok::Semi:
    case Tok::RParen:
    case Tok::RBrace:
    case Tok::RBracket:
      return nullptr;
    default:
      break;
    }
  }
  return nullptr;
}

void Parser::skipDelayed() {
  if (!at(Tok::Identifier) || (!peek().is(Tok::Less) && !peek().is(Tok::ColonColon))) {
    t = after(t);
    return;
  }
  const Token *end = nullptr;
  if (peek().is(Tok::Less))
    // Members can be declared later.
    if (Symbol *of = lookup(t->ident, Want::Any); !of || namesTemplate(of))
      end = afterArgs(t + 1);
  // The qualifier says where the last name is looked up: "d::empty<T, 2>" is not about a member "empty".
  if (peek().is(Tok::ColonColon) || (end && end->is(Tok::ColonColon))) {
    Trial trial(*this);
    if (parseName(NameUse::Expression))
      end = t;
  }
  t = end ? end : t + 1;
  is_half_read = false;
}

bool Parser::isTemplateIdAhead(const NameTree &n, const ScopeRef &r) {
  if (!at(Tok::Less))
    return false;
  if (n.has_template_keyword || (n.symbol && namesTemplate(n.symbol)))
    return true;
  // X<c>::f<int>, where c is a constant of the function: the pattern tells.
  if (r.kind == ScopeRef::Dependent && r.tree)
    return namesTemplate(findInTree(*r.tree, n.id, Want::Any, /*with_members=*/true));
  // decltype(s)::errors<V> and add<Local>::skill<view>, where the scope is only known later: "s" has a lambda in its
  // initializer, or "Local" is a class of the function. A type or a template is no operand of "<".
  if (r.kind == ScopeRef::Dependent && n.isQualified() && !(n.mask & ~UsesFrame)) {
    Trial trial(*this);
    NameTree probe = n;
    return parseTemplateArgs(probe) &&
           (at(Tok::LParen) || (!probe.args().empty() &&
                                std::ranges::none_of(probe.args(), [](const ArgTree &a) { return a.value; })));
  }
  const Symbol *const named = n.symbol ? targetOf(n.symbol) : nullptr;
  const bool is_function = named && (named->kind == SymbolKind::Function || named->kind == SymbolKind::Set);
  if ((n.symbol && !is_function) || r.kind != ScopeRef::None)
    return false;
  // f<int>(x), where only the type of x finds the template.
  Trial trial(*this);
  NameTree probe = n;
  return parseTemplateArgs(probe) && at(Tok::LParen);
}

// Behind the name, at "<".
bool Parser::parseTemplateArgs(NameTree &n) {
  next();
  std::vector<ArgTree> args;
  const Restore greater(is_greater_end, true);
  const Restore<bool> own(is_own_name, false);
  while (!is_failed && !(at(Tok::Greater) || (at(Tok::GreaterGreater)))) {
    ArgTree a;
    const Token *const first = t;
    Part part(*this);
    if (!parseArg(a)) {
      if (!part.skip(Tok::Greater))
        return false;
      a = {};
      a.type = invalidType(first);
    }
    a.first = rel(first);
    n.mask |= a.type ? a.type->mask : a.value ? a.value->mask : a.tmpl->mask;
    args.push_back(a);
    if (!at(Tok::Comma))
      break;
    next();
  }
  if (is_failed || !expectGreater())
    return false;
  n.has_args = true;
  if (!args.empty())
    n.ownRare(arena).args = save(args);
  return true;
}

bool Parser::parseArg(ArgTree &a) {
  auto is_end = [&] { return at(Tok::Comma) || at(Tok::Greater) || at(Tok::Ellipsis) || at(Tok::GreaterGreater); };
  const Token *const first = t;
  {
    Trial trial(*this);
    const TypeStart start = startsType(/*is_typename_implied=*/false, /*is_kept=*/true);
    // The name of a template, without arguments.
    if (NameTree *const n = start.name; n && !n->has_args && is_end()) {
      const Symbol *s = targetOf(n->symbol);
      const bool is_template = s ? s->kind == SymbolKind::TemplateParam ||
                                       (s->kind == SymbolKind::Template && namesTemplate(n->symbol, true))
                                 : n->has_template_keyword;
      if (is_template && trial.keep())
        a.tmpl = n;
    }
    if (!a.tmpl && start) {
      TypeTree *type = parseTypeName(/*is_new=*/false, "a type specifier", Typename::Needed, start.name);
      if (type && is_end() && trial.keep())
        a.type = type;
    }
  }
  const TypeTree *part = a.type;
  while (part && part->element)
    part = part->element;
  const Symbol *const param = part && part->kind == TypeTreeKind::Name ? part->name->symbol : nullptr;
  const bool is_auto = (part && part->kind == TypeTreeKind::Auto) || (param && param->kind == SymbolKind::TypeParam &&
                                                                      as<TemplateParamTree>(param->tree)->is_invented);
  if (is_auto) {
    complain(first, "'auto' not allowed in template argument");
    a.type = invalidType(first);
  }
  if (!a.tmpl && !a.type)
    a.value = at(Tok::LBrace) ? parseBracedList() : parseConditional();
  if (is_failed)
    return false;
  a.is_expansion = expands(a.type ? a.type->mask : a.value ? a.value->mask : a.tmpl->mask);
  return true;
}

// The word "operator" is at t.
// [over.oper.general]/1, for a punctuator.
static bool isOverloadable(Tok op) {
  switch (op) {
  case Tok::RParen:
  case Tok::RBracket:
  case Tok::LBrace:
  case Tok::RBrace:
  case Tok::ColonColon:
  case Tok::Colon:
  case Tok::Semi:
  case Tok::Question:
  case Tok::Dot:
  case Tok::DotStar:
  case Tok::Ellipsis:
  case Tok::Hash:
  case Tok::HashHash:
    return false;
  default:
    return true;
  }
}

bool Parser::parseOperator(NameTree &n, NameUse use) {
  const Token *const first = t;
  n.extent = extent(first, first);
  next();
  n.function_kind = FunctionKind::Operator;
  n.op = t->kind;
  std::string name = "operator";
  switch (t->kind) {
  case Tok::New:
  case Tok::Delete:
    name += at(Tok::New) ? " new" : " delete";
    next();
    if (at(Tok::LBracket) && peek().is(Tok::RBracket)) {
      next(), next();
      name += "[]";
      n.is_array_operator = true;
    }
    n.id = &u.identifiers.get(name);
    return true;
  case Tok::LParen:
  case Tok::LBracket: {
    const bool is_call = at(Tok::LParen);
    next();
    n.id = &u.identifiers.get(is_call ? "operator()" : "operator[]");
    return expect(is_call ? Tok::RParen : Tok::RBracket);
  }
  case Tok::String: {
    n.function_kind = FunctionKind::Literal;
    std::string suffix;
    for (; at(Tok::String); next()) {
      TextLiteral text;
      decodeLiteral(textOf(*t), text);
      if (const char c = textOf(*t)[0]; !text.units.empty() || (c != '"' && c != 'R'))
        return fail(t, "string literal after 'operator' must be '\"\"'"), false;
      if (suffix.empty())
        suffix = text.suffix;
    }
    if (suffix.empty()) {
      if (!at(Tok::Identifier) && !isKeyword(t->kind))
        return expected("the suffix of a literal operator"), false;
      suffix = at(Tok::Identifier) ? t->ident->name : std::string_view(spelling(t->kind));
      next();
    }
    n.id = &u.identifiers.get("operator\"\"" + suffix);
    return true;
  }
  default:
    break;
  }
  if (isPunctuator(t->kind) && isOverloadable(t->kind)) {
    n.id = &u.identifiers.get(name + spelling(t->kind));
    next();
    return true;
  }
  if (at(Tok::CoAwait)) {
    n.id = &u.identifiers.get("operator co_await");
    next();
    return true;
  }
  n.function_kind = FunctionKind::Conversion;
  n.op = Tok::Eof;
  n.id = id_conversion;
  // Names of the class are visible in "A::operator B".
  const Restore<ParserPlace> outer(*this);
  if (n.scope() && use == NameUse::Declarator) {
    enterDeclaratorScope(n);
  } else if (n.scope()) {
    const ScopeRef r = scopeOf(*n.scope());
    if (ClassTree *tree = classTreeOf(r); tree && tree->inner) {
      const Token *word = t;
      while (word->is(Tok::Const) || word->is(Tok::Volatile))
        ++word;
      scope = tree->inner;
      if (word->is(Tok::Identifier) && !findInTree(*tree, word->ident, Want::Any))
        scope = n.from;
    }
  }
  Specifiers s;
  place_of_type = "";
  const Token *const type = t;
  if (!parseSpecifiers(s, /*is_type_only=*/true))
    return false;
  Declarator d;
  if (TypeTree *const target = withAttributes(parsePointers(s.type, d), s, d, type))
    n.ownRare(arena).type = target, n.mask |= target->mask;
  // using T::operator T *...;
  if (d.is_pack)
    --t;
  return !is_failed;
}

ClassTree *Parser::classTreeOf(const ScopeRef &r) {
  ClassTree *c = r.kind == ScopeRef::Tree ? r.tree : r.kind == ScopeRef::Instance ? r.cls->tree : nullptr;
  return c && c->definition ? c->definition : c;
}

// The part behind the last "::": anything but a name that another "::" follows.
bool Parser::parseLastName(NameTree &n, const ScopeRef &r, NameUse use, bool is_member_access) {
  const Token *const first = t;
  // Only some lookups read a class that waits, and conversion functions and destructors have none.
  if (ClassTree *c = classTreeOf(r); c && !c->inner)
    u.readDefinitions(c);
  if (n.has_template_keyword && at(Tok::Tilde))
    complain(t - 1, "'template' keyword not permitted in destructor name");
  if (at(Tok::Operator)) {
    if (!parseOperator(n, use))
      return false;
    if (n.function_kind == FunctionKind::Conversion)
      return true;
    if (use == NameUse::Expression && (n.op == Tok::New || n.op == Tok::Delete) && u.since(LangOptions::CXX17))
      u.builtins.alignmentType();
    Found found;
    if (r.kind != ScopeRef::None)
      found = lookupIn(r, n.id, Want::Any);
    // Behind "." and "->" only "<" asks: a lookup reads the members that wait, which can need this name.
    else if (is_member_access ? at(Tok::Less) : use != NameUse::Declarator || !isNewName())
      found = lookup(n.id, Want::Any);
    // Only the analysis knows the implicit members.
    if (use == NameUse::Expression && (r.kind == ScopeRef::Tree || r.kind == ScopeRef::Instance) &&
        (n.id == id_assign || n.id == id_equal) && !at(Tok::Less))
      found = {};
    n.symbol = found, n.setIn(found.in, arena);
    if (found.local_class)
      n.ownRare(arena).local_class = found.local_class, n.mask |= UsesFrame;
  } else if (at(Tok::Tilde)) {
    next();
    n.function_kind = FunctionKind::Destructor;
    n.id = id_dtor;
    n.extent.at = rel(first);
    if (at(Tok::Decltype) || isPackElement(t)) {
      n.ownRare(arena).type = parseDecltype();
      return n.type() != nullptr;
    }
    if (!at(Tok::Identifier))
      return expected("the name of a class behind '~'"), false;
    // In A::B::~B it is the type in front of it, and C of A::B::~C is a name of A.
    if (use == NameUse::Expression && n.scope() && n.scope()->id == t->ident && !peek().is(Tok::Less)) {
      next();
      TypeTree *const type = typeTree(TypeTreeKind::Name, first);
      type->name = n.scope(), type->mask = n.scope()->mask;
      n.ownRare(arena).type = type;
      return true;
    }
    // The name may be one that only the class of the object shows.
    NameTree *type = make<NameTree>(t);
    Found found;
    type->id = t->ident, type->from = scope, type->order = u.num_orders;
    if (n.scope() && n.scope()->scope())
      found = lookupIn(scopeOf(*n.scope()->scope()), t->ident, Want::Type);
    if (n.scope() && !found)
      found = lookupIn(r, t->ident, Want::Type);
    if (!found)
      found = lookup(t->ident, Want::Type);
    type->symbol = found, type->setIn(found.in, arena);
    if (found && !found.in)
      type->mask = maskOf(type->symbol);
    next();
    if (isTemplateIdAhead(*type, r) && !parseTemplateArgs(*type))
      return false;
    TypeTree *const destroyed = typeTree(TypeTreeKind::Name, first);
    destroyed->name = type, destroyed->mask = type->mask;
    n.ownRare(arena).type = destroyed;
    n.mask |= type->mask;
    return true;
  } else {
    return expected(use == NameUse::Type ? "a type" : lang.isCXX() ? "unqualified-id" : "an identifier"), false;
  }
  if (n.symbol && !n.in())
    n.mask |= maskOf(n.symbol);
  n.mask |= maskOfThis(n.symbol);
  return !isTemplateIdAhead(n, r) || parseTemplateArgs(n);
}

// Behind a name in an expression whose declaration has an error. False if it looks like the type in a declaration.
bool Parser::skipInvalidName(NameTree &n) {
  for (;;) {
    if (at(Tok::Less)) {
      Trial trial(*this);
      if (parseTemplateArgs(n))
        trial.keep();
    }
    if (!at(Tok::ColonColon) || !peek().is(Tok::Identifier))
      break;
    next(), next();
  }
  const bool is_pointer = at(Tok::Star) || at(Tok::Amp) || at(Tok::AmpAmp);
  if (!at(Tok::Identifier) && !(is_pointer && peek().is(Tok::Identifier)))
    return true;
  const Token &behind = at(Tok::Identifier) ? t[1] : t[2];
  return !behind.is(Tok::Semi) && !behind.is(Tok::Equal) && !behind.is(Tok::Comma) && !behind.is(Tok::LBracket) &&
         !behind.is(Tok::LParen) && !behind.is(Tok::LBrace) && !behind.is(Tok::Colon);
}

NameTree *Parser::parseName(NameUse use) {
  const Token *const first = t;
  if (!lang.isCXX() && at(Tok::Identifier)) {
    if (t == u.cursor && !u.has_completed && use != NameUse::Declarator) [[unlikely]]
      completeName(Wanted::All);
    next();
    NameTree *n = make<NameTree>(first);
    n->id = first->ident, n->from = scope, n->order = u.num_orders;
    if (use != NameUse::Declarator || !isNewName())
      n->symbol = lookupWord(first);
    if (n->symbol && n->symbol->kind == SymbolKind::Invalid)
      return use == NameUse::Expression && skipInvalidName(*n) ? n : failSilently();
    if (n->symbol)
      n->mask = maskOf(n->symbol);
    return n;
  }
  const uint32_t order = u.num_orders, num_lasting = u.num_lasting;
  // Each trial enters another scope for the same parameters. An empty one hides nothing.
  const Scope *in = scope;
  while (in->kind == Scope::Params && !in->count && !in->has_waiting_params && in->nominated().empty())
    in = in->parent;
  ReadName &r = read_names[((first - tokens.begin()) * 2 + (use == NameUse::Expression)) % read_names.size()];
  // Outside of a trial an error is read again, to report it.
  if (r.first == first && r.scope == in && r.own_lists == own_lists && r.base == base && r.order == order &&
      r.use == use && r.is_own_name == is_own_name && (trial_depth || (!r.failed_at && r.findings.empty()))) {
    if (r.failed_at)
      return stop(r.failed_at);
    if (!r.findings.empty())
      findings.insert(findings.end(), r.findings.begin(), r.findings.end());
    t = r.end, is_half_read = r.is_half_read, u.num_orders = r.end_order;
    return arena.create<NameTree>(r.name);
  }
  const size_t num_findings = findings.size();
  NameTree *n = readName(use);
  if (!trial_depth)
    return n;
  if (is_failed) {
    r.first = first, r.scope = in, r.own_lists = own_lists, r.base = base, r.order = order, r.use = use;
    r.is_own_name = is_own_name, r.failed_at = failed_at;
  } else if (n && u.num_lasting == num_lasting) {
    // Not with a lambda in it, whose declarations are of one tree.
    std::vector<Finding> found(findings.begin() + num_findings, findings.end());
    r = {first, t, in, own_lists, base, order, u.num_orders, use, is_own_name, is_half_read, nullptr, std::move(found),
         *n};
    // The copy points into the arena if it has arguments, or an error: the symbol of an ambiguous name is new.
    if (n->rare != &NameTree::no_rare || !r.findings.empty())
      u.keepTrees();
  }
  return n;
}

// Behind the name of a declarator without a scope: whether nobody asks what else has the name. A lookup would read
// what waits for it.
bool Parser::isNewName() const {
  return !at(Tok::Less) && declarationScope()->kind != Scope::Namespace &&
         (!own_lists || std::ranges::none_of(*own_lists, [](const TemplateList &l) { return l.params.empty(); }));
}

NameTree *Parser::readName(NameUse use) {
  const Token *const first = t;
  NameTree *outer = nullptr;
  TypeTree *outer_type = nullptr;
  ScopeRef r;
  bool is_qualified = false;
  uint32_t num_unnamed = u.num_unnamed;
  if (at(Tok::ColonColon)) {
    next();
    outer = make<NameTree>(first);
    outer->is_global = true;
    r = {ScopeRef::Namespace, &u.global};
    is_qualified = true;
  } else if (at(Tok::Decltype) || isPackElement(t)) {
    outer_type = parseDecltype();
    if (!outer_type || !expect(Tok::ColonColon))
      return nullptr;
    r = scopeOf(*outer_type, base);
    if (r.kind == ScopeRef::None)
      r.kind = ScopeRef::Dependent;
    is_qualified = true;
  }
  for (;;) {
    const Token *const start = t;
    NameTree *n = make<NameTree>(first, t);
    n->is_global = outer && outer->is_global && !outer->id;
    if (is_qualified && !n->is_global) {
      NameTree::Rare &rare = n->ownRare(arena);
      rare.scope = outer, rare.scope_type = outer_type;
    }
    n->from = scope, n->order = u.num_orders;
    const DepthMask outer_mask = outer ? outer->mask : outer_type ? outer_type->mask : 0;
    n->mask = outer_mask;
    if (is_qualified && accept(Tok::Template))
      n->has_template_keyword = true;
    if (!at(Tok::Identifier)) {
      if (!parseLastName(*n, r, use))
        return nullptr;
      const uint32_t at_token = n->extent.at;
      n->extent = extent(first);
      n->extent.at = at_token;
      return n;
    }
    const Token *const word = t;
    if (t == u.cursor && !u.has_completed && (is_qualified || use != NameUse::Declarator)) [[unlikely]] {
      const Wanted wanted = use == NameUse::Namespace ? Wanted::Namespaces : Wanted::All;
      TypeTree *type = outer_type;
      if (!type && outer && outer->id)
        type = typeTree(TypeTreeKind::Name, first), type->name = outer, type->mask = outer->mask;
      is_qualified ? completeIn(r, type, wanted) : completeName(wanted);
    }
    n->id = t->ident;
    n->extent.at = rel(t);
    next();
    // Only classes, enumerations and namespaces count in front of "::".
    const Want want = at(Tok::ColonColon) && !peek().is(Tok::Star) ? Want::Scope
                      : use == NameUse::Base                       ? Want::Type
                                                                   : Want::Any;
    Found found;
    if (use == NameUse::Namespace)
      found = is_qualified ? lookupIn(r, n->id, Want::Namespace) : lookup(n->id, Want::Namespace);
    if (!found && is_qualified)
      found = lookupIn(r, n->id, want);
    else if (!found && (use != NameUse::Declarator || at(Tok::ColonColon) || !isNewName()))
      found = want == Want::Any ? lookupWord(word) : lookup(n->id, want);
    n->symbol = found;
    // using A = C<[] {}>; A::f(); The lookup created a closure type for the lambda-expression, but the analysis has
    // another one: let it look for the member in the class that it has.
    const bool has_own_class = is_qualified && found.in && num_unnamed != u.num_unnamed;
    if (!has_own_class)
      n->setIn(found.in, arena);
    if (found.is_ambiguous && (use != NameUse::Declarator || at(Tok::ColonColon))) {
      complain(word, ambiguity(*n->id, found));
      n->symbol = arena.create<Symbol>(*n->symbol);
      n->symbol->kind = SymbolKind::Invalid;
    }
    if (found.local_class)
      n->ownRare(arena).local_class = found.local_class, n->mask |= UsesFrame;
    if (r.kind == ScopeRef::Dependent && r.tree)
      n->is_type_of_pattern = namesType(findInTree(*r.tree, n->id, want, /*with_members=*/true));
    const bool is_open =
        r.kind == ScopeRef::Dependent || (is_qualified ? found.may_be_in_base : found.local_class != nullptr);
    if (n->symbol && n->symbol->kind == SymbolKind::Invalid)
      return use == NameUse::Expression && skipInvalidName(*n) ? n : failSilently();
    if (n->symbol && !found.in)
      n->mask |= maskOf(n->symbol);
    if (use == NameUse::Expression)
      n->mask |= maskOfThis(n->symbol);
    // A::A is the constructor, unless a type is wanted: typename A::A. D::A is the base A of D.
    if (const Identifier *const own = r.kind == ScopeRef::Instance ? r.cls->name
                                      : r.tree                     ? r.tree->name
                                                                   : nullptr;
        own == n->id && !at(Tok::ColonColon) &&
        ((use == NameUse::Declarator && r.kind == ScopeRef::Instance) ||
         (n->symbol && n->symbol->is_injected && use != NameUse::Type && use != NameUse::Base))) {
      n->function_kind = FunctionKind::Constructor;
      n->id = id_ctor, n->symbol = nullptr;
    }
    if (isTemplateIdAhead(*n, r)) {
      // In A<T>, the A in A<int> is the template, which does not depend on T.
      const Symbol *const s = n->symbol && !found.in && n->symbol->is_injected ? n->symbol : nullptr;
      if (s && as<ClassTree>(s->tree)->tmpl)
        n->mask = outer_mask | maskOf(as<ClassTree>(s->tree)->symbol);
      if (!parseTemplateArgs(*n))
        return nullptr;
      n->extent.at = rel(word);
      // Another argument of a concept can be in front of these.
      if (use == NameUse::Expression || !n->symbol || targetOf(n->symbol)->kind != SymbolKind::Template ||
          patternOf(*targetOf(n->symbol)))
        checkArgs(*n);
    } else if (at(Tok::Less) && !n->symbol && !is_open && (use == NameUse::Declarator || use == NameUse::Expression)) {
      if (const Token *const behind = afterArgs(t); behind && behind->is(Tok::ColonColon))
        return is_qualified ? failFor(*n, missingName(*n)) : fail(word, missingName(*n, "template"));
    }
    n->extent = extent(first, word);
    const bool is_scope = at(Tok::ColonColon) && !peek().is(Tok::Star);
    if (!is_scope)
      return n;
    // "A ::b" where A is no scope: the end of a declaration such as "friend A ::b();" is rare; clang takes "A::b".
    if (!n->symbol && !is_open)
      return is_qualified ? failFor(*n, missingScope(*n, r)) : fail(start, missingScope(*n, r));
    if (n->symbol && targetOf(n->symbol)->kind == SymbolKind::Variable)
      return n;
    next();
    outer = n, outer_type = nullptr;
    num_unnamed = u.num_unnamed;
    r = is_open && !n->symbol ? ScopeRef{ScopeRef::Dependent} : scopeOf(*n);
    if (r.kind == ScopeRef::None && !is_failed) {
      // A class that is not complete, or no class. The analysis says so when it needs the name.
      r.kind = ScopeRef::Dependent;
    }
    is_qualified = true;
  }
}

NameTree *Parser::nameOf(Symbol &s, const Token *at) {
  NameTree *n = make<NameTree>(at);
  n->id = s.name, n->symbol = &s, n->from = scope, n->order = u.num_orders;
  n->mask = maskOf(&s);
  return n;
}

// The last part of `n` for messages.
std::string Parser::wordsOf(const NameTree &n) const {
  if (n.function_kind == FunctionKind::Constructor && n.scope())
    return wordsOf(*n.scope());
  if (n.function_kind == FunctionKind::Destructor && n.type())
    return "~" + (n.type()->kind == TypeTreeKind::Name ? wordsOf(*n.type()->name) : "");
  if (n.function_kind == FunctionKind::Conversion && n.type())
    return "operator " + wordsOf(*n.type(), base);
  return n.id ? std::string(n.id->name) : "";
}

// "&&" can also be the end of a type.
bool Parser::hasLogicalOperator(const Token *p, const Token *end) const {
  for (; p < end; p = after(p))
    if (p->is(Tok::PipePipe) || (p->is(Tok::AmpAmp) && !p[1].is(Tok::Greater) && !p[1].is(Tok::GreaterGreater) &&
                                 !p[1].is(Tok::Comma) && !p[1].is(Tok::Ellipsis)))
      return true;
  return false;
}

// Whether it has a lambda or a statement expression, which cannot be analyzed twice.
static bool hasStatements(const ExprTree &tree) {
  bool has_any = false;
  NameWalker walker;
  walker.name = [](const NameTree &) {};
  walker.expression = [&](const ExprTree &e) {
    return !(has_any |= e.kind == ExprKind::Lambda || e.kind == ExprKind::Statement);
  };
  walker.walk(&tree);
  return has_any;
}

Symbol *Parser::knownMember(const ExprTree &object, const Identifier *name) {
  if (hasStatements(object))
    return nullptr;
  TypeTree type;
  type.kind = TypeTreeKind::Decltype, type.value = const_cast<ExprTree *>(&object);
  type.mask = object.mask, type.extent = object.extent;
  QualType of = knownType(type);
  while (of && (of->isReference() || of->isPointer()))
    of = of.element();
  Class *const c = of ? u.type_trees.classOf(of) : nullptr;
  return c ? findInClass(*c, name, Want::Any) : nullptr;
}

bool Parser::mayBeginArgs(const ExprTree &object, bool is_arrow, NameTree &n) {
  if (!u.member_templates.contains(n.id) &&
      !(object.mask && namesTemplate(lookup(n.id, Want::Type), /*only_types=*/true)))
    return false;
  // The type of the object tells it, but takes time.
  const Token *const end = afterArgs(t);
  const bool is_logical = end && hasLogicalOperator(t + 1, end);
  bool is_ambiguous = is_logical || (end && (precedenceOf(end->kind) || end->is(Tok::Exclaim) || end->is(Tok::Tilde)));
  for (const Token *p = t + 1; end && p < end && !is_ambiguous; p = after(p))
    is_ambiguous = p->is(Tok::Comma);
  if (!is_ambiguous)
    return true;
  if (hasStatements(object))
    return !is_logical;
  // Only what is no template has a type without arguments. Functions can have templates next to them.
  ExprTree *const member = exprTree(ExprKind::Member, t, t, const_cast<ExprTree *>(&object));
  member->op = is_arrow ? Tok::Arrow : Tok::Dot, member->name = &n;
  TypeTree type;
  type.kind = TypeTreeKind::Decltype, type.value = member, type.mask = object.mask, type.extent = member->extent;
  if (const QualType known = knownType(type))
    return known->isFunction();
  if (Symbol *const s = knownMember(object, n.id))
    return namesTemplate(s);
  return !is_logical || namesTemplate(lookup(n.id, Want::Any));
}

// Behind "." or "->".
NameTree *Parser::parseMemberName(const ExprTree &object, bool is_arrow) {
  const Token *const first = t;
  if (t == u.cursor && !u.has_completed) [[unlikely]]
    completeMember(object, is_arrow);
  const bool has_keyword = accept(Tok::Template);
  // x.A::f, x.A<int>::f and x.decltype(x)::f
  const bool is_type = at(Tok::Decltype) || isPackElement(t);
  if (is_type || at(Tok::Identifier) || at(Tok::ColonColon)) {
    const Token *p = at(Tok::ColonColon) ? t : t + 1;
    if (p->is(Tok::Less))
      p = afterArgs(p);
    if (p && (is_type || p->is(Tok::ColonColon))) {
      Trial trial(*this);
      const size_t num_findings = findings.size();
      NameTree *n = parseName(NameUse::Expression);
      if (n && (findings.size() == num_findings || !hasLogicalOperator(first, p)) && trial.keep())
        return n;
    }
  }
  NameTree *n = make<NameTree>(first, t);
  n->from = scope, n->order = u.num_orders;
  n->has_template_keyword = has_keyword;
  const Token *end = at(Tok::Identifier) ? t + 1 : nullptr;
  if (end && end->is(Tok::Less) && u.class_templates.contains(t->ident)) {
    end = afterArgs(t + 1);
    // x.y < 0 || x.y > ::z
    if (end && hasLogicalOperator(t + 2, end))
      end = nullptr;
  }
  if (end && end->is(Tok::ColonColon)) {
    // The class has a name that is only known in the class of the object.
    NameTree *outer = make<NameTree>(t);
    outer->id = t->ident, outer->from = scope, outer->mask = object.mask;
    outer->has_template_keyword = has_keyword;
    next();
    if (at(Tok::Less) && !parseTemplateArgs(*outer))
      return nullptr;
    next();
    n->has_template_keyword = accept(Tok::Template);
    n->ownRare(arena).scope = outer;
    n->extent.at = rel(t);
  }
  if (!at(Tok::Identifier)) {
    if (!parseLastName(*n, {}, NameUse::Expression, /*is_member_access=*/true))
      return nullptr;
    // The symbol is one of the class of the object.
    n->symbol = nullptr, n->setIn(nullptr, arena);
    const uint32_t at_token = n->extent.at;
    n->extent = extent(first);
    n->extent.at = at_token;
    return n;
  }
  const Token *const word = t;
  n->id = t->ident;
  next();
  if (n->has_template_keyword && !at(Tok::Less) &&
      !complain(word, "a template argument list is expected after a name prefixed by the template keyword"))
    return nullptr;
  if (at(Tok::Less)) {
    if (n->has_template_keyword) {
      if (!parseTemplateArgs(*n))
        return nullptr;
    } else if (mayBeginArgs(object, is_arrow, *n)) {
      bool has_args;
      {
        Trial trial(*this);
        NameTree probe = *n;
        has_args = parseTemplateArgs(probe) && !at(Tok::Identifier) && !at(Tok::Number) && !at(Tok::ColonColon) &&
                   trial.keep();
        if (has_args)
          *n = probe;
      }
      // [temp.names]: a.f<X(); is no comparison if f is a template.
      if (Symbol *const s = has_args || trial_depth ? nullptr : knownMember(object, n->id);
          s && namesTemplate(s) && !parseTemplateArgs(*n))
        return nullptr;
    }
  }
  n->extent = extent(first, word);
  return n;
}

bool isTypeWord(Tok k) {
  switch (k) {
  case Tok::Void:
  case Tok::Bool:
  case Tok::BoolCXX:
  case Tok::CharType:
  case Tok::Short:
  case Tok::Int:
  case Tok::Long:
  case Tok::Float:
  case Tok::Double:
  case Tok::Signed:
  case Tok::Unsigned:
  case Tok::Struct:
  case Tok::Class:
  case Tok::Union:
  case Tok::Enum:
  case Tok::Complex:
  case Tok::Atomic:
  case Tok::BitInt:
  case Tok::Float16:
  case Tok::BFloat16:
  case Tok::Float128:
  case Tok::Int128:
  case Tok::Typeof:
  case Tok::TypeofUnqual:
  case Tok::WChar:
  case Tok::Char8:
  case Tok::Char16:
  case Tok::Char32:
    return true;
  default:
    return false;
  }
}

bool isStorageWord(Tok k) {
  switch (k) {
  case Tok::Typedef:
  case Tok::Extern:
  case Tok::Static:
  case Tok::Register:
  case Tok::Thread:
  case Tok::ThreadLocal:
  case Tok::Inline:
  case Tok::Noreturn:
  case Tok::Constexpr:
  case Tok::Constinit:
  case Tok::Consteval:
  case Tok::Mutable:
  case Tok::Virtual:
  case Tok::Explicit:
  case Tok::Friend:
    return true;
  default:
    return false;
  }
}

// Whether a type begins at t. `is_typename_implied`: a dependent name is one, too.
Parser::TypeStart Parser::startsType(bool is_typename_implied, bool is_kept) {
  if (isTypeWord(t->kind))
    return {true};
  switch (t->kind) {
  case Tok::AutoType:
  case Tok::Typename:
  case Tok::Const:
  case Tok::Volatile:
  case Tok::Restrict:
  case Tok::Nullability:
  case Tok::Attribute:
    return {true};
  case Tok::Auto:
    return {lang.isCXX()};
  case Tok::Decltype:
    if (!after(t + 1)->is(Tok::ColonColon))
      return {true};
    break;
  case Tok::Extension: {
    const Restore<const Token *> here(t, t + 1);
    return startsType(is_typename_implied);
  }
  case Tok::Identifier:
    if (peek().is(Tok::LParen) && Traits::transformNamed(t->ident->name) >= 0)
      return {true};
    if (atDecltype()) {
      Symbol *const s = lookup(t->ident, Want::Any);
      return {s && s->is_pack && namesType(s)};
    }
    break;
  case Tok::ColonColon:
    if (peek().is(Tok::New) || peek().is(Tok::Delete))
      return {false};
    break;
  default:
    // C++ takes a storage class for the beginning of a type that has no use for it.
    return {lang.isCXX() && isStorageWord(t->kind)};
  }
  const Tok second = peek().kind;
  if (!is_kept && at(Tok::Identifier) && second != Tok::ColonColon && second != Tok::Less && second != Tok::Auto &&
      second != Tok::Decltype) {
    Symbol *const s = lookupWord(t);
    return {s && s->kind != SymbolKind::Invalid && namesType(s)};
  }
  std::optional<Trial> trial;
  if (!is_kept)
    trial.emplace(*this);
  NameTree *const n = parseName(NameUse::Type);
  auto answer = [&](bool is_type) { return TypeStart{.is_type = is_type, .name = n}; };
  if (!n || n->function_kind != FunctionKind::Plain)
    return answer(false);
  if (namesConcept(*n) && (at(Tok::Auto) || at(Tok::Decltype)))
    return answer(true);
  if (n->symbol)
    return answer(namesType(n->symbol) && !(n->has_args && targetOf(n->symbol)->kind == SymbolKind::Typedef));
  if (n->is_type_of_pattern || !n->isQualified())
    return answer(n->is_type_of_pattern);
  // A<decltype(v)>::type x; where v is a local variable needs no typename, but only the analysis knows A.
  if (!(n->mask & ~UsesFrame))
    return answer(n->mask && (is_typename_implied || at(Tok::Identifier)));
  if (!is_typename_implied) {
    const bool is_lacking =
        !n->has_args && (at(Tok::Identifier) || (!at(Tok::ColonColon) && !at(Tok::Attribute) && startsType()));
    // What the class around does not have is no type.
    const bool names_dependent = !(n->mask & HasError) && !(n->scope() && scopeOf(*n->scope()).kind == ScopeRef::Tree);
    return {false, names_dependent, names_dependent && is_lacking, n};
  }
  return answer(true);
}

bool Parser::namesConcept(const NameTree &n) {
  const Symbol *const s = n.symbol ? targetOf(n.symbol) : nullptr;
  return s && s->kind == SymbolKind::Template && as<TemplateTree>(s->tree)->value;
}

// Null, without an error, if no concept is at t.
NameTree *Parser::parseConcept() {
  if (!at(Tok::Identifier) && !at(Tok::ColonColon))
    return nullptr;
  Trial trial(*this);
  NameTree *n = parseName(NameUse::Type);
  return n && namesConcept(*n) && trial.keep() ? checkConcept(n) : nullptr;
}

// `n` names a concept and constrains a type.
NameTree *Parser::checkConcept(NameTree *n) {
  const Symbol *const s = targetOf(n->symbol);
  const auto &concept_ = *as<TemplateTree>(s->tree);
  const Token *const word = &tokens[base + n->extent.at];
  if (concept_.params.empty() || concept_.has_param_error)
    return n;
  if (concept_.params[0]->param_kind != SymbolKind::TypeParam) {
    complain(word, "concept named in type constraint is not a type concept");
    n->mask |= HasError;
  } else if (!n->has_args && concept_.params.size() > 1 && !concept_.params[1]->has_default &&
             !concept_.params[1]->is_pack) {
    complain(word, quoted(n->id) +
                       " requires more than 1 template argument; provide the remaining arguments explicitly to "
                       "use it here");
    n->mask |= HasError;
  } else {
    checkArgs(*n, /*num_in_front=*/1);
  }
  return n;
}

// Null if the name is no type. With `is_typename` that is an error.
std::string Parser::constructorAsType(const Identifier &name, bool has_args) {
  return "qualified reference to " + quoted(&name) + " is a constructor name rather than " +
         (has_args ? "a template name" : "a type") + " in this context";
}

TypeTree *Parser::parseTypeOfName(bool is_typename, NameUse use, NameTree *read) {
  const Token *const first = read ? &tokens[base + read->extent.first] : t;
  NameTree *const n = read ? read : parseName(use);
  if (!n)
    return nullptr;
  n->is_typename = is_typename;
  const Symbol *s = targetOf(n->symbol);
  // The type of a local variable of a template is known only in an instance, but a name alone does not depend on it.
  const DepthMask mask = n->isQualified() ? n->mask : n->mask & ~UsesFrame;
  // An instance can have the type, but a namespace has what was declared.
  const bool may_be_type =
      is_typename && !n->is_global && !(n->scope() && !s && scopeOf(*n->scope()).kind == ScopeRef::Namespace);
  if (s ? !namesType(n->symbol)
        : (at(Tok::Less) && !mask && !n->is_type_of_pattern) ||
              !(may_be_type || n->is_type_of_pattern || (n->isQualified() && mask))) {
    std::string name(n->id ? n->id->name : "");
    if (!s && !trial_depth && (first->is(Tok::Identifier) || first->is(Tok::ColonColon))) {
      t = first, is_half_read = false;
      return parseUnknownType(use);
    }
    return fail(first, s ? "'" + name + "' does not name a type" : "unknown type name '" + name + "'");
  }
  // The name of a class behind the class itself is that of its constructors.
  if (s && s->is_injected && !is_typename && use == NameUse::Type && n->isQualified() && !n->has_template_keyword) {
    const ScopeRef r = n->scope() ? scopeOf(*n->scope()) : scopeOf(*n->scope_type(), base);
    const ClassTree *const own = as<ClassTree>(s->tree);
    if (r.kind == ScopeRef::Instance ? n->in() == r.cls : r.kind == ScopeRef::Tree && r.tree->symbol == own->symbol)
      complain(&tokens[base + n->extent.at], constructorAsType(*n->id, n->has_args));
  }
  // A template without arguments: they are deduced.
  const bool is_deduced =
      s && !n->has_args && (s->kind == SymbolKind::Template || s->kind == SymbolKind::TemplateParam);
  TypeTree *type = typeTree(is_deduced ? TypeTreeKind::Deduced : TypeTreeKind::Name, first);
  type->name = n, type->mask = n->mask;
  type->extent.at = n->extent.at;
  return type;
}
} // namespace lamvil::front
