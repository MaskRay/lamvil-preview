//===- Parser.cpp - Tokens, scopes and lookup while reading ---------------===//
#include "Front/Parser.h"

namespace lamvil::front {
void Scope::add(Symbol &s, Arena &arena) {
  if (waiting && s.name->num_waiting)
    readWaiting(*s.name);
  if (count * 4 >= table.size() * 3) {
    const std::span<Symbol *> old = table;
    const size_t size = old.empty() ? 4 : old.size() * 2;
    auto *slots = static_cast<Symbol **>(arena.allocate(size * sizeof(Symbol *), alignof(Symbol *)));
    std::fill(slots, slots + size, nullptr);
    table = {slots, size};
    for (Symbol *e : old)
      if (e) {
        uint32_t i = slotOf(e->name);
        while (table[i])
          i = (i + 1) & (size - 1);
        table[i] = e;
      }
  }
  uint32_t i = slotOf(s.name);
  while (table[i] && table[i]->name != s.name)
    i = (i + 1) & (table.size() - 1);
  count += !table[i];
  // One that has waited can come behind later ones.
  Symbol **newer = &table[i];
  while (*newer && (*newer)->order > s.order)
    newer = &(*newer)->prev;
  s.prev = *newer;
  *newer = &s;
  s.scope = this;
}

void Scope::remove(const Symbol &s) {
  uint32_t i = slotOf(s.name);
  while (table[i]->name != s.name)
    i = (i + 1) & (table.size() - 1);
  Symbol **newer = &table[i];
  while (*newer != &s)
    newer = &(*newer)->prev;
  *newer = s.prev;
}

Parser::Parser(Unit &u)
    : ParserState{{&u.global}}, u(u), arena(u.trees), tokens(u.tokens), lang(u.options.lang), t(u.tokens.begin()),
      id_final(&u.identifiers.get("final")), id_override(&u.identifiers.get("override")),
      id_ctor(&u.identifiers.get("{ctor}")), id_dtor(&u.identifiers.get("{dtor}")),
      id_conversion(&u.identifiers.get("operator type")), id_assign(&u.identifiers.get("operator=")),
      id_equal(&u.identifiers.get("operator==")), id_spaceship(&u.identifiers.get("operator<=>")) {
  is_extern_c = !lang.isCXX();
  pushVisibility({}, nullptr);
}

//===----------------------------------------------------------------------===//
// Tokens
//===----------------------------------------------------------------------===//

std::nullptr_t Parser::stop(const Token *at) {
  if (!is_failed)
    failed_at = at;
  is_failed = true;
  // Everything ends at the end of the file.
  t = tokens.end() - 1, is_half_read = false;
  return nullptr;
}

std::nullptr_t Parser::fail(const Token *at, std::string message) {
  if (!is_failed && !trial_depth && has_noted)
    u.loud.silence();
  else if (!is_failed && !trial_depth)
    u.error(at->loc, std::move(message));
  return stop(at);
}

std::nullptr_t Parser::unsupported(const Token *at, std::string feature) {
  if (!is_failed && !trial_depth)
    u.unsupported(at->loc, std::move(feature));
  return stop(at);
}

std::nullptr_t Parser::failSilently() {
  if (!is_failed && !trial_depth)
    u.loud.silence();
  return stop(t);
}

bool Parser::reportAt(SourceLoc loc, std::string message) {
  if (!u.loud.goOn())
    return false;
  u.error(loc, std::move(message));
  return u.loud.goOn();
}

bool Parser::note(const Token *at, std::string message) {
  if (is_failed || trial_depth)
    return fail(at, std::move(message)), false;
  if (!reportAt(at->loc, std::move(message)))
    return stop(at), false;
  return has_noted = true;
}

bool Parser::complain(const Token *at, std::string message) {
  if (trial_depth)
    return findings.push_back({at, std::move(message)}), true;
  return !is_failed && (reportAt(at->loc, std::move(message)) || stop(at));
}

std::nullptr_t Parser::failFor(const NameTree &n, std::string message, bool is_tag) {
  // An error in a class says nothing about its constructors, although they have its name.
  const bool follows = !is_tag && n.function_kind != FunctionKind::Constructor &&
                       n.function_kind != FunctionKind::Destructor && u.isBroken(n.id);
  return follows ? failSilently() : fail(&tokens[base + n.extent.at], std::move(message));
}

std::nullptr_t Parser::expected(const char *what) {
  return is_failed || trial_depth ? failSilently() : fail(t, std::string("expected ") + what);
}

bool Parser::accept(Tok k) {
  if (!at(k))
    return false;
  next();
  return true;
}

// Where the statement or expression in the line of the cursor probably begins, or null.
const Token *Parser::cursorLine() const {
  const Token *line = u.cursor;
  while (line && line != tokens.begin() && !line->has(Token::StartOfLine))
    --line;
  // || b.
  // } else if (b.
  while (line != u.cursor &&
         (line->is(Tok::RBrace) || line->is(Tok::Else) || line->is(Tok::Colon) || line->is(Tok::Question) ||
          line->is(Tok::Comma) || line->is(Tok::AmpAmp) || line->is(Tok::PipePipe) || line->is(Tok::Equal) ||
          line->is(Tok::Plus) || line->is(Tok::LessLess)))
    ++line;
  return line;
}

// What is skipped after an error ends at such a token.
bool Parser::leadsToCursor(const Token *p) const {
  return u.cursor && (p == cursorLine() || (p->is(Tok::LBrace) && u.hasCursor(p, after(p))));
}

bool Parser::expect(Tok k) {
  if (accept(k))
    return true;
  if (is_failed || trial_depth)
    return failSilently(), false;
  std::string message = std::string("expected '") + spelling(k) + "'";
  if (k != Tok::RParen && k != Tok::RBracket && k != Tok::RBrace)
    return fail(t, std::move(message)), false;
  // Up to the bracket, or to a semicolon in front of it.
  if (!note(t, std::move(message)))
    return false;
  while (!at(Tok::RParen) && !at(Tok::RBracket) && !at(Tok::RBrace) && !at(Tok::Semi) && !at(Tok::Eof) &&
         !leadsToCursor(t))
    t = after(t);
  // In f(a}; the brace closes the parenthesis, see Preprocessor::matchBrackets().
  const Tok open = k == Tok::RParen ? Tok::LParen : k == Tok::RBracket ? Tok::LBracket : Tok::LBrace;
  if (at(k) || ((at(Tok::RParen) || at(Tok::RBracket) || at(Tok::RBrace)) && tokens[t->match].is(open)))
    next();
  return true;
}

// At the end of the token in front of t.
void Parser::noteSemicolon(const char *behind) {
  const SourceLoc loc = t[-1].length != Token::long_text ? u.diags.sources.shown(t[-1].loc) + t[-1].length : t->loc;
  const std::string message = std::string("expected ';'") + (!behind            ? ""
                                                             : behind[0] == ' ' ? behind
                                                                                : std::string(" after ") + behind);
  if (!is_failed && !(has_noted ? u.loud.goOn() : reportAt(loc, message)))
    stop(t);
}

bool Parser::expectSemicolon(Ending ending) {
  if (accept(Tok::Semi))
    return true;
  if (is_failed || trial_depth || t == tokens.begin())
    return expect(Tok::Semi);
  // GNU C: struct S { int i };
  if (ending == Ending::Member && !lang.isCXX() && at(Tok::RBrace))
    return true;
  if (ending != Ending::Skips && (at(Tok::RParen) || at(Tok::RBracket)) && peek().is(Tok::Semi)) {
    if (!note(t, std::string("extraneous '") + spelling(t->kind) + "' before ';'"))
      return false;
    next(), next();
    return true;
  }
  const Scope::Kind in = declarationScope()->kind;
  const char *const behind = ending == Ending::Expression    ? "expression"
                             : ending == Ending::Member      ? " at end of declaration list"
                             : ending != Ending::Declaration ? nullptr
                             : in == Scope::Namespace        ? "top level declarator"
                             : in == Scope::Class            ? " at end of declaration list"
                                                             : " at end of declaration";
  noteSemicolon(behind);
  if (is_failed)
    return false;
  if (ending == Ending::Stays || ending == Ending::Expression ||
      (ending == Ending::Declaration && startsDeclaration()) ||
      (ending == Ending::Member && t->has(Token::StartOfLine) && startsDeclaration()))
    return true;
  while (!at(Tok::Semi) && !at(Tok::RBrace) && !at(Tok::Eof) && !leadsToCursor(t)) {
    const bool is_end = ending == Ending::Declaration && at(Tok::LBrace);
    t = after(t);
    if (is_end)
      break;
  }
  accept(Tok::Semi);
  return true;
}

const Token *Parser::after(const Token *open) const {
  return open->is(Tok::LParen) || open->is(Tok::LBrace) || open->is(Tok::LBracket) ? &tokens[open->match] + 1
                                                                                   : open + !open->is(Tok::Eof);
}

bool Parser::expectGreater() {
  if (at(Tok::GreaterGreater) && !is_half_read)
    return is_half_read = true;
  if (at(Tok::Greater) || (at(Tok::GreaterGreater) && is_half_read)) {
    next();
    return true;
  }
  expected("'>'");
  return false;
}

template <class T> T *Parser::make(const Token *first, const Token *at) {
  T *tree = arena.create<T>();
  tree->extent = extent(first, at);
  return tree;
}
template NameTree *Parser::make<NameTree>(const Token *, const Token *);

const Token *Parser::afterError(const Token *p) const {
  const Token *const start = p;
  bool has_body = !p->is(Tok::Struct) && !p->is(Tok::Class) && !p->is(Tok::Union) && !p->is(Tok::Enum) &&
                  !p->is(Tok::Typedef) && !p->is(Tok::Return) && !p->is(Tok::CoReturn);
  while (!p->is(Tok::Eof) && !p->is(Tok::RBrace)) {
    if (p->is(Tok::Semi) && !p[1].is(Tok::Else))
      return p + 1;
    if (p->is(Tok::Equal))
      has_body = false;
    const bool is_body = p->is(Tok::LBrace) && has_body &&
                         (p == start || (!p[-1].is(Tok::Equal) && !p[-1].is(Tok::Comma) && !p[-1].is(Tok::Return) &&
                                         !p[-1].is(Tok::Greater) && !p[-1].is(Tok::RBracket)));
    p = after(p);
    if (is_body && !p->is(Tok::Else) && !p->is(Tok::Catch) && !(start->is(Tok::Do) && p->is(Tok::While)) &&
        !p->is(Tok::Semi) && !p->is(Tok::RParen) && !p->is(Tok::Comma) && !p->is(Tok::Greater) &&
        !p->is(Tok::GreaterGreater) && !p->is(Tok::Dot) && !p->is(Tok::Arrow))
      return p;
  }
  return p == start && p->is(Tok::RBrace) ? p + 1 : p;
}

bool Parser::Part::skip(const Token *at) {
  if (p.trial_depth || !at || !p.u.loud.goOn())
    return false;
  goBack();
  p.t = at;
  return true;
}

bool Parser::Part::skip(Tok end) {
  int angles = 0;
  for (const Token *q = start;; q = p.after(q)) {
    const bool is_double = end == Tok::Greater && q->is(Tok::GreaterGreater);
    if (angles <= 0 && (q->is(Tok::Comma) || q->is(end) || is_double))
      return skip(q);
    // The second half of it is the end.
    if (is_double && angles == 1)
      return skip(q) && (p.is_half_read = true);
    angles -= is_double ? 2 : 0;
    if ((q->is(Tok::Semi) && end != Tok::Greater) || (q != start && q == p.cursorLine()))
      return skip(q);
    if (q->is(Tok::Eof) || q->is(Tok::Semi) || q->is(Tok::RBrace) || q->is(Tok::RParen) || q->is(Tok::RBracket) ||
        q->is(Tok::LBrace))
      return false;
    angles += q->is(Tok::Less) - q->is(Tok::Greater);
  }
}

const Token *Parser::Part::lastName() const {
  const Token *name = nullptr;
  for (const Token *q = start; q < p.t && !q->is(Tok::Equal); q = p.after(q))
    if (q->is(Tok::Identifier) && q != start)
      name = q;
  return name;
}

// The last name in A<...>::B, which begins at `name`.
const Token *Parser::lastOf(const Token *name) {
  for (const Token *q = name;;) {
    q = q[1].is(Tok::Less) ? afterArgs(q + 1) : q + 1;
    if (!q || !q->is(Tok::ColonColon) || !q[1].is(Tok::Identifier))
      return name;
    name = ++q;
  }
}

// The names that the tokens seem to declare: "T x" in front of the first "(", "[", "=", "{", "," or ";". One behind
// the error is not declared for clang, which reports its uses.
void Parser::Recovery::declareNames(const Token *end) {
  if (!p.failed_at)
    return;
  // In N::Unknown x; the error is in front of x. In other declarations, what is behind it can be wrong, too.
  if (!start->is(Tok::Identifier) && !start->is(Tok::ColonColon))
    end = std::min(end, p.failed_at);
  Scope *const place = p.declarationScope();
  const Token *first = start + 1;
  if (start->is(Tok::Template) && first->is(Tok::Less))
    if (const Token *behind = p.afterArgs(first))
      first = behind + 1;
  // An alias is not declared, either.
  if (first[-1].is(Tok::Using))
    return;
  if (start->is(Tok::Identifier) && first->is(Tok::LParen) && p.cls && p.cls->name == start->ident)
    p.u.setBroken(start->ident);
  for (const Token *q = first - 1; q < end; q = p.after(q))
    if ((q->is(Tok::Class) || q->is(Tok::Struct) || q->is(Tok::Union) || q->is(Tok::Enum)) && q[1].is(Tok::Identifier))
      p.u.setBroken(p.lastOf(q + 1)->ident);
    else if (q->is(Tok::Operator))
      p.u.broken.insert("operator");
    else if (q->is(Tok::LBrace) || q->is(Tok::Semi) || q->is(Tok::Equal))
      break;
  for (const Token *q = first; q < end && !q->is(Tok::Semi) && !q->is(Tok::Equal) && !q->is(Tok::LBrace);
       q = p.after(q)) {
    const Token &before = q[-1], &behind = q[1];
    const bool is_behind_type = before.is(Tok::Identifier) || before.is(Tok::Greater) || before.is(Tok::Star) ||
                                before.is(Tok::Amp) || before.is(Tok::AmpAmp) || isKeyword(before.kind);
    if (!q->is(Tok::Identifier) || !is_behind_type ||
        !(behind.is(Tok::LParen) || behind.is(Tok::LBracket) || behind.is(Tok::Equal) || behind.is(Tok::LBrace) ||
          behind.is(Tok::Comma) || behind.is(Tok::Semi) || behind.is(Tok::Colon)))
      continue;
    Symbol *const known = place->find(q->ident);
    p.u.setBroken(q->ident);
    // At a cursor, A a = ; still has the type.
    if (known && (known->order <= order || p.u.cursor))
      continue;
    Symbol *const s = p.arena.create<Symbol>();
    s->kind = SymbolKind::Invalid, s->name = q->ident, s->order = ++p.u.num_orders;
    place->add(*s, p.arena);
  }
}

bool Parser::Recovery::recover() {
  if (p.trial_depth)
    return !p.is_failed;
  if (!p.u.loud.goOn()) {
    p.is_failed = true, p.t = p.tokens.end() - 1;
    return false;
  }
  if (!p.is_failed)
    return true;
  goBack();
  p.is_greater_end = p.is_single_linkage = p.is_own_name = false;
  if (p.delayed)
    p.delayed->shrink(num_delayed);
  const Token *end = p.resume_at ? p.resume_at : p.afterError(start);
  // f(1 2,
  //   a.
  if (p.u.hasCursor(start, end) && p.failed_at)
    if (const Token *const line = p.cursorLine(); line > start && line >= p.failed_at)
      end = line;
  p.resume_at = nullptr;
  declareNames(end);
  p.t = end;
  return true;
}

Parser::Trial::Trial(Parser &p)
    : p(p), start(p.t), half(p.is_half_read), failed(p.is_failed), outer_greater(p.is_greater_end), place(p),
      slots(p.function ? p.function->num_slots : 0), delayed(p.delayed), num_delayed(delayed ? delayed->size() : 0),
      num_findings(p.findings.size()), invented(p.invented), num_invented(invented ? invented->size() : 0),
      trees(p.arena.mark()), num_kept(p.u.num_kept), num_lasting(p.u.num_lasting), num_orders(p.u.num_orders),
      open_visibility(p.open_visibility), visibility(p.visibility) {
  ++p.trial_depth;
}

bool Parser::Trial::keep() {
  if (p.is_failed)
    return false;
  is_over = true;
  if (!--p.trial_depth && !p.findings.empty())
    for (Finding &f : std::exchange(p.findings, {}))
      p.complain(f.at, std::move(f.message));
  return true;
}

Parser::Trial::~Trial() {
  if (is_over)
    return;
  --p.trial_depth;
  p.t = start, p.is_half_read = half, p.is_failed = failed, p.is_greater_end = outer_greater;
  p.ParserPlace::operator=(place);
  p.findings.resize(num_findings);
  p.open_visibility = open_visibility, p.visibility = visibility;
  // A class that the trial was the first to name keeps its slot.
  if (place.function && p.u.num_lasting == num_lasting)
    place.function->num_slots = slots;
  if (delayed)
    delayed->shrink(num_delayed);
  if (invented)
    invented->resize(num_invented);
  // Nothing is left of what it has declared, so the next read of the same tokens takes the same numbers.
  if (p.u.num_lasting == num_lasting)
    p.u.num_orders = num_orders;
  else
    p.u.keepTrees();
  // Its scopes are freed, and others can get their addresses.
  if (p.found_word.scope != place.scope)
    p.found_word.word = nullptr;
  p.arena.rewind(num_kept == p.u.num_kept ? trees : p.u.kept);
}

//===----------------------------------------------------------------------===//
// Scopes
//===----------------------------------------------------------------------===//

Scope *Parser::enter(Scope::Kind kind, DeclTree *owner) {
  Scope *s = arena.create<Scope>();
  s->kind = kind, s->parent = scope, s->owner = owner;
  return scope = s;
}

// Lists of parameters hold no other declarations.
Scope *Parser::declarationScope() const {
  Scope *s = scope;
  while (s->kind == Scope::TemplateParams)
    s = s->parent;
  return s;
}

bool Parser::isLocalScope() const {
  const Scope *s = declarationScope();
  return s->kind == Scope::Block || s->kind == Scope::Params;
}

Scope *Parser::namespaceAround(Scope *s) const {
  while (s->kind != Scope::Namespace)
    s = s->parent;
  return s;
}

// Of a variable, function or typedef.
static bool hasInvalidType(const DeclTree *d) {
  if (d && d->kind == DeclTreeKind::Template)
    d = as<TemplateTree>(d)->pattern;
  const TypeTree *type = nullptr;
  if (d && (d->kind == DeclTreeKind::Variable || d->kind == DeclTreeKind::Field))
    type = as<VariableTree>(d)->type;
  else if (d && d->kind == DeclTreeKind::Function)
    type = as<FunctionTree>(d)->type;
  else if (d && d->kind == DeclTreeKind::Typedef)
    type = as<TypedefTree>(d)->type;
  return type && (type->mask & HasError);
}

// In C tags have a name space of their own.
Identifier *Parser::tagName(Identifier *name) {
  if (!name || lang.isCXX())
    return name;
  if (!name->tag)
    name->tag = &u.identifiers.get("struct " + std::string(name->name));
  return static_cast<Identifier *>(name->tag);
}

bool Parser::checkRepeated(SymbolKind kind, const Identifier *name, const DeclTree *tree, const Scope &in) {
  const Symbol *old = in.find(name);
  // The block of a function is the scope of its parameters.
  if (!old && function && &in == function->body_scope)
    old = function->params_scope->find(name);
  if (!old || kind == SymbolKind::Class || kind == SymbolKind::Enum)
    return true;
  auto is_extern = [](const Symbol &s) {
    return s.tree && (s.tree->kind == DeclTreeKind::Function ||
                      (s.tree->kind == DeclTreeKind::Variable &&
                       as<VariableTree>(s.tree)->specifiers->storage == Storage::Extern));
  };
  // Whether the types agree is known later.
  if (old->kind == kind &&
      (kind == SymbolKind::Typedef || kind == SymbolKind::Function ||
       (kind == SymbolKind::Variable && is_extern(*old) && tree && tree->kind == DeclTreeKind::Variable &&
        as<VariableTree>(tree)->specifiers->storage == Storage::Extern)))
    return true;
  const bool is_field = kind == SymbolKind::Field;
  return note(tree ? &tokens[tree->base + tree->extent.at] : t,
              (is_field ? "duplicate member '" : "redefinition of '") + std::string(name->name) + "'" +
                  (old->kind == kind || is_field ? "" : " as different kind of symbol"));
}

bool Parser::checkSpecifiersInC(const Specifiers &s, const Declarator *d, const Token *first) {
  auto wrong = [&](std::string message) { return note(first, std::move(message)); };
  const TypeTree *type = s.type;
  while (type && type->kind == TypeTreeKind::Qualified)
    type = type->element;
  const DeclTree *tag = type && type->kind == TypeTreeKind::Tag    ? type->decl
                        : type && type->kind == TypeTreeKind::Name ? type->name->symbol->tree
                                                                   : nullptr;
  if (tag && tag->kind != DeclTreeKind::Class && tag->kind != DeclTreeKind::Enum)
    tag = nullptr;
  const bool is_function = d && d->function && d->type->kind == TypeTreeKind::Function;
  if (s.is_inline && !(is_function && s.storage != Storage::Typedef) && !wrong("'inline' can only appear on functions"))
    return false;
  if (s.is_noreturn && !(is_function && s.storage != Storage::Typedef) &&
      !note(wordOf(s, {Tok::Noreturn}), noFunction(Tok::Noreturn)))
    return false;
  if (is_function && s.storage == Storage::Typedef && at(Tok::LBrace))
    return fail(d->at, "function definition declared 'typedef'"), false;
  if (s.is_thread && is_function) {
    const Token *const word = wordOf(s, {Tok::Thread, Tok::ThreadLocal});
    return note(word, "'" + std::string(textOf(*word)) + "' is only allowed on variable declarations");
  }
  if (s.is_thread && d && !is_function && isLocalScope() && s.storage != Storage::Static &&
      s.storage != Storage::Extern) {
    const Token *word = first;
    while (!word->is(Tok::Thread) && !word->is(Tok::ThreadLocal) && word != d->at)
      ++word;
    if (!wrong(std::string(word->is(Tok::Thread) ? "'__thread'" : "'_Thread_local'") +
               " variables must have global storage"))
      return false;
  }
  const std::string key = !tag || d                               ? ""
                          : tag->kind == DeclTreeKind::Enum       ? "enum"
                          : as<ClassTree>(tag)->key == Tok::Union ? "union"
                                                                  : "struct";
  if (!key.empty() && s.type->kind == TypeTreeKind::Qualified && (s.type->quals & QualType::Restrict) &&
      !wrong("restrict requires a pointer or reference ('" + key +
             (tag->name ? " " + std::string(tag->name->name) : "") + "' is invalid)"))
    return false;
  if (!s.is_constexpr)
    return true;
  if (!key.empty())
    return wrong(key + " cannot be marked constexpr");
  if (s.storage == Storage::Typedef)
    return wrong("typedef cannot be constexpr");
  if (!d || is_function)
    return wrong("'constexpr' can only be used in variable declarations");
  if (s.storage == Storage::Extern || s.is_thread)
    return wrong(std::string("cannot combine with previous '") + (s.is_thread ? "_Thread_local" : "constexpr") +
                 "' declaration specifier");
  return at(Tok::Equal) || wrong("constexpr variable '" + std::string(d->name ? d->name->name : "") +
                                 "' must be initialized by a constant expression");
}

// Whether the entity of a declaration in a block can need its tree when the body was checked.
static bool isLasting(SymbolKind kind, const DeclTree *tree) {
  if (kind != SymbolKind::Variable || !tree)
    return kind != SymbolKind::Typedef;
  const Specifiers *const s =
      tree->kind == DeclTreeKind::Binding ? as<BindingTree>(tree)->specifiers : as<ValueTree>(tree)->specifiers;
  return s && (s->storage == Storage::Static || s->storage == Storage::Extern || s->is_thread);
}

Symbol *Parser::declare(SymbolKind kind, Identifier *name, DeclTree *tree, Scope *in) {
  if (!in)
    in = declarationScope();
  if (in->kind == Scope::Params)
    createSymbolsOfParams();
  if (!lang.isCXX() && name && !trial_depth)
    checkRepeated(kind, name, tree, *in);
  Symbol *s = arena.create<Symbol>();
  s->kind = kind, s->name = name, s->tree = tree, s->access = access;
  s->order = ++u.num_orders;
  if (function && !trial_depth && isLasting(kind, tree))
    ++u.num_lasting;
  s->depth = tree ? tree->depth : depth;
  s->is_templated = s->depth != 0;
  s->is_broken = u.diags.num_earlier && hasInvalidType(tree);
  if (tree) {
    tree->access = access;
    if (!tree->symbol)
      tree->symbol = s;
  }
  switch (in->kind) {
  case Scope::Block:
  case Scope::Params:
    // The first typedef for a type of a namespace needs no frame, so the parser knows the instances for it.
    if (kind == SymbolKind::Typedef && lang.isCXX() && !s->is_templated && tree && !as<TypedefTree>(tree)->type->mask &&
        tree->attributes().empty() && !in->find(name))
      break;
    s->is_local = true;
    s->setFunction(function);
    s->slot = function->num_slots++;
    break;
  case Scope::Class: {
    auto &c = *as<ClassTree>(in->owner);
    s->slot = c.num_slots++;
    // Members of local classes are of the frame that the class is in.
    if (kind == SymbolKind::Template)
      u.member_templates.insert(name);
    break;
  }
  default:
    break;
  }
  // "class A" declares A in the scope around, even if the tokens are read again.
  const bool is_elaborated = tree && tree->kind == DeclTreeKind::Class && as<ClassTree>(tree)->is_elaborated;
  if (tree && kind != SymbolKind::Using && !is_elaborated && in == declarationScope())
    checkShadow(name, &tokens[tree->base + tree->extent.at]);
  if (name && (!trial_depth || is_elaborated)) {
    in->add(*s, arena);
    if (lang.isCXX() && s->prev && tree && kind != SymbolKind::Using && !trial_depth &&
        !checkKind(*s, &tokens[tree->base + tree->extent.at]))
      return s;
    if (lang.isCXX() && (s->prev || in->is_body) && tree && kind != SymbolKind::Template)
      checkRedeclared(*s, &tokens[tree->base + tree->extent.at]);
  } else {
    s->scope = in;
  }
  if (s->is_broken)
    u.setBroken(name);
  return s;
}

//===----------------------------------------------------------------------===//
// Lookup
//===----------------------------------------------------------------------===//

bool Parser::fits(const Symbol &declared, Want want) {
  const Symbol &s = *targetOf(const_cast<Symbol *>(&declared));
  if (want == Want::Any)
    return true;
  if (want == Want::Namespace)
    return s.kind == SymbolKind::Namespace;
  switch (s.kind) {
  case SymbolKind::Namespace:
    return want == Want::Scope;
  case SymbolKind::Class:
  case SymbolKind::Enum:
  case SymbolKind::Typedef:
  case SymbolKind::TypeParam:
  case SymbolKind::TemplateParam:
    return true;
  case SymbolKind::Template: {
    const DeclTree *pattern = as<TemplateTree>(s.tree)->pattern;
    return pattern && (pattern->kind == DeclTreeKind::Class || pattern->kind == DeclTreeKind::Typedef);
  }
  // Nobody knows before there is an instance.
  case SymbolKind::Using:
    return s.tree && as<UsingTree>(s.tree)->is_typename;
  case SymbolKind::Set:
    return std::any_of(s.set().begin(), s.set().end(), [&](const Symbol *e) { return fits(*e, want); });
  default:
    return false;
  }
}

// The newest declaration that a lookup sees; other things hide a class or enumeration of the same scope.
Symbol *Parser::visible(Symbol *s, Want want, bool with_hidden) {
  while (s && ((s->is_hidden && !with_hidden) || !fits(*s, want))) {
    // using N::e; can name an enumeration that a function hides.
    if (want != Want::Any && s->kind == SymbolKind::Using && s->target() && s->target()->scope &&
        s->target()->scope->kind == Scope::Namespace)
      for (Symbol *e = s->target()->scope->find(s->target()->name); e; e = e->prev)
        if (!e->is_hidden && e->order <= s->order && fits(*e, want))
          return e;
    s = s->prev;
  }
  if (!s || want != Want::Any || !s->prev)
    return s;
  // struct D : B { int b(int); using B::b; };  the function also hides a class that the using-declaration names.
  auto is_tag = [](const Symbol &t) { return t.kind == SymbolKind::Class || t.kind == SymbolKind::Enum; };
  if (const Symbol *const target = targetOf(s); !target || !is_tag(*target))
    return s;
  for (Symbol *e = s->prev; e; e = e->prev)
    if (const Symbol *const t = targetOf(e); !e->is_hidden && t && !is_tag(*t) && t->kind != SymbolKind::Typedef &&
                                             (t->kind != SymbolKind::Template || declaresFunction(*t)))
      return e;
  return s;
}

// Without later ones than the declaration that is read, which may have waited.
Symbol *Parser::newestIn(const Scope &s, const Identifier *id) const {
  Symbol *newest = s.find(id);
  while (newest && newest->order > u.num_orders)
    newest = newest->prev;
  return newest;
}

void Parser::findInNamespace(Scope &s, const Identifier *id, Want want, SmallVectorImpl<Symbol *> &found,
                             SmallVectorImpl<Scope *> &visited, Within within) {
  auto has = [](const SmallVectorImpl<Scope *> &scopes, const Scope *s) {
    return std::ranges::find(scopes, s) != scopes.end();
  };
  if (has(visited, &s))
    return;
  if (s.nominated().empty()) {
    visited.push_back(&s);
    if (Symbol *symbol = visible(newestIn(s, id), want))
      found.push_back(symbol);
    return;
  }
  const size_t num_found = found.size();
  // For a qualified name, `visited` only has the namespaces of using-directives: an inline namespace that two of them
  // enclose has the name for both.
  SmallVector<Scope *> own;
  SmallVectorImpl<Scope *> &searched = within == Within::Qualified ? own : visited;
  const size_t first = searched.size();
  searched.push_back(&s);
  if (within == Within::Qualified)
    visited.push_back(&s);
  for (size_t i = first; i != searched.size(); ++i) {
    if (Symbol *symbol = visible(newestIn(*searched[i], id), want))
      found.push_back(symbol);
    for (const Nominated &n : searched[i]->nominated())
      if (!n.order && (within == Within::Unnamed || n.scope->is_inline) && !has(searched, n.scope))
        searched.push_back(n.scope);
  }
  if (within != Within::Qualified || found.size() != num_found)
    return;
  // Neither it nor its inline namespaces have the name. An unnamed namespace is like one of a using-directive.
  for (const Scope *in : own)
    for (const Nominated &n : in->nominated())
      if (n.order ? n.order <= u.num_orders : !n.scope->is_inline)
        findInNamespace(*n.scope, id, want, found, visited, Within::Qualified);
}

// One symbol for what several scopes have.
Parser::Found Parser::join(std::span<Symbol *const> found) {
  if (found.empty())
    return {};
  if (found.size() == 1)
    return {found[0]};
  SmallVector<Symbol *> own;
  for (Symbol *s : found) {
    const Symbol *target = targetOf(s);
    // namespace N { using A::f; void f(int); } has more functions than A, although the newest is the same.
    if (std::none_of(own.begin(), own.end(), [&](Symbol *o) { return o == s || (targetOf(o) == target && !s->prev); }))
      own.push_back(s);
  }
  auto is_function = [](Symbol *s) {
    s = targetOf(s);
    return s->kind == SymbolKind::Function || s->kind == SymbolKind::Set || s->kind == SymbolKind::Using ||
           (s->kind == SymbolKind::Template && as<TemplateTree>(s->tree)->pattern &&
            as<TemplateTree>(s->tree)->pattern->kind == DeclTreeKind::Function);
  };
  if (own.size() == 1 || !std::all_of(own.begin(), own.end(), is_function))
    return {.symbol = own[0], .is_ambiguous = own.size() > 1 && isAmbiguous(own)};
  Symbol *s = u.arena.create<Symbol>();
  s->kind = SymbolKind::Set, s->name = own[0]->name, s->order = u.num_orders;
  s->ownRare(u.arena).set = u.arena.copy(std::span<Symbol *const>(own));
  for (const Symbol *e : own)
    s->is_templated |= e->is_templated, s->depth = std::max(s->depth, e->depth);
  return {s};
}

// "using Base<T>::X;" of a template, where `c` is an instance of it: X can be a template there.
Symbol *Parser::importIn(Class &c, Symbol *s) {
  if (s->kind != SymbolKind::Using || s->target() || !s->tree || as<UsingTree>(s->tree)->is_expansion)
    return s;
  Errors errors(u);
  Scratch scratch;
  Cx cx;
  cx.state = &scratch.state, cx.errors = &errors, cx.base = &tokens[s->tree->base], cx.ignores_access = true;
  cx.env = c.inner;
  const NameTree &name = *as<UsingTree>(s->tree)->target;
  QualType scope_type;
  Class *const of = u.lookup.scopeType(cx, name, scope_type) && scope_type ? u.type_trees.classOf(scope_type) : nullptr;
  const Found target = of && of != &c ? findInClass(*of, name.id, Want::Any) : Found();
  if (!target || !namesTemplate(target, /*only_types=*/false))
    return s;
  auto *known = u.arena.create<Symbol>(*s);
  Symbol::Rare &rare = known->ownRare(u.arena);
  if (target.symbol->prev && !namesType(target))
    rare.target = target, rare.target_class = target.in;
  else
    rare.target = targetOf(target), rare.target_class = classOfTarget(target, target.in);
  return known;
}

void Parser::Found::add(const Found &s) {
  in_two_bases |= s.in_two_bases || (symbol && s.symbol && s.symbol != symbol);
  if (!symbol)
    symbol = s.symbol, in = s.in, may_be_in_base |= s.may_be_in_base;
}

Parser::Found Parser::findInClass(Class &c, const Identifier *id, Want want) {
  if (!u.templates.chooseDefinition(c))
    return {};
  if (Symbol *const s = want == Want::Any ? u.findEnumerator(c, id) : nullptr)
    return {s, &c};
  const ClassTree *tree = c.tree ? c.tree->definition : nullptr;
  if (tree && tree->inner)
    if (Symbol *s = visible(newestIn(*tree->inner, id), want))
      return {importIn(c, s), &c};
  // Each class has an operator=, which hides those of its bases.
  if (id == id_assign)
    return {};
  Found found;
  if (u.decls.completeBases(c))
    for (const BaseClass &b : c.bases)
      found.add(findInClass(as<Class>(*b.record), id, want));
  return found;
}

static bool isAround(const ClassTree &outer, const ClassTree &c) {
  for (const Scope *s = c.scope; s; s = s->parent) {
    const Scope *const in = s->real() ? s->real() : s;
    if (in->kind == Scope::Class && (in->owner == &outer || as<ClassTree>(in->owner)->definition == outer.definition))
      return true;
  }
  return false;
}

// In a class that a template around the parser declares, or that is not complete yet. Another member of the template
// depends on parameters, too, but nothing shows that with `with_members`.
Parser::Found Parser::findInTree(ClassTree &c, const Identifier *id, Want want, bool with_members) {
  if (!c.definition)
    u.readDefinitions(&c);
  ClassTree *tree = c.definition ? c.definition : &c;
  if (!tree->inner)
    return {};
  if (Symbol *s = visible(newestIn(*tree->inner, id), want))
    return {s};
  if (tree->is_searched || id == id_assign)
    return {};
  const Restore<bool> searched(tree->is_searched, true);
  Found found;
  for (const BaseTree &b : tree->bases) {
    if (!b.type)
      continue;
    const ScopeRef r = scopeOf(*b.type, tree->base);
    if (r.kind == ScopeRef::Instance)
      found.add(findInClass(*r.cls, id, want));
    else if (r.kind == ScopeRef::Tree && (with_members || !r.tree->is_templated || isAround(*r.tree, *tree)))
      found.add(findInTree(*r.tree, id, want, with_members));
    else
      found.add({.may_be_in_base = true});
  }
  return found;
}

Symbol *Parser::createSymbolOf(const Scope &s, const Identifier *id) {
  for (ParamTree *p : waitingParams(*as<FunctionTree>(s.owner)))
    if (p->name == id && id && !p->symbol)
      return createSymbol(*p), p->symbol;
  return nullptr;
}

// In the template parameters of the declaration that entered the scope `s`. They hide the names of the namespaces that
// were entered with it.
Symbol *Parser::findInLists(const Scope &s, const Identifier *id, Want want) {
  if (s.real())
    for (Scope *p = s.parent; p && (p->kind != Scope::Namespace || p->real()); p = p->parent)
      if (Symbol *own = p->kind == Scope::TemplateParams ? visible(p->find(id), want) : nullptr)
        return own;
  return nullptr;
}

// Of a name without a scope.
Parser::Found Parser::lookup(const Identifier *id, Want want) {
  if (!lang.isCXX()) {
    for (const Scope *s = scope; s; s = s->parent) {
      Symbol *found = s->kind == Scope::Class ? nullptr : s->find(id);
      if (!found && s->has_waiting_params)
        found = createSymbolOf(*s, id);
      // Tags have names of their own, so that nothing but itself can hide a declaration.
      if (found && (found = want == Want::Any && !found->is_hidden ? found : visible(found, want)))
        return {found};
    }
    return {};
  }
  ClassTree *local_class = nullptr;
  // Using-directives seen so far; what they name shows in the innermost namespace around both.
  SmallVector<Scope *> nominated;
  for (Scope *here = scope; here; here = here->parent) {
    Scope *const s = here->real() ? here->real() : here;
    switch (s->kind) {
    case Scope::Class: {
      if (!lang.isCXX())
        break;
      auto &c = *as<ClassTree>(s->owner);
      // The parameters of a member template that is defined outside of its class hide the members.
      if (Symbol *own = findInLists(*here, id, want); own && own->depth >= c.depth)
        return {own, nullptr, local_class};
      // Only the analysis knows the implicit members. Each class has an operator=, which hides those around.
      if (const Scope *const own = c.definition ? c.definition->inner : c.inner; own && !c.is_lambda) {
        if (id == id_assign)
          return {visible(newestIn(*own, id), want), nullptr, &c};
        // A defaulted operator<=>, also one that is hidden here, declares an operator==.
        if (id == id_equal && !local_class && findInTree(c, id_spaceship, Want::Any))
          local_class = &c;
      }
      // Nothing names the operator of a lambda.
      Found found = c.is_lambda ? Found() : findInTree(c, id, want);
      found.local_class = local_class;
      if (found.may_be_in_base && here->instance())
        if (const Found known = findInClass(*here->instance(), id, want))
          return {known.symbol, known.in, local_class};
      // template <> int A<int>::f() { typedef B<Type>::type C; } knows A<int>::Type.
      if (found && !found.in && here->instance())
        if (const Found known = findInClass(*here->instance(), id, want))
          found.symbol = known.symbol, found.in = known.in;
      if (found) {
        if (found.in_two_bases)
          chooseBase({ScopeRef::Tree, nullptr, &c}, id, want, found);
        return found;
      }
      if (found.may_be_in_base && !c.is_templated && !local_class)
        local_class = &c;
      break;
    }
    case Scope::Namespace: {
      if (Symbol *own = findInLists(*here, id, want))
        return {own, nullptr, local_class};
      SmallVector<Symbol *> found;
      SmallVector<Scope *> visited;
      findInNamespace(*s, id, want, found, visited, Within::Unnamed);
      // Also in its unnamed and inline namespaces.
      auto add_nominated = [&](auto &self, const Scope &in) -> void {
        for (const Nominated &n : in.nominated())
          if (!n.order)
            self(self, *n.scope);
          else if (n.order <= u.num_orders && std::ranges::find(nominated, n.scope) == nominated.end())
            nominated.push_back(n.scope);
      };
      add_nominated(add_nominated, *s);
      auto encloses = [&](const Scope *inner) {
        while (inner && inner != s)
          inner = inner->parent;
        return inner == s;
      };
      for (size_t i = 0; i != nominated.size(); ++i) {
        Scope &other = *nominated[i];
        add_nominated(add_nominated, other);
        if (encloses(&other))
          findInNamespace(other, id, want, found, visited, Within::Unnamed);
      }
      if (Found joined = join(found)) {
        joined.local_class = local_class;
        return joined;
      }
      break;
    }
    default:
      Symbol *found = s->find(id);
      if (!found && s->has_waiting_params)
        found = createSymbolOf(*s, id);
      if (found && (found = visible(found, want)))
        return {found, nullptr, local_class};
      for (const Nominated &n : s->nominated())
        nominated.push_back(n.scope);
    }
  }
  return {nullptr, nullptr, local_class};
}

const Parser::Found &Parser::lookupWord(const Token *word) {
  FoundWord &f = found_word;
  if (f.word != word || f.scope != scope || f.own_lists != own_lists || f.order != u.num_orders) {
    f.found = lookup(word->ident, Want::Any);
    f.word = word, f.scope = scope, f.own_lists = own_lists, f.order = u.num_orders;
  }
  return f.found;
}

Parser::Found Parser::lookupIn(const ScopeRef &r, const Identifier *id, Want want) {
  switch (r.kind) {
  case ScopeRef::Namespace: {
    SmallVector<Symbol *> found;
    SmallVector<Scope *> visited;
    findInNamespace(*r.space, id, want, found, visited, Within::Qualified);
    return join(found);
  }
  case ScopeRef::Tree:
  case ScopeRef::Instance: {
    Found found = r.kind == ScopeRef::Tree ? findInTree(*r.tree, id, want) : findInClass(*r.cls, id, want);
    if (found.in_two_bases)
      chooseBase(r, id, want, found);
    return found;
  }
  case ScopeRef::Enum: {
    EnumTree *e = r.enumeration->definition ? r.enumeration->definition : r.enumeration;
    return {e->inner ? visible(e->inner->find(id), want) : nullptr, r.cls};
  }
  default:
    return {};
  }
}

bool Parser::namesTemplate(Symbol *s, bool only_types) {
  for (Symbol *e = s; e; e = e->prev) {
    const Symbol *target = targetOf(e);
    if (target->kind == SymbolKind::TemplateParam)
      return true;
    if (target->kind == SymbolKind::Class)
      return target->is_injected && as<ClassTree>(target->tree)->tmpl;
    if (target->kind == SymbolKind::Template) {
      const DeclTree *pattern = as<TemplateTree>(target->tree)->pattern;
      if (!only_types || (pattern && (pattern->kind == DeclTreeKind::Class || pattern->kind == DeclTreeKind::Typedef)))
        return true;
    }
    if (target->kind == SymbolKind::Set)
      return std::any_of(target->set().begin(), target->set().end(),
                         [&](Symbol *x) { return namesTemplate(x, only_types); });
    // A using-declaration can add functions to those in front of it.
    if (target != e && target->kind == SymbolKind::Function)
      for (const Symbol *f = target; f; f = f->prev)
        if (f->kind == SymbolKind::Template && !only_types)
          return true;
    if (target->kind != SymbolKind::Function && target->kind != SymbolKind::Template && e->kind != SymbolKind::Using)
      return false;
  }
  return false;
}

bool Parser::namesType(Symbol *s) {
  if (!lang.isCXX())
    return s && (s->kind == SymbolKind::Typedef || s->kind == SymbolKind::Class || s->kind == SymbolKind::Enum);
  const Symbol *target = targetOf(s);
  if (!target)
    return false;
  switch (target->kind) {
  case SymbolKind::Class:
  case SymbolKind::Enum:
  case SymbolKind::Typedef:
  case SymbolKind::TypeParam:
    return true;
  case SymbolKind::Using:
    return as<UsingTree>(target->tree)->is_typename;
  default:
    return namesTemplate(s, /*only_types=*/true);
  }
}

// Whether the value of a local variable is the same in all instances: static const bool b = true;
static bool isKnownConstant(const Symbol &s) {
  if (!s.is_local || s.kind != SymbolKind::Variable || !s.tree || s.tree->kind != DeclTreeKind::Variable)
    return false;
  const VariableTree &v = *as<VariableTree>(s.tree);
  return v.init.size() == 1 && !v.init[0]->mask && !v.type->mask &&
         ((v.type->quals & QualType::Const) || (v.specifiers && v.specifiers->is_constexpr));
}

// Whether the member or local typedef `s` names the same type in all instances.
static bool isKnownTypedef(const Symbol &s) {
  if (s.kind != SymbolKind::Typedef || !s.tree || s.tree->kind != DeclTreeKind::Typedef || !s.tree->attributes().empty())
    return false;
  const TypeTree *type = as<TypedefTree>(s.tree)->type;
  if (!type || (type->mask & ~UsesFrame))
    return false;
  while (type->kind == TypeTreeKind::Pointer || type->kind == TypeTreeKind::Qualified)
    type = type->element;
  return type->kind == TypeTreeKind::Builtin || type->kind == TypeTreeKind::Name;
}

// It has the same type in all instances, and its value matters for no other type.
static bool isKnownVariable(const Symbol &s) {
  if (s.is_pack || !s.tree)
    return false;
  // What is bound has the type that the initializer or the range says.
  if (s.is_local && s.tree->kind == DeclTreeKind::Binding) {
    const auto &b = *as<BindingTree>(s.tree);
    return !b.type->mask && !b.specifiers->is_constexpr &&
           (b.has_known_range || (b.init.size() == 1 && !(b.init[0]->mask & ~UsesFrame)));
  }
  if (!(s.kind == SymbolKind::Field ||
        (s.is_local && s.kind == SymbolKind::Variable &&
         (s.tree->kind == DeclTreeKind::Variable || s.tree->kind == DeclTreeKind::Param))))
    return false;
  const auto &v = *as<ValueTree>(s.tree);
  // Only a variable can be a constant.
  const bool is_param = s.tree->kind == DeclTreeKind::Param, is_field = s.kind == SymbolKind::Field;
  if (!v.type || v.type->mask ||
      (!is_field && ((v.type->quals & QualType::Const) || (v.specifiers && v.specifiers->is_constexpr))))
    return false;
  const TypeTree *type = v.type;
  if (type->kind == TypeTreeKind::Qualified && !is_param && !is_field)
    return false;
  // Another reference can be constant.
  const bool is_reference = type->kind == TypeTreeKind::LValueReference || type->kind == TypeTreeKind::RValueReference;
  if (is_reference &&
      (is_param || is_field || v.is_known_element || (v.init.size() == 1 && !(v.init[0]->mask & ~UsesFrame))))
    type = type->element;
  // The mask of the type has those of the class, the parameters and the bound.
  while (type->kind == TypeTreeKind::Pointer || type->kind == TypeTreeKind::Qualified ||
         type->kind == TypeTreeKind::MemberPointer || (type->kind == TypeTreeKind::Function && type->element) ||
         (type->kind == TypeTreeKind::Array && type->value))
    type = type->element;
  // auto has the type of an initializer that depends on no parameter.
  if (type->kind == TypeTreeKind::Auto)
    return type->builtin == TypeKind::Auto &&
           (v.is_known_element || (v.init.size() == 1 && !(v.init[0]->mask & ~UsesFrame)));
  return type->kind == TypeTreeKind::Builtin || type->kind == TypeTreeKind::Name;
}

// Whether a function of the class that has the member is being read.
bool Parser::isInBody(const Symbol &member) const {
  bool has_block = false;
  for (const Scope *c = scope; c && c->kind != Scope::Namespace; c = c->parent) {
    has_block |= c->kind == Scope::Block;
    if ((c->real() ? c->real() : c) == member.scope)
      return has_block;
  }
  return false;
}

// What `this` depends on, if the name of a member of another class can need it: that of a base.
DepthMask Parser::maskOfThis(const Symbol *named) const {
  const Symbol *const s = named ? targetOf(const_cast<Symbol *>(named)) : nullptr;
  if (!s || !s->scope || s->scope->kind != Scope::Class || !s->tree)
    return 0;
  const DeclTree *d = s->kind == SymbolKind::Template ? as<TemplateTree>(s->tree)->pattern : s->tree;
  if (!d || (d->kind != DeclTreeKind::Field && !(d->kind == DeclTreeKind::Function && !as<FunctionTree>(d)->is_static)))
    return 0;
  DepthMask mask = 0;
  for (const Scope *c = scope; c && c->kind != Scope::Namespace; c = c->parent) {
    if (c->kind != Scope::Class)
      continue;
    const ClassTree &owner = *as<ClassTree>(c->owner);
    // The member is const in a const function, and in some instances of a lambda with a copy of *this.
    if (owner.is_lambda || (function && function->owner == &owner && function->type && function->type->function->quals))
      mask = UsesFrame;
    if (!owner.is_lambda)
      return (c->real() ? c->real() : c) == s->scope || owner.bases.empty() ? mask : mask | listsBelow(owner.depth);
  }
  return mask;
}

DepthMask Parser::maskOf(const Symbol *declared) const {
  const Symbol *s = declared;
  if (!lang.isCXX())
    return (s->is_local ? UsesFrame : 0) | (s->is_broken ? HasError : 0);
  switch (s->kind) {
  case SymbolKind::TypeParam:
  case SymbolKind::ValueParam:
  case SymbolKind::TemplateParam:
    return listAt(s->depth) | (s->is_pack ? HasPack : 0);
  case SymbolKind::Set: {
    DepthMask mask = 0;
    for (const Symbol *e : s->set())
      mask |= maskOf(e);
    return mask;
  }
  default: {
    // A block that names something of a namespace changes nothing about it.
    if (s->kind == SymbolKind::Using && s->is_local && s->target())
      return maskOf(s->target());
    DepthMask mask = (s->is_templated && !isKnownConstant(*s) && !isKnownTypedef(*s) &&
                              !(isKnownVariable(*s) && (s->is_local || isInBody(*s)))
                          ? listsBelow(s->depth)
                          : 0) |
                     (s->is_broken ? HasError : 0);
    // Function parameters need no other list than their types do.
    if (mask && s->tree && s->tree->kind == DeclTreeKind::Param)
      if (const DepthMask of_type = as<ParamTree>(s->tree)->type->mask; of_type & listsBelow(s->depth))
        mask = (mask & HasError) | (of_type & ~HasPack);
    if (s->is_local || (!mask && s->is_templated))
      mask |= UsesFrame | (s->is_pack ? HasPack : 0);
    // Members of a local class need the frame that has it, and so do those of closures.
    for (const Scope *c = s->scope; c && !(mask & UsesFrame); c = c->parent)
      if (c->kind == Scope::Class && as<ClassTree>(c->owner)->function)
        mask |= UsesFrame;
      else if (c->kind == Scope::Namespace)
        break;
    return mask;
  }
  }
}

// Null if it depends on parameters, or on more of the function around it than the types of variables.
QualType Parser::knownType(const TypeTree &type, const FunctionTree *in) {
  if (type.mask & ~UsesFrame)
    return QualType();
  Errors errors(u);
  Scratch scratch;
  Cx cx;
  cx.state = &scratch.state, cx.errors = &errors, cx.base = &tokens[base], cx.ignores_access = true;
  in = in ? in : function;
  if (type.mask && !(in && u.decls.enterOutline(cx, *in)))
    return QualType();
  const QualType known = u.type_trees.of(cx, type);
  return type.mask && errors.has_failed ? QualType() : known;
}

Entity *Parser::externalOf(Symbol &symbol) {
  Errors errors(u);
  Scratch scratch;
  Cx cx;
  cx.state = &scratch.state, cx.errors = &errors;
  Lookup::Found found;
  u.lookup.add(cx, &symbol, nullptr, found);
  // Not one of several overloads.
  Decl *const d = found.size() == 1 ? found[0] : nullptr;
  const bool is_known = d && ((d->kind == DeclKind::Function && u.decls.typed(as<Fn>(*d))) ||
                              (d->kind == DeclKind::Variable && u.decls.typed(as<Var>(*d))));
  return is_known && as<Entity>(d)->linkage != Linkage::Internal ? as<Entity>(d) : nullptr;
}

std::string_view Parser::asmName(std::string_view name) {
  // Elsewhere symbols are named without the underscore that they have in Mach-O.
  if (!u.options.target.isMacOS())
    return name;
  return name.starts_with('_') ? name.substr(1) : u.arena.save("\1" + std::string(name));
}

QualType Parser::knownType(const NameTree &name) {
  TypeTree type;
  type.kind = TypeTreeKind::Name;
  type.name = const_cast<NameTree *>(&name), type.mask = name.mask, type.extent = name.extent;
  return knownType(type);
}

Parser::ScopeRef Parser::scopeOf(QualType known) {
  ScopeRef r;
  if (known && known->isEnum())
    r.kind = ScopeRef::Enum, r.enumeration = as<EnumDecl>(known->enumeration)->tree;
  else if (Class *c = known ? u.type_trees.classOf(known) : nullptr)
    r.kind = ScopeRef::Instance, r.cls = c;
  return r;
}

// Whether the arguments of a template are its own parameters.
bool Parser::isOwnArgs(std::span<const ArgTree> args, TemplateParamTrees params, unsigned lists_in_front) {
  if (args.size() != params.size())
    return false;
  for (size_t i = 0; i != args.size(); ++i) {
    const ArgTree &a = args[i];
    const TemplateParamTree &p = *params[i];
    const NameTree *n = a.type    ? a.type->kind == TypeTreeKind::Name && !a.type->quals ? a.type->name : nullptr
                        : a.value ? a.value->kind == ExprKind::Name ? a.value->name : nullptr
                                  : a.tmpl;
    if (!n || n->isQualified() || n->has_args || !n->symbol || a.is_expansion != p.is_pack)
      return false;
    const Symbol &s = *n->symbol;
    if ((s.kind != SymbolKind::TypeParam && s.kind != SymbolKind::ValueParam && s.kind != SymbolKind::TemplateParam) ||
        s.kind != p.param_kind || s.slot != i || s.depth != p.depth + lists_in_front)
      return false;
  }
  return true;
}

// Whether they are those of the template or partial specialization itself.
bool Parser::isOwnArgs(std::span<const ArgTree> args, const TemplateTree &tmpl) {
  if (!tmpl.is_specialization)
    return isOwnArgs(args, tmpl.params);
  // Not with parameters of templates inside of it.
  auto may_be_own = [&](const ArgTree &a) {
    const DepthMask mask = a.type ? a.type->mask : a.value ? a.value->mask : a.tmpl->mask;
    return !(mask & ~listsBelow(tmpl.params[0]->depth + 1));
  };
  return !tmpl.params.empty() && args.size() == tmpl.args.size() && std::ranges::all_of(args, may_be_own) &&
         u.templates.findPartial(*tmpl.primary, nullptr, tmpl.params, tmpl.requires_clause, args) == &tmpl;
}

// The template, or the partial specialization, that a definition outside of it is a member of.
ClassTree *Parser::ownTree(Symbol &tmpl, std::span<const ArgTree> args) {
  const auto &primary = *as<TemplateTree>(tmpl.tree);
  if (!own_lists || !primary.pattern || primary.pattern->kind != DeclTreeKind::Class)
    return nullptr;
  for (const TemplateList &list : *own_lists) {
    if (list.params.empty() || list.params[0]->depth < primary.depth)
      continue;
    // template <class T> friend struct A<T>::B; in a template.
    if (const unsigned in_front = list.params[0]->depth - primary.depth) {
      if (isOwnArgs(args, primary.params, in_front))
        return as<ClassTree>(primary.pattern);
      continue;
    }
    // A partial specialization can differ from the primary template in its constraints only.
    const bool is_primary = isOwnArgs(args, primary.params);
    const TemplateTree *partial = is_primary && primary.partials.empty()
                                      ? nullptr
                                      : u.templates.findPartial(tmpl, nullptr, list.params, list.requires_clause, args);
    return partial ? as<ClassTree>(partial->pattern) : is_primary ? as<ClassTree>(primary.pattern) : nullptr;
  }
  return nullptr;
}

// The same for a member template that was specialized for the instance `in`.
ClassTree *Parser::ownTreeIn(Class &in, Symbol &tmpl, std::span<const ArgTree> args) {
  Errors errors(u);
  Cx cx;
  cx.errors = &errors, cx.base = &tokens[base];
  Decl *const d = hir::targetOf(u.lookup.entityOf(cx, tmpl, &in));
  if (!own_lists || !d || d->kind != DeclKind::Template)
    return nullptr;
  TemplateTree &tree = *as<Tmpl>(*d).tree;
  for (const TemplateList &list : *own_lists) {
    if (list.params.empty())
      continue;
    if (tree.is_member_specialization && isOwnArgs(args, tree.params))
      return as<ClassTree>(tree.pattern);
    TemplateTree *partial = u.templates.findPartial(tmpl, &in, list.params, list.requires_clause, args);
    return partial && partial->is_member_specialization ? as<ClassTree>(partial->pattern) : nullptr;
  }
  return nullptr;
}

// template <class T> using B = A<T>; The names of B are those of A.
Symbol *Parser::behindAlias(Symbol *s) {
  while (s && s->kind == SymbolKind::Template && patternOf(*s) && patternOf(*s)->kind == DeclTreeKind::Typedef) {
    // __make_integer_seq has none.
    const TypeTree *type = as<TypedefTree>(patternOf(*s))->type;
    if (!type || type->kind != TypeTreeKind::Name || !type->name->has_args || type->name->in() ||
        !isOwnArgs(type->name->args(), as<TemplateTree>(s->tree)->params))
      break;
    s = targetOf(type->name->symbol);
  }
  return s;
}

Parser::ScopeRef Parser::scopeOf(const NameTree &n) {
  ScopeRef r;
  if (n.is_global && !n.id)
    return {ScopeRef::Namespace, &u.global};
  Symbol *s = targetOf(n.symbol);
  Class *const in = classOfTarget(n.symbol, n.in());
  if (n.has_args && is_own_name)
    s = behindAlias(s);
  if (!s || (n.has_args && n.mask & HasError)) {
    r.kind = n.mask & ~UsesFrame ? ScopeRef::Dependent : ScopeRef::None;
    return r;
  }
  // Of an instance, or of an enumeration that one has.
  auto of_type = [&] { r = scopeOf(knownType(n)); };
  switch (s->kind) {
  case SymbolKind::Namespace:
    return {ScopeRef::Namespace, s->members()};
  case SymbolKind::Enum:
    if (in && !u.special_enums.empty())
      of_type();
    if (r.kind == ScopeRef::None)
      r.kind = ScopeRef::Enum, r.enumeration = as<EnumTree>(s->tree);
    r.cls = in;
    return r;
  case SymbolKind::Typedef: {
    // A member of an instance: the instance decides.
    if (in) {
      of_type();
      return r;
    }
    if (!s->tree)
      return r;
    // The name being declared can go through typedef M<T> P; of its class template. ownTree would read the arguments of
    // typedef M<int, 2> P; relative to the tokens of the wrong declaration.
    const TypeTree &type = *as<TypedefTree>(s->tree)->type;
    const Restore<bool> own(is_own_name, is_own_name && type.mask & ~UsesFrame);
    return scopeOf(type, s->tree->base);
  }
  case SymbolKind::Class:
  case SymbolKind::Template: {
    // Without arguments it is no class, outside of its definition: the analysis reports that.
    if (s->kind == SymbolKind::Template && !n.has_args)
      return r;
    ClassTree *tree = nullptr;
    if (s->kind == SymbolKind::Class) {
      tree = as<ClassTree>(s->tree);
      if (n.has_args && !(s->is_injected && tree->tmpl && isOwnArgs(n.args(), *tree->tmpl)))
        tree = s->is_injected && tree->tmpl && is_own_name ? ownTree(*tree->symbol, n.args()) : nullptr;
    } else if (n.has_args) {
      // The template itself or a partial specialization, if the parser is in its definition.
      for (const Scope *c = scope; c && !tree; c = c->parent) {
        if (c->kind != Scope::Class)
          continue;
        const TemplateTree *own = as<ClassTree>(c->owner)->tmpl;
        if (own && own->symbol == s && !own->is_specialization && isOwnArgs(n.args(), own->params))
          tree = as<ClassTree>(c->owner);
        // template <> struct A<int> { struct B {}; n::A<int>::B b; }; needs it before its end declares it.
        if (own && own->is_specialization && own->params.empty() && targetOf(own->primary) == s && !n.mask) {
          Errors errors(u);
          Cx cx;
          cx.errors = &errors, cx.base = &tokens[base];
          const Class *const self = u.lookup.classOfTree(cx, *as<ClassTree>(c->owner));
          if (const QualType named = self ? knownType(n) : QualType(); named && named->record == self)
            tree = as<ClassTree>(c->owner);
        }
      }
      if (!tree && is_own_name)
        tree = ownTree(*s, n.args());
    }
    // The tree shows best what a class has that is not complete yet; of an instance only the instance knows it.
    if (in && s->is_templated)
      tree = s->kind == SymbolKind::Template && n.has_args && is_own_name ? ownTreeIn(*in, *s, n.args()) : nullptr;
    if (tree) {
      r.kind = ScopeRef::Tree, r.tree = tree;
      return r;
    }
    if (n.mask & ~UsesFrame) {
      // template <class T> using B = A; B<T> has the names of A for each T.
      const NameTree *name = &n;
      for (const Symbol *a = s; a && a->kind == SymbolKind::Template && name->has_args && !name->in();) {
        const DeclTree *aliased = patternOf(*a);
        const TypeTree *type =
            aliased && aliased->kind == DeclTreeKind::Typedef ? as<TypedefTree>(aliased)->type : nullptr;
        if (!type)
          break;
        if (!(type->mask & ~UsesFrame))
          return scopeOf(*type, a->tree->base);
        if (type->kind != TypeTreeKind::Name)
          break;
        name = type->name, a = targetOf(name->symbol);
      }
      r.kind = ScopeRef::Dependent;
      return r;
    }
    of_type();
    if (r.kind == ScopeRef::None && n.mask) {
      const DeclTree *pattern = s->kind == SymbolKind::Template ? as<TemplateTree>(s->tree)->pattern : nullptr;
      if (pattern && pattern->kind == DeclTreeKind::Class)
        r.kind = ScopeRef::Dependent, r.tree = const_cast<ClassTree *>(as<ClassTree>(pattern));
    }
    return r;
  }
  case SymbolKind::Using:
    // using typename A<T>::type; in an instance.
    if (in)
      of_type();
    [[fallthrough]];
  case SymbolKind::TypeParam:
  case SymbolKind::TemplateParam:
    if (r.kind == ScopeRef::None)
      r.kind = ScopeRef::Dependent;
    return r;
  default:
    return r;
  }
}

Parser::ScopeRef Parser::scopeOf(const TypeTree &type, uint32_t type_base) {
  const Restore<uint32_t> own(base, type_base);
  ScopeRef r;
  switch (type.kind) {
  case TypeTreeKind::Name:
    return scopeOf(*type.name);
  // Its arguments decide.
  case TypeTreeKind::Deduced:
    return r;
  case TypeTreeKind::Qualified:
    return scopeOf(*type.element, base);
  case TypeTreeKind::Tag:
    if (type.decl->kind == DeclTreeKind::Class)
      r.kind = ScopeRef::Tree, r.tree = as<ClassTree>(type.decl);
    else
      r.kind = ScopeRef::Enum, r.enumeration = as<EnumTree>(type.decl);
    return r;
  default:
    // The declared type of a variable, whether a lambda has a copy or not.
    const FunctionTree *in = nullptr;
    if (const ExprTree *e = type.kind == TypeTreeKind::Decltype && type.mask == UsesFrame ? type.value : nullptr;
        e && e->kind == ExprKind::Name && e->name->symbol && e->name->symbol->tree) {
      const DeclTree &d = *e->name->symbol->tree;
      in = e->name->symbol->function();
      if (d.kind == DeclTreeKind::Variable || d.kind == DeclTreeKind::Param)
        if (const TypeTree *own = static_cast<const ValueTree &>(d).type)
          r = scopeOf(*own, d.base);
    }
    if (r.kind == ScopeRef::None)
      r = scopeOf(knownType(type, in));
    if (r.kind == ScopeRef::None && type.mask)
      r.kind = ScopeRef::Dependent;
    return r;
  }
}

//===----------------------------------------------------------------------===//
// Pragmas
//===----------------------------------------------------------------------===//

void Parser::pushVisibility(hir::Visibilities value, const Token *pragma) {
  open_visibility = visibilities.push({open_visibility, visibility = value, pragma});
}

static const LoopHintRule *findLoopHintRule(std::string_view name, bool is_bare) {
  using enum LoopHintRule::Flag;
  static constexpr LoopHintRule loop_hint_rules[] = {
      {"unroll", 0, Enable | Disable | Full},
      {"unroll_count", 0, Number},
      {"#pragma unroll", 0, Bare | Number},
      {"#pragma nounroll", 0, Bare | No},
      {"#pragma unroll_and_jam", 1, Bare | Number},
      {"#pragma nounroll_and_jam", 1, Bare | No},
      {"vectorize", 2, Enable | Disable | Safety},
      {"vectorize_width", 2, Width},
      {"interleave", 3, Enable | Disable | Safety},
      {"interleave_count", 3, Number},
      {"pipeline", 4, Disable},
      {"pipeline_initiation_interval", 4, Number},
      {"distribute", 5, Enable | Disable},
      {"vectorize_predicate", 6, Enable | Disable | Safety},
      {"licm", 7, Disable},
  };
  for (const LoopHintRule &rule : loop_hint_rules)
    if (bool(rule.flags & Bare) == is_bare && rule.name.substr(is_bare ? 8 : 0) == name)
      return &rule;
  return nullptr;
}

bool Parser::atLoopPragma() const {
  const std::string_view first = at(Tok::PragmaBegin) && t[1].is(Tok::Identifier) ? t[1].ident->name : "";
  const std::string_view second = !first.empty() && t[2].is(Tok::Identifier) ? t[2].ident->name : "";
  return findLoopHintRule(first, true) || (first == "clang" && second == "loop") ||
         (first == "GCC" && findLoopHintRule(second, true));
}

void Parser::parsePragma(PragmaPlace place) {
  const Token *const first = t;
  auto word = [&]() -> std::string_view { return at(Tok::Identifier) ? t->ident->name : ""; };
  auto skip_line = [&] {
    while (!at(Tok::PragmaEnd) && !at(Tok::Eof))
      next();
    accept(Tok::PragmaEnd);
  };
  if (atLoopPragma())
    return complain(first, "expected unqualified-id"), skip_line();
  next();
  const std::string_view kind = word();
  next();
  if (kind == "pack") {
    std::string_view action, name;
    std::optional<uint32_t> value;
    if (!accept(Tok::LParen))
      return skip_line();
    if (word() == "push" || word() == "pop" || word() == "show") {
      action = word();
      next();
      if (at(Tok::Comma) && peek().is(Tok::Identifier)) {
        next();
        name = word();
        next();
      }
      if (at(Tok::Comma) && peek().is(Tok::Number))
        next();
      else if (!at(Tok::RParen))
        return skip_line();
    }
    if (at(Tok::Number)) {
      value = strtoul(textOf(*t).data(), nullptr, 0);
      next();
    }
    // clang and gcc warn of a value that is no alignment and ignore the line.
    if (!at(Tok::RParen) || (value && (*value > 16 || (*value && !std::has_single_bit(*value)))))
      return skip_line();
    if (action == "push") {
      pack_stack.push_back({name, pack});
    } else if (action == "pop") {
      const auto found = std::find_if(pack_stack.rbegin(), pack_stack.rend(),
                                      [&](const auto &e) { return name.empty() || e.first == name; });
      if (found == pack_stack.rend())
        return skip_line();
      pack = found->second;
      pack_stack.erase(found.base() - 1, pack_stack.end());
    }
    if (value || action.empty())
      pack = value.value_or(0);
  } else if (kind == "GCC") {
    next();
    if (word() == "push") {
      next();
      if (!accept(Tok::LParen) || (!at(Tok::Identifier) && !at(Tok::Default) && !at(Tok::Protected)) ||
          !peek().is(Tok::RParen))
        return skip_line();
      const uint8_t value = word() == "hidden" || word() == "internal"    ? 3
                            : word() == "protected" || at(Tok::Protected) ? 4
                                                                          : 1;
      pushVisibility({value, value}, first);
    } else if (word() == "pop") {
      if (const OpenVisibility &open = visibilities[open_visibility]; open.pragma)
        open_visibility = open.outer, visibility = visibilities[open_visibility].visibility;
      else
        complain(first, "#pragma visibility pop with no matching #pragma visibility push");
    }
  } else if (kind == "weak" && !peek().is(Tok::Equal)) {
    if (at(Tok::Identifier)) {
      u.weak_names.push(t->ident);
      if (Symbol *s = lang.isCXX() ? u.global.find(t->ident) : nullptr)
        if (Entity *e = externalOf(*s))
          e->attrs.weak = true;
    }
  } else if (kind == "redefine_extname") {
    if (at(Tok::Identifier) && peek().is(Tok::Identifier)) {
      u.new_names.push({t->ident, asmName(peek().ident->name)});
      if (Symbol *s = u.global.find(t->ident))
        if (Entity *e = externalOf(*s))
          u.redefineName(*e);
    }
  } else if (kind == "clang" && word() == "attribute") {
    next();
    if (!parseAttributePragma())
      return;
  } else if (kind == "clang" && word() == "optimize") {
    next();
    const std::string_view arg = at(Tok::PragmaEnd) ? "" : spellingOf(*t);
    if (arg != "on" && arg != "off")
      complain(arg.empty() ? first : t,
               (arg.empty() ? "missing argument" : "unexpected argument '" + std::string(arg) + "'") +
                   std::string(" to '#pragma clang optimize'; expected 'on' or 'off'"));
    else if (next(); !at(Tok::PragmaEnd))
      complain(t, "unexpected extra argument '" + std::string(spellingOf(*t)) + "' to '#pragma clang optimize'");
  } else if (kind == "float_control") {
    // precise only permits or forbids optimizations that are not done, and push and pop restore that. The semantics of
    // floating-point exceptions are not implemented: float_control(except, on).
    if (accept(Tok::LParen) && word() == "except") {
      next();
      if (accept(Tok::Comma) && word() == "on")
        u.unsupported(first->loc, "#pragma float_control(except, on)");
    }
  } else if (kind == "clang" && word() == "fp") {
    // Nothing is reassociated, so reassociate(off) is obeyed, and reassociate(on) only permits it.
    for (next(); word() == "reassociate" && peek().is(Tok::LParen) && t[3].is(Tok::RParen); t += 4) {}
    if (!at(Tok::PragmaEnd))
      u.unsupported(first->loc, "#pragma clang fp " + std::string(word()));
  } else if (kind == "STDC") {
    const std::string_view name = word();
    next();
    const bool is_contract = name == "FP_CONTRACT", is_access = name == "FENV_ACCESS";
    if (is_contract || is_access) {
      if (place == PragmaPlace::Class && cls)
        complain(first, "this pragma cannot appear in " + std::string(spelling(cls->key)) + " declaration");
      else if (place != PragmaPlace::File && place != PragmaPlace::BlockStart)
        complain(first, std::string(is_contract ? "'#pragma fp_contract'" : "'#pragma STDC FENV_ACCESS'") +
                            " can only appear at file scope or at the start of a compound statement");
      else if (is_contract && word() == "OFF")
        u.client.disableContraction();
      else if (is_access && (word() == "ON" || word() == "OFF" || word() == "DEFAULT"))
        is_strict_fp = word() == "ON";
      if (is_strict_fp && function)
        function->is_strict_fp = true;
    } else if (name == "FENV_ROUND" || (word() == "ON" && name != "CX_LIMITED_RANGE")) {
      // CX_LIMITED_RANGE only allows to calculate less exactly.
      u.unsupported(first->loc, "#pragma STDC " + std::string(name));
    }
  } else if (!trial_depth) {
    u.unsupported(first->loc, "#pragma " + std::string(kind));
    return void(stop(first));
  }
  skip_line();
}

StmtTree *Parser::parseLoopPragmas() {
  using enum LoopHintRule::Flag;
  const Token *const first_pragma = t;
  std::vector<LoopHintTree> hints;
  auto word = [&] { return at(Tok::Identifier) ? t->ident->name : std::string_view{}; };
  auto scan_rparen = [](const Token *p) -> const Token * {
    for (unsigned depth = 1; !p->is(Tok::PragmaEnd) && !p->is(Tok::Eof); ++p)
      if (depth += p->is(Tok::LParen) - p->is(Tok::RParen); !depth)
        return p;
    return nullptr;
  };
  static constexpr const char *all_options =
      "expected vectorize, vectorize_width, interleave, interleave_count, unroll, unroll_count, pipeline, "
      "pipeline_initiation_interval, vectorize_predicate, or distribute";
  while (atLoopPragma()) {
    const Token *end = ++t;
    while (!end->is(Tok::PragmaEnd) && !end->is(Tok::Eof))
      ++end;
    [&] {
      if (word() == "GCC")
        next();
      const bool is_bare = word() != "clang";
      if (!is_bare) {
        const Token *p = t += 2;
        while (p->is(Tok::Identifier) && p[1].is(Tok::LParen) && (p = scan_rparen(p + 2)))
          ++p;
        if (!at(Tok::Identifier) || (p && p != t && p != end && !p->is(Tok::Identifier)))
          return at(Tok::Identifier) ? void() : void(complain(t, std::string("missing option; ") + all_options));
      }
      while (at(Tok::Identifier)) {
        const SourceLoc loc = t->loc;
        const LoopHintRule *const rule = findLoopHintRule(word(), is_bare);
        if (!rule)
          return void(complain(t, "invalid option '" + std::string(word()) + "'; " + all_options));
        next();
        if (is_bare && (t == end || (rule->flags & No)))
          return t == end ? hints.push_back({loc, rule, rule->name}) : void();
        const bool parens = accept(Tok::LParen);
        if (!is_bare && !parens)
          return void(complain(t, "expected '('"));
        const Token *const arg_end = parens ? scan_rparen(t) : end;
        if (!arg_end || (is_bare && parens && arg_end + 1 != end))
          return arg_end ? void() : void(complain(end, "expected ')'"));
        const std::string_view arg = word();
        const uint8_t bit = (arg == "enable") * Enable | (arg == "disable") * Disable | (arg == "full") * Full |
                            (arg == "assume_safety") * Safety | (arg == "fixed" || arg == "scalable") * Width;
        if (t != arg_end && (rule->flags & bit)) {
          if (t + 1 == arg_end)
            hints.push_back({loc, rule, u.arena.save(std::string(rule->name) + '(' + std::string(arg) + ')')});
        } else if (t == arg_end || !(rule->flags & (Number | Width))) {
          const char *want = rule->flags & (Number | Width) ? "an integer value"
                             : rule->flags & Safety         ? "'enable', 'assume_safety' or 'disable'"
                             : rule->flags & Full           ? "'enable', 'full' or 'disable'"
                             : rule->flags & Enable         ? "'enable' or 'disable'"
                                                            : "'disable'";
          complain(t, std::string(t == arg_end ? "missing" : "invalid") + " argument; expected " + want);
        } else {
          ExprTree *expr = (has_noted = false, parseConstant());
          expr = std::exchange(is_failed, false) ? nullptr : expr;
          failed_at = nullptr, has_noted = false, u.loud.goOn();
          if (expr && (rule->flags & Width) && t < arg_end && accept(Tok::Comma) &&
              !(t < arg_end && (word() == "fixed" || word() == "scalable") && (next(), true)))
            complain(t, "vectorize_width loop hint malformed"), expr = nullptr;
          if (expr && t == arg_end)
            checkPacks(expr), hints.push_back({loc, rule, rule->name, expr});
        }
        t = arg_end != end ? arg_end + 1 : end;
      }
    }();
    t = end + end->is(Tok::PragmaEnd), is_failed = false, failed_at = nullptr, has_noted = false, u.loud.goOn();
  }
  if (at(Tok::RBrace) || at(Tok::Eof))
    return hints.empty() ? nullptr : expected("statement");
  StmtTree *body = parseStatement();
  if (hints.empty() || !body)
    return body;
  const std::string_view last = hints.back().rule->flags & Bare ? hints.back().rule->name : "#pragma clang loop";
  if (body->kind < StmtKind::While || body->kind > StmtKind::Expansion)
    return complain(&tokens[base + body->extent.first],
                    "expected a for, while, or do-while loop to follow '" + std::string(last) + "'"),
           body;
  StmtTree *s = stmtTree(StmtKind::LoopHint, first_pragma);
  return s->hints = save(hints), s->body = body, s;
}

// #pragma clang attribute [group.]push[(attributes, apply_to = function)], [group.]pop, or only [group.](attributes,
// ...)
bool Parser::parseAttributePragma() {
  AttributeGroup group{nullptr, t};
  if (at(Tok::Identifier) && peek().is(Tok::Dot)) {
    group.name = t->ident;
    next(), next();
  }
  const auto open =
      std::ranges::find(attribute_groups.rbegin(), attribute_groups.rend(), group.name, &AttributeGroup::name);
  const bool is_push = atWord("push"), is_pop = atWord("pop");
  if (!is_push && open == attribute_groups.rend())
    return note(t, "no matching '#pragma clang attribute push'");
  if (is_push || is_pop)
    next();
  if (!is_pop && accept(Tok::LParen)) {
    std::vector<AttributeTree> &attributes = group.attributes;
    parseAttributes(attributes);
    if (is_failed || !expect(Tok::Comma))
      return false;
    if (!atWord("apply_to"))
      return expected("attribute subject set specifier 'apply_to'"), false;
    next();
    if (!expect(Tok::Equal))
      return false;
    // Only functions get it here: a variable or an enumerator that a library may lack is rare.
    auto is_availability = [](const AttributeTree &a) { return plainAttribute(a.name->name) == "availability"; };
    const Token *subject = t;
    while (!subject->is(Tok::PragmaEnd) && !subject->is(Tok::Eof) && textOf(*subject) != "function")
      ++subject;
    if (!u.options.target.isMacOS() || !subject->is(Tok::Identifier))
      std::erase_if(attributes, is_availability);
    if (!std::ranges::all_of(attributes, is_availability) && !(atWord("function") && peek().is(Tok::RParen)))
      return u.unsupported(t->loc, "#pragma clang attribute for others than functions"), stop(t), false;
    for (AttributeTree &a : attributes)
      a.base = &tokens[base], a.is_placed = true;
  }
  if (is_push)
    attribute_groups.push_back(group);
  else if (is_pop)
    attribute_groups.erase(open.base() - 1);
  else
    open->attributes.insert(open->attributes.end(), group.attributes.begin(), group.attributes.end());
  std::vector<AttributeTree> all;
  for (const AttributeGroup &g : attribute_groups)
    all.insert(all.end(), g.attributes.begin(), g.attributes.end());
  pushed_attributes = all.empty() ? 0 : u.pushed_attributes.size();
  if (!all.empty())
    u.pushed_attributes.push(save(all));
  return true;
}

// What the declaration says itself wins, so it is behind the pushed ones.
void Parser::saveAttributes(FunctionTree &f, std::span<const AttributeTree> own) {
  const AttributeTrees pushed = u.pushed_attributes[pushed_attributes];
  if (pushed_attributes)
    f.ownRare(arena).pushed_attributes = pushed_attributes;
  if (own.empty())
    return f.setAttributes(pushed, arena);
  std::vector<AttributeTree> all(pushed.begin(), pushed.end());
  all.insert(all.end(), own.begin(), own.end());
  f.setAttributes(save(all), arena);
}
} // namespace lamvil::front
