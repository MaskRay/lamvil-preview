//===- ParseExpressions.cpp - Expressions and lambdas ---------------------===//
#include "Front/Parser.h"

namespace lamvil::front {
// `at`: where messages point to. The mask is that of the operands.
ExprTree *Parser::exprTree(ExprKind kind, const Token *first, const Token *at, ExprTree *a, ExprTree *b, ExprTree *c) {
  ExprTree *e = hasOperands(kind) ? arena.create<OperationTree>() : arena.create<ExprTree>();
  e->kind = kind;
  if (a)
    e->a() = a;
  if (b)
    e->b() = b;
  if (c)
    e->c = c;
  for (const ExprTree *operand : {a, b, c})
    if (operand)
      e->mask |= operand->mask;
  e->extent = extent(first, at);
  if ((function || depth) && (kind == ExprKind::Unary || kind == ExprKind::Binary || kind == ExprKind::Postfix))
    noteOperator(*e, at);
  return e;
}

static bool isPlaceholder(const TypeTree *type) {
  while (type->element)
    type = type->element;
  return type->kind == TypeTreeKind::Auto || type->kind == TypeTreeKind::Deduced;
}

// Whether it is the same in all instances and what is written says it all.
static bool isKnownType(const TypeTree *type) { return type && !type->mask && !isPlaceholder(type); }

bool Parser::hasKnownType(const ValueTree &v) const {
  if (!v.type || v.type->mask)
    return false;
  // The initializer completes both. A parameter is a pointer.
  const bool has_no_bound = v.type->kind == TypeTreeKind::Array && !v.type->value && v.kind != DeclTreeKind::Param;
  if (!has_no_bound && !isPlaceholder(v.type))
    return true;
  // Asked once: the initializers can name other such variables.
  if (!v.is_type_examined) {
    v.is_type_examined = true;
    v.has_known_type =
        !v.init.empty() && std::ranges::all_of(v.init, [&](const ExprTree *e) { return hasKnownType(*e); });
  }
  return v.has_known_type;
}

// [temp.dep.expr]: whether its type is the same in all instances, for the operands that are easy to tell.
bool Parser::hasKnownType(const ExprTree &e) const {
  if (!e.mask)
    return true;
  auto is_known = [&](const ExprTree *operand) { return !operand || hasKnownType(*operand); };
  switch (e.kind) {
  case ExprKind::Name: {
    const Symbol *const s = e.name->symbol;
    if (!s || !s->tree || s->is_pack)
      return false;
    if (s->tree->kind == DeclTreeKind::TemplateParam)
      return s->kind == SymbolKind::ValueParam && isKnownType(as<TemplateParamTree>(s->tree)->type);
    return (s->kind == SymbolKind::Variable || s->kind == SymbolKind::Field) &&
           s->tree->kind != DeclTreeKind::Binding && hasKnownType(*as<ValueTree>(s->tree));
  }
  case ExprKind::Cast:
  case ExprKind::NamedCast:
  case ExprKind::Construct:
    return isKnownType(e.type);
  case ExprKind::New:
    return isKnownType(e.allocation->type);
  case ExprKind::Query:
  case ExprKind::PackSize:
  case ExprKind::Trait:
    return true;
  case ExprKind::Paren:
    return is_known(e.a());
  case ExprKind::Unary:
  case ExprKind::Postfix:
  case ExprKind::Binary:
    // noteOperator() has asked.
    return e.name && e.name->has_known_operands;
  case ExprKind::Conditional:
    return is_known(e.a()) && is_known(e.b()) && is_known(e.c);
  case ExprKind::Call:
    if (e.a()->kind == ExprKind::Name)
      return e.a()->name->has_known_operands && is_known(e.a());
    [[fallthrough]];
  case ExprKind::Subscript:
    return is_known(e.a()) && std::ranges::all_of(e.list(), is_known);
  case ExprKind::BracedList:
    return std::ranges::all_of(e.list(), is_known);
  default:
    return false;
  }
}

// Nothing has the name, whatever the arguments of templates are. In a call the types of the arguments may know it.
bool Parser::isUndeclared(const NameTree &n) {
  if (n.symbol || n.local_class() || (n.isQualified() ? n.mask : n.mask & ~UsesFrame) ||
      n.function_kind != FunctionKind::Plain || n.id->builtin || n.id->name == "__null")
    return false;
  // In A<decltype(undeclared)>::f, the class is unknown because of the error in its argument, which is reported there.
  for (const NameTree *q = n.scope(); q; q = q->scope())
    if (q->has_args && !knownType(*q))
      return false;
  return true;
}

// Whether it is a number, a pointer to characters or null in all instances, for the operands that are easy to tell. As
// an argument it finds no functions.
static bool isPlainValue(const ExprTree &e) {
  switch (e.kind) {
  case ExprKind::Number:
  case ExprKind::Character:
  case ExprKind::String:
  case ExprKind::Bool:
  case ExprKind::Nullptr:
  case ExprKind::PackSize:
    return true;
  case ExprKind::Query:
    return e.op != Tok::Typeid;
  case ExprKind::Paren:
    return isPlainValue(*e.a());
  case ExprKind::Unary:
    return e.op != Tok::Amp && e.op != Tok::Star && isPlainValue(*e.a());
  case ExprKind::Binary:
    return isPlainValue(*e.a()) && isPlainValue(*e.b());
  case ExprKind::Name: {
    const Symbol *const s = e.name->symbol;
    if (!s || !s->is_local || s->kind != SymbolKind::Variable || !s->tree ||
        (s->tree->kind != DeclTreeKind::Variable && s->tree->kind != DeclTreeKind::Param))
      return false;
    const TypeTree *const type = as<ValueTree>(s->tree)->type;
    return type && type->kind == TypeTreeKind::Builtin;
  }
  default:
    return false;
  }
}

// Where the operator is looked up, if the namespace around the function does not tell: a block can have named it, and
// what is declared behind a template is no candidate for operands that do not depend on its parameters.
void Parser::noteOperator(ExprTree &e, const Token *at) {
  const bool is_known = depth && lang.isCXX() && e.mask && hasKnownType(*e.a()) && (!e.b() || hasKnownType(*e.b()));
  // In a signature only the parser knows the namespace.
  if (!is_known && !has_local_operators && function && scope->kind != Scope::Params)
    return;
  e.name = make<NameTree>(at);
  e.name->from = scope, e.name->order = u.num_orders, e.name->has_known_operands = is_known;
}

// `first`: co_await, co_yield or co_return.
void Parser::noteCoroutine(const Token *first) {
  if (function && !function->coroutine_token)
    function->coroutine_token = uint32_t(first - tokens.begin());
}

ExprTree *Parser::awaitTree(const Token *first, ExprTree *operand) {
  if (!operand)
    return nullptr;
  if (is_unevaluated)
    return note(first, std::string("'") + spelling(first->kind) + "' cannot be used in an unevaluated context")
               ? invalidTree(first)
               : nullptr;
  noteCoroutine(first);
  ExprTree *e = exprTree(ExprKind::Await, first, first, operand);
  e->op = first->kind;
  // The promise depends on the type of the function and that of its object.
  e->mask |= UsesFrame;
  if (function && function->type)
    e->mask |= function->type->mask & ~HasPack;
  if (function && function->owner && !function->isStaticMember())
    e->mask |= listsBelow(function->owner->depth);
  e->name = make<NameTree>(first);
  e->name->from = scope, e->name->order = u.num_orders;
  return e;
}

static DepthMask maskOfList(std::span<ExprTree *const> list) {
  DepthMask mask = 0;
  for (const ExprTree *e : list)
    mask |= e->mask;
  return mask;
}

//===----------------------------------------------------------------------===//
// Binary operators
//===----------------------------------------------------------------------===//

// 0 for a token that is no binary operator here. Assignments and ?: are not among them.
unsigned Parser::precedenceOf(Tok k) const {
  switch (k) {
  case Tok::PipePipe:
    return 1;
  case Tok::AmpAmp:
    return 2;
  case Tok::Pipe:
    return 3;
  case Tok::Caret:
    return 4;
  case Tok::Amp:
    return 5;
  case Tok::EqualEqual:
  case Tok::ExclaimEqual:
    return 6;
  case Tok::Greater:
    return is_greater_end ? 0 : 7;
  case Tok::Less:
  case Tok::LessEqual:
  case Tok::GreaterEqual:
    return 7;
  case Tok::Spaceship:
    return 8;
  case Tok::GreaterGreater:
    return is_greater_end && lang.isCXX() ? 0 : 9;
  case Tok::LessLess:
    return 9;
  case Tok::Plus:
  case Tok::Minus:
    return 10;
  case Tok::Star:
  case Tok::Slash:
  case Tok::Percent:
    return 11;
  case Tok::DotStar:
  case Tok::ArrowStar:
    return 12;
  default:
    return 0;
  }
}

static bool isAssignment(Tok k) { return k == Tok::Equal || assignmentOperator(k) != NodeKind::Null; }

ExprTree *Parser::parseBinary(ExprTree *left, unsigned min_precedence) {
  while (left && !is_failed) {
    const Tok op = t->kind;
    const unsigned precedence = precedenceOf(op);
    // (x + ... + y): the caller reads the ellipsis.
    if (!precedence || precedence < min_precedence || peek().is(Tok::Ellipsis))
      break;
    const Token *const at = t, *const first = &tokens[base + left->extent.first];
    next();
    if (t == u.cursor && (precedence == precedenceOf(Tok::EqualEqual) || precedence == precedenceOf(Tok::Less)))
        [[unlikely]]
      completeExpected(assignedType(*left));
    ExprTree *right = parseCast();
    while (right && precedenceOf(t->kind) > precedence && !peek().is(Tok::Ellipsis))
      right = parseBinary(right, precedence + 1);
    if (!right)
      return nullptr;
    left = exprTree(ExprKind::Binary, first, at, left, right);
    left->op = op;
  }
  return is_failed ? nullptr : left;
}

ExprTree *Parser::parseConditional() {
  const Token *const first = t;
  ExprTree *e = parseCast();
  if (e)
    e = parseBinary(e, 1);
  if (!e || !at(Tok::Question))
    return e;
  const Token *const question = t;
  next();
  ExprTree *b = nullptr;
  if (!at(Tok::Colon)) {
    const InBrackets brackets(*this);
    if (!(b = parseExpression()))
      return nullptr;
  }
  if (!expect(Tok::Colon))
    return nullptr;
  ExprTree *c = parseAssignment();
  return c ? exprTree(ExprKind::Conditional, first, question, e, b, c) : nullptr;
}

// Whether the name or number here is a whole expression.
static bool isAlone(const Token *t) {
  if (!t->is(Tok::Identifier) && !t->is(Tok::Number))
    return false;
  const Tok next = t[1].kind;
  return next == Tok::RParen || next == Tok::Comma || next == Tok::Semi || next == Tok::RBracket;
}

ExprTree *Parser::parseAssignment() {
  const Token *const first = t;
  if (isAlone(t)) {
    ExprTree *e = parsePrimary();
    assert(!e || is_failed || t == first + 1);
    return is_failed ? parsePostfix(e) : e;
  }
  if (at(Tok::Throw)) {
    next();
    ExprTree *e = nullptr;
    if (!at(Tok::Semi) && !at(Tok::RParen) && !at(Tok::RBracket) && !at(Tok::RBrace) && !at(Tok::Colon) &&
        !at(Tok::Comma) && !(e = parseAssignment()))
      return nullptr;
    return exprTree(ExprKind::Throw, first, first, e);
  }
  if (at(Tok::CoYield)) {
    next();
    return awaitTree(first, at(Tok::LBrace) ? parseBracedList() : parseAssignment());
  }
  ExprTree *left = parseConditional();
  if (!left || !isAssignment(t->kind) || peek().is(Tok::Ellipsis))
    return left;
  const Token *const at = t;
  next();
  ExprTree *right =
      parseClause(/*is_initializer=*/false, hasCursorInClause() ? offer(assignedType(*left)) : Constructed());
  if (!right)
    return nullptr;
  ExprTree *e = exprTree(ExprKind::Binary, first, at, left, right);
  e->op = at->kind;
  return e;
}

ExprTree *Parser::parseExpression() {
  const Token *const first = t;
  ExprTree *e = parseAssignment();
  while (e && at(Tok::Comma) && !peek().is(Tok::Ellipsis)) {
    const Token *const at = t;
    next();
    ExprTree *right = parseAssignment();
    if (!right)
      return nullptr;
    e = exprTree(ExprKind::Binary, first, at, e, right);
    e->op = Tok::Comma;
  }
  return e;
}

// An assignment-expression or a list in braces, which C only has in initializers.
ExprTree *Parser::parseClause(bool is_initializer, Constructed constructed) {
  return (is_initializer ? at(Tok::LBrace) : atBracedList()) ? parseBracedList(constructed) : parseAssignment();
}

// Behind the elements. In f(a b, c), where the list ends too early, the rest becomes an element with an error: how many
// were meant is not known.
bool Parser::closeList(SmallVectorImpl<ExprTree *> &list, Tok close) {
  const bool is_complete = at(close);
  if (is_failed || !expect(close))
    return false;
  if (!is_complete && !u.cursor)
    list.push_back(invalidTree(t - 1));
  return true;
}

// Behind the opening bracket; reads the closing one. `callee`, `constructed`: see OpenCall.
bool Parser::parseList(SmallVectorImpl<ExprTree *> &out, Tok close, const ExprTree *callee, Constructed constructed) {
  const InBrackets brackets(*this);
  const OpenCall call{callee, constructed, out, t};
  const Restore<const OpenCall *> inner(open_call, u.cursor && (callee || constructed) ? &call : open_call);
  while (!is_failed && !at(close)) {
    const Token *const first = t;
    Part part(*this);
    ExprTree *e = parseClause(/*is_initializer=*/false,
                              hasCursorInClause() ? offer(parameterOf(call, out.size())) : Constructed());
    if (!e) {
      if (!part.skip(close))
        return false;
      e = invalidTree(first);
    }
    if (const Token *const dots = t; expands(e->mask))
      e = exprTree(ExprKind::Expansion, first, dots, e);
    out.push_back(e);
    if (!accept(Tok::Comma))
      break;
    if (at(close) && close == Tok::RParen)
      return expected("expression"), false;
  }
  return closeList(out, close);
}

ExprTree *Parser::parseBracedList(Constructed constructed) {
  const Token *const first = t;
  if (!expect(Tok::LBrace))
    return nullptr;
  const InBrackets brackets(*this);
  SmallVector<ExprTree *> list;
  OpenCall call{nullptr, constructed, list, t, true};
  const Restore<const OpenCall *> inner(open_call, u.cursor && constructed ? &call : open_call);
  while (!is_failed && !at(Tok::RBrace)) {
    const Token *const start = t;
    ExprTree *e = nullptr;
    const bool is_index = at(Tok::LBracket) && !isLambda();
    if (is_index || (at(Tok::Dot) && peek().is(Tok::Identifier)) || (at(Tok::Identifier) && peek().is(Tok::Colon))) {
      // The first part; those behind it are lists of their own.
      std::vector<ExprTree *> parts;
      while (at(Tok::Dot) || at(Tok::LBracket)) {
        ExprTree *part = exprTree(ExprKind::Designated, t);
        if (accept(Tok::Dot)) {
          if (!at(Tok::Identifier))
            return expected("the name of a field");
          if (t == u.cursor)
            completeDesignator(designatedBy(parts, constructed));
          part->word = t->ident;
          next();
        } else {
          next();
          part->b() = parseConstant();
          if (part->b() && accept(Tok::Ellipsis))
            part->c = parseConstant();
          if (is_failed || !expect(Tok::RBracket))
            return nullptr;
          part->mask |= part->b()->mask | (part->c ? part->c->mask : 0);
        }
        parts.push_back(part);
      }
      // GNU: { a: 1 }.
      if (parts.empty()) {
        ExprTree *part = exprTree(ExprKind::Designated, t);
        part->word = t->ident;
        part->op = Tok::Equal;
        parts.push_back(part);
        next(), next();
      } else if (accept(Tok::Equal)) {
        parts.back()->op = Tok::Equal;
      } else if (!at(Tok::LBrace) && !(is_index && parts.size() == 1)) {
        return fail(t, "expected '=' or another designator");
      }
      // .a = {b}, [0] = {b}
      const Identifier *const field = parts[0]->word;
      call.field = field;
      ExprTree *value = parseClause(/*is_initializer=*/true,
                                    hasCursorInClause() ? offer(designatedBy(parts, constructed)) : Constructed());
      call.field = nullptr;
      if (!value)
        return nullptr;
      for (size_t i = parts.size(); i--;) {
        parts[i]->a() = value;
        parts[i]->mask |= value->mask;
        parts[i]->extent = extent(start);
        value = parts[i];
      }
      e = value;
    } else {
      e = parseClause(/*is_initializer=*/true,
                      hasCursorInClause() ? offer(parameterOf(call, list.size())) : Constructed());
    }
    if (!e)
      return nullptr;
    if (const Token *const dots = t; expands(e->mask))
      e = exprTree(ExprKind::Expansion, start, dots, e);
    list.push_back(e);
    if (!accept(Tok::Comma))
      break;
  }
  if (!closeList(list, Tok::RBrace))
    return nullptr;
  ExprTree *e = exprTree(ExprKind::BracedList, first);
  e->setList(save(list));
  e->mask = maskOfList(list);
  return e;
}

//===----------------------------------------------------------------------===//
// Casts and unary operators
//===----------------------------------------------------------------------===//

// Whether the parentheses at t have a type.
bool Parser::isCast() {
  Trial trial(*this);
  next();
  return parseTypeInParens();
}

// The type between "(" and ")", or null if an expression is there.
TypeTree *Parser::parseTypeInParens() {
  const InBrackets brackets(*this);
  return parseTypeBefore({Tok::RParen});
}

ExprTree *Parser::parseCast() {
  if (!at(Tok::LParen))
    return parseUnary();
  const Token *const first = t;
  // "(T())" and "(T(x))" in parentheses can also be values: only what follows tells.
  if (after(t - 0)[-2].is(Tok::RParen)) {
    const Token *follows = after(t);
    // (T())++ if nothing follows that has a value.
    if (follows->is(Tok::LParen) && follows[1].is(Tok::RParen))
      return parseUnary();
    while (follows->is(Tok::PlusPlus) || follows->is(Tok::MinusMinus))
      ++follows;
    switch (follows->kind) {
    case Tok::RParen:
    case Tok::RBracket:
    case Tok::RBrace:
    case Tok::Semi:
    case Tok::Comma:
    case Tok::Colon:
    case Tok::Question:
    case Tok::Dot:
    case Tok::Arrow:
    case Tok::DotStar:
    case Tok::ArrowStar:
    case Tok::EqualEqual:
    case Tok::ExclaimEqual:
    case Tok::Less:
    case Tok::Greater:
    case Tok::LessEqual:
    case Tok::GreaterEqual:
    case Tok::Spaceship:
    case Tok::PipePipe:
    case Tok::Pipe:
    case Tok::Slash:
    case Tok::Percent:
    case Tok::Caret:
    case Tok::LessLess:
    case Tok::GreaterGreater:
    case Tok::LBracket:
    case Tok::Ellipsis:
    case Tok::Eof:
      return parseUnary();
    default:
      if (isAssignment(follows->kind))
        return parseUnary();
      break;
    }
  }
  next();
  TypeTree *const type = parseTypeInParens();
  if (!type && !is_failed)
    return t = first, parseUnary();
  if (!type || !expect(Tok::RParen))
    return nullptr;
  if (at(Tok::LBrace)) {
    ExprTree *list = parseBracedList({type, base});
    if (!list)
      return nullptr;
    ExprTree *e = exprTree(ExprKind::CompoundLiteral, first, first, list);
    e->type = type, e->mask |= type->mask;
    return parsePostfix(e);
  }
  ExprTree *a = parseCast();
  if (!a)
    return nullptr;
  ExprTree *e = exprTree(ExprKind::Cast, first, first, a);
  e->type = type, e->mask |= type->mask;
  return e;
}

ExprTree *Parser::parseUnary() {
  const Token *const first = t;
  switch (t->kind) {
  case Tok::Amp:
  case Tok::Star:
  case Tok::Plus:
  case Tok::Minus:
  case Tok::Tilde:
  case Tok::Exclaim:
  case Tok::Real:
  case Tok::Imag:
  case Tok::PlusPlus:
  case Tok::MinusMinus: {
    next();
    ExprTree *a = parseCast();
    if (!a)
      return nullptr;
    if (a->mask & ~UsesFrame && (first->is(Tok::Minus) || first->is(Tok::Tilde)))
      checkNoPointer(*a, first);
    // &A::member is a pointer to a member also where A::member could be this->A::member.
    if (NameTree *const n = a->kind == ExprKind::Name ? a->name : nullptr; n && first->is(Tok::Amp) && n->scope() &&
                                                                           !(n->scope()->mask & ~UsesFrame) &&
                                                                           !n->has_args && maskOfThis(n->symbol))
      n->mask = a->mask = n->scope()->mask | (n->in() ? 0 : maskOf(n->symbol));
    ExprTree *e = exprTree(ExprKind::Unary, first, first, a);
    e->op = first->kind;
    return e;
  }
  case Tok::AmpAmp: {
    next();
    if (!at(Tok::Identifier) || !function)
      return expected("a label");
    Identifier *word = t->ident;
    next();
    ExprTree *e = exprTree(ExprKind::LabelAddress, first);
    e->word = word, e->mask = UsesFrame;
    return e;
  }
  case Tok::Sizeof:
  case Tok::Countof:
  case Tok::Alignof:
  case Tok::Noexcept:
    return parseQuery(t->kind);
  case Tok::Extension:
    next();
    return parseCast();
  case Tok::New:
  case Tok::Delete:
    next();
    return first->is(Tok::New) ? parseNew(first, false) : parseDelete(first, false);
  case Tok::ColonColon:
    if (peek().is(Tok::New) || peek().is(Tok::Delete)) {
      next(), next();
      return first[1].is(Tok::New) ? parseNew(first, true) : parseDelete(first, true);
    }
    break;
  case Tok::CoAwait:
    next();
    return awaitTree(first, parseCast());
  default:
    break;
  }
  ExprTree *e = parsePrimary();
  return e ? parsePostfix(e) : nullptr;
}

ExprTree *Parser::parseQuery(Tok op) {
  const Restore<bool> operand(is_unevaluated, true);
  const Token *const first = t;
  next();
  if (op == Tok::Sizeof && accept(Tok::Ellipsis)) {
    if (!expect(Tok::LParen))
      return nullptr;
    if (!at(Tok::Identifier))
      return expected("the name of a pack");
    Symbol *s = lookup(t->ident, Want::Any);
    if (!s)
      return fail(t, "'" + std::string(t->ident->name) + "' does not refer to the name of a parameter pack");
    NameTree *n = nameOf(*s, t);
    next();
    if (!expect(Tok::RParen))
      return nullptr;
    ExprTree *e = exprTree(ExprKind::PackSize, first);
    e->name = n, e->mask = n->mask & ~HasPack;
    return e;
  }
  const bool is_typeid = op == Tok::Typeid;
  const Token *const open = t;
  TypeTree *type = nullptr;
  if (op == Tok::Noexcept || is_typeid) {
    if (!expect(Tok::LParen))
      return nullptr;
  } else if (!accept(Tok::LParen) || !(type = parseTypeInParens())) {
    if (is_failed)
      return nullptr;
    t = open;
    ExprTree *a = parseUnary();
    if (!a)
      return nullptr;
    ExprTree *e = exprTree(ExprKind::Query, first, first, a);
    e->op = op;
    return e;
  }
  const InBrackets brackets(*this);
  if (is_typeid)
    type = parseTypeInParens();
  ExprTree *a = nullptr;
  if (!type && (is_failed || !(a = parseExpression())))
    return nullptr;
  if (!expect(Tok::RParen))
    return nullptr;
  if (type && at(Tok::LBrace) && !is_typeid) {
    // sizeof (T){...}
    ExprTree *list = parseBracedList();
    if (!list)
      return nullptr;
    a = exprTree(ExprKind::CompoundLiteral, first + 1, first + 1, list);
    a->type = type, a->mask |= type->mask;
    if (!(a = parsePostfix(a)))
      return nullptr;
    type = nullptr;
  }
  ExprTree *e = exprTree(ExprKind::Query, first, first, a);
  e->op = op, e->type = type;
  e->is_list = is_typeid && std::any_of(first, t, [](const Token &word) { return word.is(Tok::LBrace); });
  if (type)
    e->mask |= type->mask;
  return e;
}

ExprTree *Parser::parseNew(const Token *first, bool is_global) {
  auto *n = arena.create<Allocation>();
  n->is_global = is_global;
  const Restore<decltype(invented)> no_auto(invented, nullptr);
  DepthMask mask = 0;
  {
    const InBrackets brackets(*this);
    // "new (T(x)) U" has an argument there.
    bool is_type_in_parens = at(Tok::LParen) && isCast();
    if (is_type_in_parens) {
      const Restore<const Token *> here(t, after(t));
      is_type_in_parens = !startsType(/*is_typename_implied=*/true);
    }
    if (at(Tok::LParen) && !is_type_in_parens) {
      next();
      SmallVector<ExprTree *> placement;
      if (!parseList(placement, Tok::RParen))
        return nullptr;
      n->placement = save(placement);
      mask |= maskOfList(placement);
    }
    if (accept(Tok::LParen)) {
      n->type = parseTypeName();
      if (!n->type || !expect(Tok::RParen))
        return nullptr;
      if (at(Tok::LBracket) && !peek().is(Tok::LBracket))
        complain(t, "expression cannot be followed by a postfix '[' operator; add parentheses");
    } else {
      n->type = parseTypeName(/*is_new=*/true);
      if (!n->type)
        return nullptr;
    }
    if (at(Tok::LBracket) && !peek().is(Tok::LBracket)) {
      next();
      n->is_array = true;
      if (!at(Tok::RBracket) && !(n->count = parseExpression()))
        return nullptr;
      if (!expect(Tok::RBracket))
        return nullptr;
      if (n->count)
        mask |= n->count->mask;
      std::vector<AttributeTree> ignored;
      if (atAttribute())
        parseAttributes(ignored);
      if (at(Tok::LBracket) && !peek().is(Tok::LBracket) && !(n->type = parseArray(n->type)))
        return nullptr;
    }
  }
  mask |= n->type->mask;
  if (atBracedList()) {
    ExprTree *list = parseBracedList({n->type, base});
    if (!list)
      return nullptr;
    n->has_init = n->is_list = true;
    n->init = save(std::vector<ExprTree *>{list});
  } else if (accept(Tok::LParen)) {
    SmallVector<ExprTree *> args;
    if (!parseList(args, Tok::RParen, nullptr, {n->type, base}))
      return nullptr;
    n->has_init = true, n->init = save(args);
  }
  mask |= maskOfList(n->init);
  ExprTree *e = exprTree(ExprKind::New, first);
  e->allocation = n, e->mask = mask;
  return e;
}

ExprTree *Parser::parseDelete(const Token *first, bool is_global) {
  bool is_array = false;
  if (at(Tok::LBracket) && peek().is(Tok::RBracket)) {
    next(), next();
    is_array = true;
  }
  ExprTree *a = parseCast();
  if (!a)
    return nullptr;
  ExprTree *e = exprTree(ExprKind::Delete, first, first, a);
  e->is_array = is_array, e->is_global = is_global;
  return e;
}

//===----------------------------------------------------------------------===//
// Postfix
//===----------------------------------------------------------------------===//

ExprTree *Parser::parsePostfix(ExprTree *e) {
  while (e && !is_failed) {
    const Token *const first = &tokens[base + e->extent.first], *const at_token = t;
    switch (t->kind) {
    case Tok::LParen: {
      next();
      SmallVector<ExprTree *> args;
      if (!parseList(args, Tok::RParen, e))
        return nullptr;
      const uint32_t callee_at = e->extent.at;
      e = exprTree(ExprKind::Call, first, first, e);
      e->extent.at = callee_at;
      e->setList(save(args)), e->mask |= maskOfList(args);
      if (e->a()->kind == ExprKind::Name)
        e->a()->name->has_known_operands =
            std::ranges::all_of(e->list(), [&](const ExprTree *arg) { return hasKnownType(*arg); }) &&
            !(e->a()->mask & ~UsesFrame);
      // Nothing may ever make an instance that would say so. The types of arguments only lead to unqualified names.
      if (depth && e->a()->kind == ExprKind::Name && isUndeclared(*e->a()->name) &&
          (e->a()->name->isQualified() || e->a()->name->is_global ||
           std::ranges::all_of(e->list(), [](const ExprTree *a) { return isPlainValue(*a); }))) {
        if (!note(&tokens[base + e->a()->name->extent.at], missing(*e->a()->name)))
          return nullptr;
        e = invalidTree(first);
      }
      break;
    }
    case Tok::LBracket: {
      if (peek().is(Tok::LBracket) && after(t + 1) + 1 == after(t))
        return fail(t, "an attribute list cannot appear here");
      if (peek().is(Tok::LBracket) &&
          !complain(t, "C++11 only allows consecutive left square brackets when introducing an attribute"))
        return nullptr;
      next();
      const InBrackets brackets(*this);
      SmallVector<ExprTree *> index;
      if (lang.standard >= LangOptions::CXX23) {
        if (!parseList(index, Tok::RBracket))
          return nullptr;
      } else {
        ExprTree *i = at(Tok::LBrace) ? parseBracedList() : parseExpression();
        if (!i)
          return nullptr;
        if (expands(i->mask))
          i = exprTree(ExprKind::Expansion, at_token, at_token, i);
        index.push_back(i);
        if (!expect(Tok::RBracket))
          return nullptr;
      }
      e = exprTree(ExprKind::Subscript, first, at_token, e);
      e->setList(save(index)), e->mask |= maskOfList(index);
      break;
    }
    case Tok::Dot:
    case Tok::Arrow: {
      const bool is_arrow = at(Tok::Arrow);
      next();
      NameTree *n = parseMemberName(*e, is_arrow);
      if (!n || (is_arrow && e->kind == ExprKind::This && !checkOwnMember(*n)))
        return nullptr;
      e = exprTree(ExprKind::Member, first, first, e);
      e->extent.at = n->extent.at;
      e->op = is_arrow ? Tok::Arrow : Tok::Dot;
      e->name = n, e->mask |= n->mask;
      break;
    }
    case Tok::PlusPlus:
    case Tok::MinusMinus: {
      next();
      e = exprTree(ExprKind::Postfix, first, at_token, e);
      e->op = at_token->kind;
      break;
    }
    default:
      return e;
    }
  }
  return is_failed ? nullptr : e;
}

//===----------------------------------------------------------------------===//
// Primary
//===----------------------------------------------------------------------===//

static bool isFoldOperator(Tok k) {
  switch (k) {
  case Tok::Plus:
  case Tok::Minus:
  case Tok::Star:
  case Tok::Slash:
  case Tok::Percent:
  case Tok::Caret:
  case Tok::Amp:
  case Tok::Pipe:
  case Tok::LessLess:
  case Tok::GreaterGreater:
  case Tok::EqualEqual:
  case Tok::ExclaimEqual:
  case Tok::Less:
  case Tok::Greater:
  case Tok::LessEqual:
  case Tok::GreaterEqual:
  case Tok::AmpAmp:
  case Tok::PipePipe:
  case Tok::Comma:
  case Tok::DotStar:
  case Tok::ArrowStar:
    return true;
  default:
    return isAssignment(k);
  }
}

// At "("; null without an error if the parentheses have no fold expression.
ExprTree *Parser::parseFold(const Token *open) {
  const Token *const close = after(open) - 1;
  const Token *dots = nullptr;
  // The operands of a fold are cast-expressions, so a "<" that is open here is one of template arguments, which ">" and
  // ">>" close, as in "C<V<A<T>>...>>", and are no operators. `before` counts those in front of the previous token.
  int angles = 0, before = 0;
  for (const Token *p = open + 1; p < close && !dots; p = after(p)) {
    if (p->is(Tok::Ellipsis) &&
        (p == open + 1 ? isFoldOperator(p[1].kind)
                       : isFoldOperator(p[-1].kind) && (p + 1 == close || p[1].kind == p[-1].kind) &&
                             !(before > 0 && (p[-1].is(Tok::Greater) || p[-1].is(Tok::GreaterGreater)))))
      dots = p;
    before = angles;
    angles += p->is(Tok::Less) - p->is(Tok::Greater) - 2 * p->is(Tok::GreaterGreater);
  }
  if (!dots)
    return nullptr;
  next();
  const InBrackets brackets(*this);
  ExprTree *left = nullptr, *right = nullptr;
  Tok op;
  if (dots == open + 1) {
    op = dots[1].kind;
  } else {
    op = dots[-1].kind;
    if (!(left = parseCast()))
      return nullptr;
    if (t != dots - 1)
      return expected("a fold expression");
  }
  t = dots + 1;
  if (t != close) {
    next();
    if (!(right = parseCast()))
      return nullptr;
  }
  if (!expect(Tok::RParen))
    return nullptr;
  if (left && right && left->mask & right->mask & HasPack)
    return note(dots, "binary fold expression has unexpanded parameter packs in both operands") ? invalidTree(open)
                                                                                                : nullptr;
  const bool is_left = !left || (right && !(left->mask & HasPack));
  const DepthMask mask = (left ? left->mask : 0) | (right ? right->mask : 0);
  if (!(mask & (HasError | HasPack)))
    return note(dots, "pack expansion does not contain any unexpanded parameter packs") ? invalidTree(open) : nullptr;
  ExprTree *e =
      is_left ? exprTree(ExprKind::Fold, open, open, right, left) : exprTree(ExprKind::Fold, open, open, left, right);
  e->op = op, e->is_left = is_left, e->mask &= ~HasPack;
  return e;
}

ExprTree *Parser::invalidTree(const Token *first) {
  ExprTree *e = exprTree(ExprKind::Invalid, first);
  e->mask = HasError;
  has_noted = true;
  return e;
}

ExprTree *Parser::parseParenthesized() {
  const Token *const first = t;
  if (peek().is(Tok::LBrace)) {
    next();
    // Also the parameters of a function, unless a body is around them.
    if (!body) {
      complain(first, "statement expression not allowed at file scope");
      if (is_failed)
        return nullptr;
      t = after(first);
      return invalidTree(first);
    }
    const InBrackets brackets(*this);
    const unsigned num_errors = u.diags.num_earlier;
    // Nothing can expand it, also in a lambda.
    const Restore<uint32_t> no_lambda(lambda_order, 0);
    // What it declares is in a scope of its own, also if a Trial reads it.
    const Restore<unsigned> no_trial(trial_depth, 0);
    StmtTree *block = parseBlock();
    if (!block || !expect(Tok::RParen))
      return nullptr;
    ExprTree *e = exprTree(ExprKind::Statement, first);
    ++u.num_lasting;
    e->block = block, e->mask = listsBelow(depth) | UsesFrame | errorsSince(num_errors);
    return e;
  }
  if (lang.isCXX()) {
    ExprTree *fold = parseFold(t);
    if (fold || is_failed)
      return fold;
  }
  next();
  const InBrackets brackets(*this);
  ExprTree *a = parseExpression();
  if (!a || !expect(Tok::RParen))
    return nullptr;
  return exprTree(ExprKind::Paren, first, first, a);
}

bool Parser::isTrait(const Token *p) {
  if (!p->is(Tok::Identifier) || !p[1].is(Tok::LParen) || !p->ident->name.starts_with("__") ||
      Traits::traitNamed(p->ident->name) < 0)
    return false;
  // Old headers have functions and templates with such names.
  return p->ident->builtin || !lookup(p->ident, Want::Any);
}

ExprTree *Parser::parseTrait() {
  const Token *const first = t;
  const int trait = Traits::traitNamed(t->ident->name);
  next(), next();
  const InBrackets brackets(*this);
  std::vector<ArgTree> types;
  DepthMask mask = 0;
  const bool has_index = first->ident->name == "__array_extent";
  do {
    ArgTree a;
    if (has_index && types.size() == 1)
      a.value = parseAssignment();
    else
      a.type = parseTypeName();
    if (is_failed)
      return nullptr;
    DepthMask &own = a.type ? a.type->mask : a.value->mask;
    a.is_expansion = expands(own);
    mask |= own;
    types.push_back(a);
  } while (accept(Tok::Comma));
  if (!expect(Tok::RParen))
    return nullptr;
  ExprTree *e = exprTree(ExprKind::Trait, first);
  e->trait = trait, e->setTypes(save(types)), e->mask = mask;
  return e;
}

ExprTree *Parser::parseNamedCast() {
  const Token *const first = t;
  next();
  if (!expect(Tok::Less))
    return nullptr;
  TypeTree *type;
  {
    const Restore<bool> greater(is_greater_end, true);
    type = parseTypeName();
    if (!type || !expectGreater() || !expect(Tok::LParen))
      return nullptr;
  }
  const InBrackets brackets(*this);
  ExprTree *a = parseExpression();
  if (!a || !expect(Tok::RParen))
    return nullptr;
  ExprTree *e = exprTree(ExprKind::NamedCast, first, first, a);
  e->op = first->kind, e->type = type, e->mask |= type->mask;
  return e;
}

// T(args) and T{args}
ExprTree *Parser::parseConstruct(TypeTree *type, const Token *first) {
  SmallVector<ExprTree *> args;
  const bool is_list = atBracedList();
  if (is_list) {
    ExprTree *list = parseBracedList({type, base});
    if (!list)
      return nullptr;
    args.push_back(list);
  } else if (accept(Tok::LParen)) {
    if (!parseList(args, Tok::RParen, nullptr, {type, base}))
      return nullptr;
  } else {
    return expected("'(' for function-style cast or type construction");
  }
  ExprTree *e = exprTree(ExprKind::Construct, first);
  e->type = type, e->is_list = is_list, e->setList(save(args));
  e->mask = type->mask | maskOfList(args);
  return e;
}

ExprTree *Parser::parseBuiltin() {
  const Token *const first = t;
  const Tok op = t->kind;
  next();
  if (!expect(Tok::LParen))
    return nullptr;
  const InBrackets brackets(*this);
  ExprTree *e = nullptr;
  switch (op) {
  case Tok::BuiltinVaArg:
  case Tok::BuiltinConvertVector: {
    ExprTree *a = parseAssignment();
    if (!a || !expect(Tok::Comma))
      return nullptr;
    TypeTree *type = parseTypeName();
    if (!type)
      return nullptr;
    e = exprTree(op == Tok::BuiltinVaArg ? ExprKind::VAArg : ExprKind::BuiltinCast, first, first, a);
    e->type = type, e->mask |= type->mask;
    break;
  }
  case Tok::BuiltinBitCast: {
    // A value of type __fp16 is one of type float in every use.
    const bool is_half = atWord("__fp16") && peek().is(Tok::Comma);
    if (is_half)
      next();
    TypeTree *type = is_half ? builtinType(TypeKind::Float16, first) : parseTypeName();
    if (!type || !expect(Tok::Comma))
      return nullptr;
    ExprTree *a = parseAssignment();
    if (!a)
      return nullptr;
    e = exprTree(ExprKind::BuiltinCast, first, first, a);
    e->type = type, e->mask |= type->mask;
    if (is_half) {
      e = exprTree(ExprKind::Cast, first, first, e);
      e->type = builtinType(TypeKind::Float, first);
    }
    break;
  }
  case Tok::BuiltinOffsetof: {
    TypeTree *type = parseTypeName();
    if (!type || !expect(Tok::Comma))
      return nullptr;
    ExprTree *a = exprTree(ExprKind::Object, first);
    // Completion needs an object with a type: T()
    if (u.hasCursor(t, std::find_if(t, tokens.end(), [](const Token &p) { return p.is(Tok::RParen); })))
      a = exprTree(ExprKind::Construct, first), a->type = type;
    a->mask = type->mask;
    for (bool is_first = true; !is_failed; is_first = false) {
      const Token *const at_token = t;
      if (is_first || accept(Tok::Dot)) {
        NameTree *n = parseMemberName(*a, false);
        if (!n)
          return nullptr;
        a = exprTree(ExprKind::Member, first, at_token, a);
        a->op = Tok::Dot, a->name = n, a->mask |= n->mask;
      } else if (accept(Tok::LBracket)) {
        ExprTree *index = parseExpression();
        if (!index || !expect(Tok::RBracket))
          return nullptr;
        a = exprTree(ExprKind::Subscript, first, at_token, a);
        a->setList(save(std::vector<ExprTree *>{index})), a->mask |= index->mask;
      } else {
        break;
      }
    }
    if (is_failed)
      return nullptr;
    e = exprTree(ExprKind::Offsetof, first, first, a);
    e->type = type, e->mask |= type->mask;
    break;
  }
  case Tok::BuiltinTypesCompatible: {
    ArgTree a, b;
    a.type = parseTypeName();
    if (!a.type || !expect(Tok::Comma) || !(b.type = parseTypeName()))
      return nullptr;
    e = exprTree(ExprKind::TypesCompatible, first);
    e->setTypes(save(std::vector<ArgTree>{a, b})), e->mask = a.type->mask | b.type->mask;
    break;
  }
  case Tok::BuiltinChooseExpr: {
    ExprTree *a = parseAssignment(), *b = a && expect(Tok::Comma) ? parseAssignment() : nullptr;
    ExprTree *c = b && expect(Tok::Comma) ? parseAssignment() : nullptr;
    if (!c)
      return nullptr;
    e = exprTree(ExprKind::Choose, first, first, a, b);
    e->c = c, e->mask |= c->mask;
    break;
  }
  // (macOS 14.0, iOS 17.0, *): what does not name this system leaves it to the star.
  case Tok::BuiltinAvailable: {
    uint32_t version = 0;
    bool has_star = false, is_exact = false;
    do {
      if (accept(Tok::Star)) {
        has_star = true;
        continue;
      }
      if (!at(Tok::Identifier))
        return expected("a platform name here");
      const std::string_view name = t->ident->name;
      const bool is_macos = name == "macOS" || name == "macos" || name == "macosx" || name == "macOSX";
      const bool is_any = name == "anyAppleOS" || name == "anyappleos";
      static constexpr std::string_view others[] = {"iOS",         "ios",         "tvOS",      "tvos",
                                                    "watchOS",     "watchos",     "visionOS",  "visionos",
                                                    "macCatalyst", "maccatalyst", "DriverKit", "driverkit"};
      if (!is_macos && !is_any && !name.ends_with("ApplicationExtension") && !name.ends_with("_app_extension") &&
          std::ranges::find(others, name) == std::end(others))
        return unsupported(t, "platform '" + std::string(name) + "'");
      next();
      const uint32_t number = at(Tok::Number) ? parseMacOSVersion(textOf(*t)) : 0;
      if (!number)
        return expected("a version of the form 'major[.minor[.subminor]]'");
      next();
      if (is_macos || (is_any && !is_exact))
        version = number, is_exact = is_macos;
    } while (accept(Tok::Comma));
    if (!has_star && !note(t, "must handle potential future platforms with '*'"))
      return failSilently();
    e = exprTree(ExprKind::Available, first);
    e->version = u.options.target.isMacOS() ? version : 0;
    break;
  }
  default:
    return unsupported(first, "'" + std::string(spelling(op)) + "'");
  }
  if (!expect(Tok::RParen))
    return nullptr;
  e->op = op;
  e->extent = extent(first);
  return e;
}

ExprTree *Parser::parseGeneric() {
  const Token *const first = t;
  next();
  if (!expect(Tok::LParen))
    return nullptr;
  const InBrackets brackets(*this);
  // C2y: the type itself. T{} is an expression.
  TypeTree *const type = parseTypeBefore({Tok::Comma});
  ExprTree *a = type || is_failed ? nullptr : parseAssignment();
  if (!type && !a)
    return nullptr;
  std::vector<GenericChoice> choices;
  DepthMask mask = type ? type->mask : a->mask;
  while (accept(Tok::Comma)) {
    GenericChoice c{};
    if (!accept(Tok::Default) && !(c.type = parseTypeName()))
      return nullptr;
    if (!expect(Tok::Colon) || !(c.value = parseAssignment()))
      return nullptr;
    mask |= c.value->mask | (c.type ? c.type->mask : 0);
    choices.push_back(c);
  }
  if (!expect(Tok::RParen))
    return nullptr;
  ExprTree *e = exprTree(ExprKind::Generic, first, first, a);
  e->type = type, e->setChoices(save(choices)), e->mask = mask;
  return e;
}

// Behind "this->" in the body of a member of a class template: whether an instance can have the member.
bool Parser::checkOwnMember(const NameTree &n) {
  if (!function || trial_depth || n.isQualified() || !n.id || n.function_kind != FunctionKind::Plain)
    return true;
  const Scope *c = scope;
  while (c && c->kind != Scope::Class && c->kind != Scope::Namespace)
    c = c->parent;
  // The function of a local class is read before the end of the class.
  if (!c || c->kind != Scope::Class || !c->owner->depth || as<ClassTree>(c->owner)->is_lambda)
    return true;
  auto &owner = *as<ClassTree>(c->owner);
  if (owner.function || u.isBroken(n.id) || u.isBroken(owner.name))
    return true;
  if (const Found found = findInTree(owner, n.id, Want::Any); found || found.may_be_in_base)
    return true;
  std::string args;
  if (owner.tmpl && !owner.tmpl->is_specialization)
    for (const TemplateParamTree *p : owner.tmpl->params)
      args += (args.empty() ? "" : ", ") + std::string(p->name ? p->name->name : "") + (p->is_pack ? "..." : "");
  return note(&tokens[base + n.extent.at], "no member named '" + std::string(n.id->name) + "' in '" +
                                               std::string(owner.name ? owner.name->name : "") +
                                               (args.empty() ? "" : "<" + args + ">") + "'");
}

static bool namesConsteval(const Symbol &s) {
  if (s.kind == SymbolKind::Set)
    return std::ranges::any_of(s.set(), [](const Symbol *one) { return namesConsteval(*one); });
  if (s.kind == SymbolKind::Using)
    return s.target() && namesConsteval(*s.target());
  const DeclTree *d = s.kind == SymbolKind::Template && s.tree ? as<TemplateTree>(s.tree)->pattern : s.tree;
  if (!d || d->kind != DeclTreeKind::Function)
    return false;
  const FunctionTree &f = *as<FunctionTree>(d);
  return (f.specifiers && f.specifiers->is_consteval) || (f.definition ? f.definition : &f)->names_consteval;
}

// Most names in C are of variables and functions that are declared. Null for others, and then nothing is read.
ExprTree *Parser::parseKnownName() {
  const Token *const first = t;
  Symbol *const s = lookupWord(first);
  if (!s || (s->kind != SymbolKind::Variable && s->kind != SymbolKind::Function && s->kind != SymbolKind::Enumerator) ||
      (peek().is(Tok::LParen) && first->ident->name.starts_with("__")))
    return nullptr;
  next();
  NameTree *const n = arena.create<NameTree>();
  n->id = first->ident, n->symbol = s, n->from = scope, n->order = u.num_orders;
  n->extent = extent(first), n->mask = maskOf(s);
  ExprTree *const e = arena.create<ExprTree>();
  e->kind = ExprKind::Name, e->name = n, e->extent = n->extent, e->mask = n->mask;
  return e;
}

ExprTree *Parser::parsePrimary() {
  if (!lang.isCXX() && at(Tok::Identifier))
    if (ExprTree *const e = parseKnownName())
      return e;
  const Token *const first = t;
  auto leaf = [&](ExprKind kind) {
    next();
    return exprTree(kind, first);
  };
  auto with_suffix = [&](ExprTree *e, std::string_view suffix) {
    if (suffix.empty())
      return e;
    NameTree *n = make<NameTree>(first);
    n->id = &u.identifiers.get("operator\"\"" + std::string(suffix)), n->function_kind = FunctionKind::Literal;
    n->from = scope, n->order = u.num_orders;
    const Found found = lookup(n->id, Want::Any);
    n->symbol = found, n->setIn(found.in, arena);
    if (n->symbol)
      e->name = n, e->mask |= n->mask = maskOf(n->symbol);
    return e;
  };
  auto behind_quote = [](std::string_view text) { return text.substr(text.find_last_of("'\"") + 1); };
  switch (t->kind) {
  case Tok::Number:
    if (!lang.isCXX())
      return leaf(ExprKind::Number);
    return with_suffix(leaf(ExprKind::Number), Expressions::suffixOf(textOf(*first)));
  case Tok::Char:
    return with_suffix(leaf(ExprKind::Character), behind_quote(textOf(*first)));
  case Tok::String: {
    std::string_view suffix;
    for (; at(Tok::String); next())
      if (const std::string_view own = behind_quote(textOf(*t)); !own.empty())
        suffix = own;
    return with_suffix(exprTree(ExprKind::String, first), suffix);
  }
  case Tok::True:
  case Tok::False: {
    ExprTree *e = leaf(ExprKind::Bool);
    e->is_true = first->is(Tok::True);
    return e;
  }
  case Tok::Nullptr:
    return leaf(ExprKind::Nullptr);
  case Tok::This: {
    ExprTree *e = leaf(ExprKind::This);
    e->mask = listsBelow(depth) | (function ? UsesFrame : 0);
    return e;
  }
  case Tok::FuncName:
  case Tok::FunctionName:
  case Tok::PrettyFunction: {
    ExprTree *e = leaf(ExprKind::FunctionName);
    e->op = first->kind, e->function = body, e->mask = body ? listsBelow(body->depth) | UsesFrame : 0;
    return e;
  }
  case Tok::LParen:
    return parseParenthesized();
  case Tok::LBracket:
    if (is_greater_end && !u.since(LangOptions::CXX20)) {
      if (!complain(t, "a lambda expression cannot appear in this context"))
        return nullptr;
      return parseLambda() ? invalidTree(first) : nullptr;
    }
    return parseLambda();
  case Tok::StaticCast:
  case Tok::ConstCast:
  case Tok::ReinterpretCast:
  case Tok::DynamicCast:
    return parseNamedCast();
  case Tok::Typeid:
    return parseQuery(Tok::Typeid);
  case Tok::Requires:
    return parseRequires();
  case Tok::Generic:
    return parseGeneric();
  case Tok::BuiltinBitCast:
  case Tok::BuiltinVaArg:
  case Tok::BuiltinOffsetof:
  case Tok::BuiltinTypesCompatible:
  case Tok::BuiltinChooseExpr:
  case Tok::BuiltinConvertVector:
  case Tok::BuiltinAvailable:
    return parseBuiltin();
  case Tok::Decltype:
    if (!after(t + 1)->is(Tok::ColonColon))
      break;
    [[fallthrough]];
  case Tok::Operator:
  case Tok::ColonColon:
  case Tok::Identifier: {
    if (at(Tok::Identifier) && isTrait(t))
      return parseTrait();
    if (at(Tok::Identifier) && peek().is(Tok::LParen) && Traits::transformNamed(t->ident->name) >= 0)
      break;
    if (at(Tok::Identifier) && atDecltype()) {
      if (startsType())
        break;
      ExprTree *index = nullptr;
      NameTree *const pack = parsePackElement(index);
      if (!pack)
        return nullptr;
      ExprTree *const element = exprTree(ExprKind::Name, first, first);
      element->name = pack, element->mask = pack->mask;
      ExprTree *const e = exprTree(ExprKind::PackElement, first, first, element, index);
      e->mask = (pack->mask & ~HasPack) | index->mask;
      return e;
    }
    NameTree *n = parseName(NameUse::Expression);
    if (!n)
      return nullptr;
    if (n->symbol && n->symbol->kind == SymbolKind::Invalid)
      return invalidTree(first);
    if (n->function_kind == FunctionKind::Constructor && (at(Tok::Less) || at(Tok::LBrace))) {
      const Token *const word = &tokens[base + n->extent.at], *const end = at(Tok::Less) ? afterArgs(t) : t;
      if (!end || !word->is(Tok::Identifier) || !note(word, constructorAsType(*word->ident, end != t)))
        return failSilently();
      t = end->is(Tok::LBrace) || end->is(Tok::LParen) ? after(end) : end;
      return invalidTree(first);
    }
    if (lang.isCXX() && function && n->symbol && !function->names_consteval)
      function->names_consteval = namesConsteval(*n->symbol);
    if (n->symbol && n->function_kind == FunctionKind::Plain && namesType(n->symbol)) {
      const Symbol *s = targetOf(n->symbol);
      const bool is_deduced = !n->has_args && (s->kind == SymbolKind::Template || s->kind == SymbolKind::TemplateParam);
      TypeTree *type = typeTree(is_deduced ? TypeTreeKind::Deduced : TypeTreeKind::Name, first);
      type->name = n, type->mask = n->mask, type->extent.at = n->extent.at;
      if (!at(Tok::LParen) && !at(Tok::LBrace))
        return u.isAnyBroken({n->id}, /*is_lookup=*/false)
                   ? failSilently()
                   : fail(t, "unexpected type name " + quoted(n->id) + ": expected expression");
      return parseConstruct(type, first);
    }
    // Only the types of arguments, or the compiler, can know it.
    if (!at(Tok::LParen) && isUndeclared(*n)) {
      const Token *const word = &tokens[base + n->extent.at];
      const std::string message = !at(Tok::Identifier) ? missing(*n)
                                  : n->isQualified()   ? missingName(*n, "type")
                                                       : "unknown type name '" + std::string(n->id->name) + "'";
      if (at(Tok::Identifier) || at(Tok::Less) || at(Tok::ColonColon))
        return fail(word, message);
      return note(word, message) ? invalidTree(first) : nullptr;
    }
    n->is_member_or_missing = !at(Tok::LParen) && !n->symbol && n->local_class();
    ExprTree *e = exprTree(ExprKind::Name, first);
    e->name = n, e->mask = n->mask;
    e->extent.at = n->extent.at;
    return e;
  }
  default:
    break;
  }
  if (!lang.isCXX() || isStorageWord(t->kind) || t->isQualifier() || at(Tok::Struct) || at(Tok::Class) ||
      at(Tok::Union) || at(Tok::Enum) || at(Tok::Complex) || at(Tok::Atomic) || !startsType())
    return expected("expression");
  // auto(x) and new auto(x) are no parameters of a template.
  const Restore<decltype(invented)> no_auto(invented, nullptr);
  Specifiers s;
  if (!parseSpecifiers(s, /*is_type_only=*/true, /*may_lack_type=*/false, Typename::ByScope, /*is_single=*/true))
    return nullptr;
  return parseConstruct(s.type, first);
}

//===----------------------------------------------------------------------===//
// Constraints
//===----------------------------------------------------------------------===//

// Behind "requires" of a clause: primary expressions with && and || between them.
ExprTree *Parser::parseConstraint() {
  const Token *const first = t;
  const InBrackets brackets(*this);
  auto primary = [&]() -> ExprTree * { return parsePrimary(); };
  auto both = [&](auto &self, Tok op) -> ExprTree * {
    ExprTree *e = op == Tok::PipePipe ? self(self, Tok::AmpAmp) : primary();
    while (e && at(op)) {
      const Token *const at_token = t;
      next();
      ExprTree *right = op == Tok::PipePipe ? self(self, Tok::AmpAmp) : primary();
      if (!right)
        return nullptr;
      e = exprTree(ExprKind::Binary, first, at_token, e, right);
      e->op = op;
    }
    return e;
  };
  return both(both, Tok::PipePipe);
}

ExprTree *Parser::parseRequires() {
  const Token *const first = t;
  next();
  auto *r = arena.create<RequiresTree>();
  auto *f = arena.create<FunctionTree>();
  ++u.num_lasting;
  f->depth = depth, f->base = base, f->is_templated = depth, f->scope = scope, f->owner = cls;
  r->tree = f;
  const Restore<ParserState> outer(*this);
  is_unevaluated = true, invented = nullptr;
  // Lambdas and types in it are of the function around.
  enter(Scope::Params, f);
  f->params_scope = scope;
  DepthMask mask = 0;
  if (accept(Tok::LParen)) {
    r->has_params = true;
    FunctionTypeTree type;
    const Restore<FunctionTree *> own(function, f);
    if (!parseParams(*f, type))
      return nullptr;
    r->params = type.params;
    if (type.is_variadic)
      complain(t - 2, "varargs not allowed in requires expression");
    refuseAuto(type.params, "requires expression parameter");
    for (const ParamTree *p : type.params) {
      if (p->is_object)
        complain(&tokens[base + p->extent.first], "a requires expression cannot have an explicit object parameter");
      if (!p->init.empty())
        complain(&tokens[base + p->extent.at], "default arguments not allowed for parameters of a requires expression");
      mask |= p->type->mask;
    }
  }
  if (!expect(Tok::LBrace))
    return nullptr;
  const InBrackets brackets(*this);
  std::vector<Requirement> requirements;
  while (!is_failed && !at(Tok::RBrace)) {
    Requirement q;
    if (at(Tok::Typename) && !peek().is(Tok::LParen)) {
      // "typename T::x;", but "typename T::x(1);" is an expression.
      Trial trial(*this);
      next();
      TypeTree *type = parseTypeOfName(true);
      if (type && at(Tok::Semi) && trial.keep())
        q.kind = Requirement::Type, q.type = type, mask |= type->mask;
    }
    if (q.type) {
    } else if (at(Tok::Requires)) {
      if (peek().is(Tok::LBrace) || (peek().is(Tok::LParen) && after(t + 1)->is(Tok::LBrace))) {
        complain(t, "requires expression in requirement body; did you intend to place it in a nested requirement? (add "
                    "another 'requires' before the expression)");
        q.value = parseExpression();
      } else {
        next();
        q.kind = Requirement::Nested, q.value = parseConditional();
      }
    } else if (at(Tok::LBrace)) {
      next();
      q.kind = Requirement::Compound, q.value = parseExpression();
      if (!q.value || !expect(Tok::RBrace))
        return nullptr;
      q.is_noexcept = accept(Tok::Noexcept);
      if (accept(Tok::Arrow)) {
        q.constraint = parseConcept();
        if (!q.constraint)
          return is_failed ? nullptr : expected("concept name with optional arguments");
        mask |= q.constraint->mask;
      }
    } else {
      q.value = parseExpression();
    }
    if (is_failed)
      return nullptr;
    if (q.value)
      mask |= q.value->mask;
    if (!expect(Tok::Semi))
      return nullptr;
    requirements.push_back(q);
  }
  if (!is_failed && requirements.empty())
    complain(t, "a requires expression must contain at least one requirement");
  if (!expect(Tok::RBrace))
    return nullptr;
  r->requirements = save(requirements);
  ExprTree *e = exprTree(ExprKind::Requires, first);
  // Its parameters are its own, those of the function around are not.
  e->requirements = r, e->mask = (mask & ~UsesFrame) | (function ? UsesFrame : 0);
  return e;
}

//===----------------------------------------------------------------------===//
// Lambdas
//===----------------------------------------------------------------------===//

bool Parser::isLambda() {
  if (peek().is(Tok::LBracket) || !lang.isCXX())
    return false;
  switch (after(t)->kind) {
  case Tok::LParen:
  case Tok::LBrace:
  case Tok::Less:
  case Tok::Arrow:
  case Tok::Mutable:
  case Tok::Constexpr:
  case Tok::Consteval:
  case Tok::Noexcept:
  case Tok::Static:
  case Tok::Requires:
  case Tok::Attribute:
    return true;
  case Tok::LBracket:
    // [x] [[attribute]] {}, but not the designator [1][0] = 2.
    return after(t)[1].is(Tok::LBracket);
  default:
    return false;
  }
}

ExprTree *Parser::parseLambda() {
  const Token *const first = t;
  auto *l = arena.create<LambdaTree>();
  ++u.num_lasting;
  const Restore<ParserState> outer(*this);
  invented = nullptr, delayed = nullptr, pending_lists = nullptr, is_greater_end = false;
  // What it declares is in scopes of its own, also if a Trial reads it.
  const Restore<unsigned> no_trial(trial_depth, 0);
  const Restore<uint32_t> outer_order(lambda_order, u.num_orders);
  const Restore<bool> outer_packs(lambda_has_pack, false);
  FunctionTree *const around = function;
  DepthMask packs = 0;
  // Without those that change nothing.
  unsigned num_errors = u.diags.num_earlier;

  next();
  if ((at(Tok::Equal) || (at(Tok::Amp) && (peek().is(Tok::Comma) || peek().is(Tok::RBracket)))) && isOutside())
    complain(t, "non-local lambda expression cannot have a capture-default");
  std::vector<CaptureTree> captures;
  Scope *own_scope = nullptr;
  bool is_first = true;
  while (!is_failed && !at(Tok::RBracket)) {
    if (!is_first && !accept(Tok::Comma))
      return expected("',' or ']' in lambda capture list");
    const Token *const start = t;
    if (std::exchange(is_first, false)) {
      if (accept(Tok::Equal)) {
        l->captures_by_copy = true;
        continue;
      }
      if (at(Tok::Amp) && (peek().is(Tok::Comma) || peek().is(Tok::RBracket))) {
        next();
        l->captures_by_reference = true;
        continue;
      }
    }
    if (!l->captures_by_copy && !l->captures_by_reference &&
        (at(Tok::Equal) || (at(Tok::Amp) && (peek().is(Tok::Comma) || peek().is(Tok::RBracket)))))
      return fail(t, "capture default must be first");
    CaptureTree c;
    if (at(Tok::Star) && !peek().is(Tok::This))
      return fail(&peek(), "expected 'this' following '*' in lambda capture list");
    if (at(Tok::This) || at(Tok::Star)) {
      c.is_this = true, c.is_star_this = accept(Tok::Star);
      next();
      c.extent = extent(start);
      if (std::ranges::any_of(captures, &CaptureTree::is_this))
        complain(start, "'this' can appear only once in a capture list");
      else
        captures.push_back(c);
      continue;
    }
    // The last ellipsis that is not where it belongs.
    const Token *dots = at(Tok::Ellipsis) && peek().is(Tok::Amp) ? t++ : nullptr;
    c.by_reference = accept(Tok::Amp);
    bool is_pack = at(Tok::Ellipsis);
    if (is_pack)
      next();
    if (at(Tok::This))
      return fail(t, "'this' cannot be captured by reference");
    if (!at(Tok::Identifier))
      return expected("variable name or 'this' in lambda capture list");
    completeIfAtCursor(Wanted::Locals);
    const Token *const word = t;
    next();
    const bool has_init = at(Tok::Equal) || at(Tok::LParen) || at(Tok::LBrace);
    const bool is_repeated =
        std::ranges::any_of(captures, [&](const CaptureTree &o) { return o.id() == word->ident; }) &&
        !(has_init && word->ident->name == "_");
    if (is_repeated)
      complain(word, quoted(word->ident) + " can appear only once in a capture list");
    if (has_init) {
      auto *v = declTree<VariableTree>(start, word, word->ident);
      const Token *const at_init = t;
      if (at(Tok::LParen) && peek().is(Tok::RParen))
        return fail(&peek(), "expected expression");
      if (!parseInitializer(v->style, v->init) || !checkCaptureInit(*v, at_init))
        return nullptr;
      dots = at(Tok::Ellipsis) ? t++ : dots;
      if (dots && !note(dots, is_pack ? "multiple ellipses in pack capture"
                                      : "ellipsis in pack init-capture must appear before the name of the capture"))
        return nullptr;
      is_pack |= dots != nullptr, num_errors += dots != nullptr;
      if (!l->own) {
        l->own = arena.create<FunctionTree>();
        l->own->depth = depth, l->own->base = base;
        own_scope = enter(Scope::Block);
        scope = scope->parent;
      }
      v->specifiers = arena.create<Specifiers>();
      if (is_repeated)
        continue;
      v->type = typeTree(TypeTreeKind::Auto, word);
      v->type->builtin = TypeKind::Auto;
      if (c.by_reference)
        v->type = typeTree(TypeTreeKind::LValueReference, word, v->type);
      {
        const Restore<FunctionTree *> own(function, l->own);
        declare(SymbolKind::Variable, word->ident, v, own_scope)->is_pack = is_pack;
      }
      v->extent = extent(start, word);
      c.variable = v, c.is_expansion = is_pack;
      for (ExprTree *e : v->init)
        is_pack ? void(e->mask &= ~HasPack) : checkPacks(e, "initializer");
    } else {
      Symbol *s = lookup(word->ident, Want::Any);
      if (!s)
        return fail(word, "use of undeclared identifier '" + std::string(word->ident->name) + "'");
      if (is_repeated || !checkCapture(*l, c, *s, word)) {
        accept(Tok::Ellipsis);
        continue;
      }
      c.name = nameOf(*s, word);
      dots = is_pack && !dots ? word - 1 : dots;
      if (dots && !note(dots, at(Tok::Ellipsis) ? "multiple ellipses in pack capture"
                                                : "ellipsis in pack capture must appear after the name of the capture"))
        return nullptr;
      c.is_expansion = expands(c.name->mask) || dots, num_errors += dots != nullptr;
      packs |= c.is_expansion ? 0 : c.name->mask;
    }
    c.extent = extent(start, word);
    captures.push_back(c);
  }
  if (!expect(Tok::RBracket))
    return nullptr;
  l->captures = save(captures);

  if (own_scope)
    scope = own_scope;
  auto *record = declTree<ClassTree>(first, first, nullptr);
  record->key = Tok::Class, record->is_lambda = record->is_definition = record->is_read = true;
  record->definition = record, record->lambda = l, record->function = around;
  record->inner = enter(Scope::Class, record);
  l->record = record;
  cls = record;

  // Parameters of a template: written ones, and those of "auto".
  TemplateList list{{}, nullptr, nullptr, t};
  std::vector<TemplateParamTree *> params;
  bool is_generic = at(Tok::Less);
  if (const Token *const open = afterAttributes(t); open->is(Tok::LParen))
    for (const Token *p = open + 1; !p->is(Tok::RParen) && !p->is(Tok::Eof); p = after(p))
      is_generic |= p->is(Tok::Auto);
  if (is_generic) {
    if (at(Tok::Less)) {
      if (!parseTemplateParams(list))
        return nullptr;
      if (list.params.empty())
        complain(t - 1, "lambda template parameter list cannot be empty");
      params.assign(list.params.begin(), list.params.end());
      for (const Token *p = t + 1; at(Tok::LParen) && !p->is(Tok::RParen) && !p->is(Tok::Eof); p = after(p))
        ;
    } else {
      list.scope = enter(Scope::TemplateParams);
      ++depth;
    }
    invented = &params;
  }

  const Token *const start = t;
  auto *f = arena.create<FunctionTree>();
  auto *type = arena.create<FunctionTypeTree>();
  type->tree = f;
  f->depth = depth, f->base = base, f->is_templated = depth, f->owner = record, f->scope = scope;
  f->name = &u.identifiers.get("operator()"), f->function_kind = FunctionKind::Operator, f->op = Tok::LParen;
  f->specifiers = arena.create<Specifiers>();
  l->call = f;
  function = f;
  enter(Scope::Params, f);
  f->params_scope = scope;
  std::vector<AttributeTree> attributes;
  parseAttributes(attributes);
  if (accept(Tok::LParen)) {
    const size_t num_written = params.size();
    if (!parseParams(*f, *type))
      return nullptr;
    refuseAuto(type->params, "lambda parameter", TypeKind::DecltypeAuto);
    checkObjectIsFirst(f->params, "lambda");
    if (lang.standard < LangOptions::CXX14 && params.size() > num_written)
      complain(&tokens[base + params[num_written]->extent.first],
               "'auto' not allowed in lambda parameter before C++14");
  }
  invented = nullptr;
  if (at(Tok::Attribute))
    parseAttributes(attributes);
  parseLambdaSpecifiers(*l);
  if (!l->captures.empty())
    checkCaptureNames(*l, params);
  if (!l->is_mutable && !f->is_static && (f->params.empty() || !f->params[0]->is_object))
    type->quals = QualType::Const;
  if (is_failed || !parseNoexcept(*type))
    return nullptr;
  parseAttributes(attributes, AttributePlaces::OnChunk);
  // What follows is inside of the parameter list, as in a function declarator.
  ++num_param_lists;
  TypeTree *result;
  if (accept(Tok::Arrow)) {
    type->has_trailing_result = true;
    if (!(result = parseTypeName(/*is_new=*/false, /*place=*/"")))
      return nullptr;
  } else {
    result = typeTree(TypeTreeKind::Auto, start);
    result->builtin = TypeKind::Auto;
  }
  if (accept(Tok::Requires) && !(type->requires_clause = parseConstraint()))
    return nullptr;
  if (type->requires_clause && !depth)
    complain(&tokens[base + type->requires_clause->extent.first],
             "non-templated function cannot have a requires clause");
  checkPacks(type->requires_clause, "requires clause");
  if (is_failed)
    return nullptr;
  if (!at(Tok::LBrace))
    return expected("body of lambda expression");
  f->type = typeTree(TypeTreeKind::Function, start, result);
  f->type->function = type;
  for (const ParamTree *p : type->params)
    f->type->mask |= p->type->mask;
  checkPacks(f->type, first, "declaration type");
  saveAttributes(*f, attributes);
  f->is_definition = true, f->definition = f;
  if (!checkDefaultArguments(*f))
    return nullptr;
  if (is_generic && !params.empty()) {
    list.params = save(params);
    l->call_template = wrap(f, list, depth - 1, start);
    declare(SymbolKind::Template, f->name, l->call_template, record->inner);
    f->symbol = l->call_template->symbol;
  } else {
    declare(SymbolKind::Function, f->name, f, record->inner);
  }
  record->members = save(std::vector<DeclTree *>{l->call_template ? static_cast<DeclTree *>(l->call_template) : f});
  if (u.cursor && u.hasCursor(t, after(t)))
    initializeParams(*f);
  parseFunctionBody(*f);
  if (is_failed)
    return nullptr;
  f->extent = extent(start);
  record->extent = extent(first);
  ExprTree *e = exprTree(ExprKind::Lambda, first);
  e->lambda = l;
  if (lambda_has_pack)
    packs |= HasPack;
  e->mask = listsBelow(record->depth) | (around ? UsesFrame : 0) | errorsSince(num_errors) | (packs & HasPack);
  return e;
}
} // namespace lamvil::front
