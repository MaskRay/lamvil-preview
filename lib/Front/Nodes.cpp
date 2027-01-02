//===- Nodes.cpp - Conversions and operators ------------------------------===//
#include "Front/References.h"

namespace lamvil::front {
using Int = unsigned __int128;

BinaryOperator operatorInfo(Tok k) {
  switch (k) {
  case Tok::DotStar:
  case Tok::ArrowStar:
    return {12, NodeKind::MemberAccess};
  case Tok::Star:
    return {11, NodeKind::Mul};
  case Tok::Slash:
    return {11, NodeKind::Div};
  case Tok::Percent:
    return {11, NodeKind::Rem};
  case Tok::Plus:
    return {10, NodeKind::Add};
  case Tok::Minus:
    return {10, NodeKind::Sub};
  case Tok::LessLess:
    return {9, NodeKind::Shl};
  case Tok::GreaterGreater:
    return {9, NodeKind::Shr};
  case Tok::Spaceship:
    return {8, NodeKind::ThreeWay};
  case Tok::Less:
    return {7, NodeKind::Less};
  case Tok::Greater:
    return {7, NodeKind::Greater};
  case Tok::LessEqual:
    return {7, NodeKind::LessEqual};
  case Tok::GreaterEqual:
    return {7, NodeKind::GreaterEqual};
  case Tok::EqualEqual:
    return {6, NodeKind::Equal};
  case Tok::ExclaimEqual:
    return {6, NodeKind::NotEqual};
  case Tok::Amp:
    return {5, NodeKind::And};
  case Tok::Caret:
    return {4, NodeKind::Xor};
  case Tok::Pipe:
    return {3, NodeKind::Or};
  case Tok::AmpAmp:
    return {2, NodeKind::LogicalAnd};
  case Tok::PipePipe:
    return {1, NodeKind::LogicalOr};
  default:
    return {0, NodeKind::Null};
  }
}

NodeKind assignmentOperator(Tok k) {
  switch (k) {
  case Tok::StarEqual:
    return NodeKind::Mul;
  case Tok::SlashEqual:
    return NodeKind::Div;
  case Tok::PercentEqual:
    return NodeKind::Rem;
  case Tok::PlusEqual:
    return NodeKind::Add;
  case Tok::MinusEqual:
    return NodeKind::Sub;
  case Tok::LessLessEqual:
    return NodeKind::Shl;
  case Tok::GreaterGreaterEqual:
    return NodeKind::Shr;
  case Tok::AmpEqual:
    return NodeKind::And;
  case Tok::CaretEqual:
    return NodeKind::Xor;
  case Tok::PipeEqual:
    return NodeKind::Or;
  default:
    return NodeKind::Null;
  }
}

TypeKind Nodes::characterType(lamvil::Encoding e, bool is_c23) const {
  switch (e) {
  case lamvil::Encoding::Wide:
    return isCXX() ? TypeKind::WChar : u.options.lang.short_wchar ? TypeKind::UShort : TypeKind::Int;
  case lamvil::Encoding::UTF16:
    return isCXX() ? TypeKind::Char16 : TypeKind::UShort;
  case lamvil::Encoding::UTF32:
    return isCXX() ? TypeKind::Char32 : TypeKind::UInt;
  case lamvil::Encoding::UTF8:
    if (isCXX())
      return u.options.lang.hasChar8() ? TypeKind::Char8 : TypeKind::Char;
    return is_c23 ? TypeKind::UChar : TypeKind::Char;
  case lamvil::Encoding::None:
    break;
  }
  return TypeKind::Char;
}

//===----------------------------------------------------------------------===//
// Nodes
//===----------------------------------------------------------------------===//

NodeId Nodes::add(const Cx &cx, NodeKind kind, QualType type, SourceLoc loc, NodeId a, NodeId b, NodeId c, NodeId d) {
  if (anyBad(a, b, c, d))
    return Bad;
  Node n;
  n.kind = kind;
  n.loc = loc;
  n.type = type;
  n.a = a, n.b = b, n.c = c, n.d = d;
  return cx.body().nodes.push(n);
}

NodeId Nodes::constant(const Cx &cx, Int v, QualType type, SourceLoc loc) {
  Node n;
  n.kind = NodeKind::IntConst;
  n.loc = loc;
  n.type = type.unqualified();
  n.int_value = wrap(v, type);
  return cx.body().nodes.push(n);
}

NodeId Nodes::literal(const Cx &cx, Int v, QualType type, SourceLoc loc) {
  const NodeId n = constant(cx, v, type, loc);
  cx.node(n).flags |= Node::Literal;
  return n;
}

NodeId Nodes::floatConstant(const Cx &cx, Int bits, QualType type, SourceLoc loc) {
  Node n;
  n.kind = NodeKind::FloatConst;
  n.loc = loc;
  n.type = type.unqualified();
  n.int_value = bits;
  return cx.body().nodes.push(n);
}

NodeId Nodes::reference(const Cx &cx, const Decl *d, SourceLoc loc) {
  if (d->kind == DeclKind::Function)
    u.decls.typeOf(as<Function>(*(d = &as<Fn>(d)->entity())));
  const bool is_old_style = d->kind == DeclKind::Function && as<Function>(d)->is_old_style;
  NodeId e =
      add(cx, NodeKind::DeclRef, is_old_style ? u.types.function(d->type.element(), {}, false, false) : d->type, loc);
  cx.node(e).decl = d;
  cx.node(e).flags = Node::LValue;
  return e;
}

NodeId Nodes::memberConstant(const Cx &cx, QualType type, const Decl *d, int32_t adjustment, SourceLoc loc) {
  // The number of a virtual function comes with the complete class.
  if (d && d->kind == DeclKind::Function)
    u.decls.completeUnlessTyping(as<Class>(*as<Function>(d)->parent));
  const NodeId n = add(cx, NodeKind::MemberConstant, type, loc, NodeId::None, NodeId(adjustment));
  cx.node(n).decl = d;
  return n;
}

NodeId Nodes::stringNode(const Cx &cx, std::span<const uint8_t> bytes, QualType char_type, SourceLoc loc) {
  uint8_t char_size = sizeOf(char_type);
  uint32_t s = cx.body().strings.push({u.arena.copy(bytes), char_size});
  NodeId e = add(cx, NodeKind::String, u.types.arrayOf(char_type, bytes.size() / char_size), loc, NodeId(s));
  cx.node(e).flags = Node::LValue;
  return e;
}

bool Nodes::isCXX() const { return u.options.lang.isCXX(); }

NodeId Nodes::open(const Cx &cx, SourceLoc loc) { return opaque(cx, u.types.get(TypeKind::Dependent), loc); }

NodeId Nodes::orOpen(const Cx &cx, NodeId e, SourceLoc loc) {
  return e != Bad || !cx.errors->goOn() ? e : open(cx, loc);
}

NodeId Nodes::opaque(const Cx &cx, QualType type, SourceLoc loc) {
  return add(cx, NodeKind::Opaque, type.unqualified(), loc);
}

bool Nodes::isNullConstant(const Cx &cx, NodeId n) {
  if (n == Bad)
    return false;
  const Node &e = cx.node(n);
  if (e.type->kind == TypeKind::NullPtr)
    return true;
  if (!e.is(NodeKind::IntConst) || e.int_value)
    return false;
  if (isCXX() ? !(e.flags & Node::Literal) : bool(e.flags & Node::Folded))
    return false;
  return e.type->isInteger() || (e.type->isPointer() && e.type.element()->isVoid() && !e.type.element().quals());
}

bool Nodes::isZero(const Cx &cx, NodeId n) {
  if (n == Bad)
    return false;
  const Node &e = cx.node(n);
  if (e.is(NodeKind::FloatConst))
    return SoftFloat(formatOf(e.type)).isZero(e.int_value);
  return e.is(NodeKind::IntConst) && !e.int_value;
}

//===----------------------------------------------------------------------===//
// Conversions
//===----------------------------------------------------------------------===//

// Whether the type is complete, or an instantiation makes it so.
bool Nodes::tryComplete(QualType type) {
  QualType element = type;
  while (element->isArray() || element->kind == TypeKind::Atomic)
    element = element.element();
  if (element->isRecord())
    u.decls.complete(as<Class>(*element->record));
  // A scoped member of an instance is defined when something looks for an enumerator.
  else if (element->isEnum() && !element->enumeration->is_scoped)
    u.decls.complete(as<EnumDecl>(*element->enumeration));
  return isComplete(type) && !isTemplateName(element);
}

// The name of a class template without arguments, which only a declaration or a value can say.
bool Nodes::isTemplateName(QualType type) {
  return type->kind == TypeKind::TemplateId && type->decl && type->args.empty();
}

bool Nodes::isUndefinedTemplate(QualType element) {
  const Class *const c = element->isRecord() ? as<Class>(element->record) : nullptr;
  return c && c->instance && c->instance->from && !c->instance->is_explicit_specialization &&
         c->completed != State::InProgress;
}

bool Nodes::requireComplete(const Cx &cx, QualType type, SourceLoc loc, const char *problem) {
  const bool had_failed = cx.failed();
  if (const QualType t = elementOf(type); t->isRecord())
    u.setRequest(as<Class>(*t->record).request, loc);
  if ((tryComplete(type) && !(cx.errors->isQuiet() && u.endsLater(type))) || (type->isArray() && type->is_variable))
    return true;
  // There is a message about the class itself.
  if (!had_failed && cx.failed())
    return false;
  QualType element = type;
  while (element->isArray())
    element = element.element();
  if ((element->is_dependent && !isTemplateName(element)) ||
      (element->isRecord() && as<Class>(*element->record).completed == State::Failed))
    return cx.errors->silence(), false;
  if (isUndefinedTemplate(element))
    return cx.failTo(loc, "implicit instantiation of undefined template '" + u.print(element) + "'");
  return cx.failTo(loc, isTemplateName(element) ? "use of class template '" + std::string(element->decl->name->name) +
                                                      "' requires template arguments"
                                                : std::string(problem) + " '" + u.print(type) + "'");
}

bool Nodes::requireCompleteResult(const Cx &cx, NodeId callee, QualType result, SourceLoc loc) {
  if (tryComplete(result))
    return true;
  const Node &n = cx.node(callee);
  const Node &inner = n.is(NodeKind::Decay) ? cx.node(n.a) : n;
  const std::string name = inner.is(NodeKind::DeclRef) && inner.decl->kind == DeclKind::Function
                               ? "'" + u.operators.nameOf(*inner.decl) + "'"
                               : "function";
  return requireComplete(cx, result, loc, ("calling " + name + " with incomplete return type").c_str());
}

// `what`: that something has the type, or null.
void Nodes::failIncomplete(const Cx &cx, QualType type, SourceLoc loc, const char *what) {
  while (type->isArray())
    type = type.element();
  const Class *const c = type->isRecord() ? as<Class>(type->record) : nullptr;
  if (type->is_dependent || (c && c->completed == State::Failed))
    return cx.errors->silence();
  if (isUndefinedTemplate(type))
    cx.fail(loc, "implicit instantiation of undefined template '" + u.print(type) + "'");
  else
    cx.fail(loc, std::string(what) + " has " +
                     (type->isFunction() || u.init.containsAuto(type) ? "invalid" : "incomplete") + " type '" +
                     u.print(type) + "'");
}

NodeId Nodes::decay(const Cx &cx, NodeId array) {
  const QualType type = cx.typeOf(array);
  return add(cx, NodeKind::Decay, u.types.pointerTo(u.types.qualified(type.element(), type.quals())), cx.locOf(array),
             array);
}

NodeId Nodes::constantChoice(const Cx &cx, const Node &n) {
  if (!isCXX() || !n.is(NodeKind::Conditional) || !isIntConst(cx, n.a))
    return NodeId::None;
  const NodeId chosen = cx.node(n.a).int_value ? n.b : n.c;
  return cx.typeOf(chosen)->isVoid() ? NodeId::None : chosen;
}

NodeId Nodes::rvalue(const Cx &cx, NodeId e) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  if (!isCXX() && !n.isLValue() && !n.type->isArray() && !n.type->isFunction())
    return e;
  if (isCXX()) {
    if (n.is(NodeKind::OverloadSet))
      return rvalue(cx, u.operators.resolveName(cx, e));
    // The function of b.*f, which can only be called.
    if (n.is(NodeKind::MemberAccess) && n.type->isFunction())
      return u.operators.resolveName(cx, e);
    if (n.is(NodeKind::BracedList) || n.is(NodeKind::Designator))
      return cx.fail(n.loc, "expected an expression, not a list in braces");
    if (n.type->isRecord())
      return e;
  }
  // For an index, constants are read like other variables, and what any instance reads is read.
  if (u.references && n.isLValue() && !n.type->isFunction() && !n.type->isArray())
    u.references->reads.push(n.loc);
  if (n.is(NodeKind::DeclRef) && n.decl->kind == DeclKind::Variable)
    // An unevaluated operand does not instantiate the initializer: decltype(v<int> + 1).
    if (auto &v = const_cast<Variable &>(as<Variable>(*n.decl));
        isCXX() ? !cx.is_unevaluated || as<Var>(v).initialized != State::Unknown : v.is_constexpr) {
      SmallVector<NodeId> &named = cx.state->named_constants;
      ConstantValue value;
      bool is_known = u.constants.constantOf(v, value) && value.kind != ConstantValue::Complex;
      // An address is made anew for a local of an enclosing function, whose string is a node of the other body, and for a
      // static member, which need not be defined to be read: "R::name" is the string in
      // struct R { static constexpr const char *name = "r"; };
      if (is_known && value.isBase()) {
        ConstantObject *o = std::ranges::find(named, e) == named.end() && !v.is_static_member
                                ? nullptr
                                : u.constants.interpreter.constantVariable(v);
        is_known = o && u.constants.interpreter.read(*o, 0, v.type, value) && u.constants.settle(cx.body(), value);
      }
      if (is_known) {
        erase(named, e);
        const QualType type = n.type->kind == TypeKind::Atomic ? n.type.element() : n.type;
        if (const Node member = (*v.body)[v.init]; member.is(NodeKind::MemberConstant)) {
          const NodeId r = add(cx, NodeKind::MemberConstant, type.unqualified(), n.loc, NodeId::None, member.b);
          cx.node(r).decl = member.decl;
          return r;
        }
        return u.constants.constantNode(cx, value, type.unqualified(), n.loc);
      }
    }
  if (n.type->isFunction()) {
    // The value behind it can have the type of a reference.
    if (n.is(NodeKind::Deref))
      return cx.typeOf(n.a)->isReference() ? cast(cx, n.a, u.types.pointerTo(n.type)) : n.a;
    return add(cx, NodeKind::Decay, u.types.pointerTo(n.type), n.loc, e);
  }
  if (n.type->isArray()) {
    if (!isCXX() && n.is(NodeKind::DeclRef) && n.decl->kind == DeclKind::Variable &&
        as<Variable>(*n.decl).storage == Storage::Register)
      return cx.fail(n.loc, "address of register variable requested");
    if (const NodeId chosen = constantChoice(cx, n); chosen != NodeId::None)
      return rvalue(cx, chosen);
    return decay(cx, e);
  }
  // As in clang, ++v is the new value of a volatile v, which is not read again, but (v += 1) reads it.
  if (n.is(NodeKind::Update) && n.extra && n.type.isVolatile()) {
    cx.node(e).flags &= ~Node::LValue, cx.node(e).type = n.type.unqualified();
    return e;
  }
  if (!n.isLValue() || n.type->isVoid())
    return e;
  // Constants among the operands need no object.
  if (isCXX() && n.is(NodeKind::Conditional)) {
    const NodeId a = rvalue(cx, n.b), b = rvalue(cx, n.c);
    if (anyBad(a, b))
      return Bad;
    if (const NodeId chosen = constantChoice(cx, n); chosen != NodeId::None)
      return chosen == n.b ? a : b;
    return add(cx, NodeKind::Conditional, cx.typeOf(cx.typeOf(a)->isVoid() ? b : a), n.loc, n.a, a, b);
  }
  if (isCXX() && n.is(NodeKind::Comma)) {
    const NodeId value = rvalue(cx, n.b);
    if (value == Bad)
      return Bad;
    return add(cx, NodeKind::Comma, cx.typeOf(value), n.loc, n.a, value);
  }
  if (!tryComplete(n.type))
    return cx.fail(n.loc, isUndefinedTemplate(n.type)
                              ? "implicit instantiation of undefined template '" + u.print(n.type) + "'"
                              : "incomplete type '" + u.print(n.type) + "' where a complete type is required");
  QualType type = n.type->kind == TypeKind::Atomic ? n.type.element() : n.type;
  e = add(cx, NodeKind::Load, type.unqualified(), n.loc, e);
  return e == Bad || cx.state->named_constants.empty() ? e : u.operators.readConstant(cx, e);
}

// Returns `e` as a value that is no bit-field any more.
NodeId Nodes::withoutBitField(const Cx &cx, NodeId e) {
  return bitWidthOf(cx, e) ? add(cx, NodeKind::Cast, cx.typeOf(e).unqualified(), cx.locOf(e), e) : e;
}

// The width of the bit-field that `e` is or has the value of, or 0.
uint32_t Nodes::bitWidthOf(const Cx &cx, NodeId e) {
  if (e == NodeId::None || e == Bad)
    return 0;
  const Node &n = cx.node(e);
  switch (n.kind) {
  case NodeKind::Opaque:
    return n.extra;
  case NodeKind::Member: {
    const Field *f = as<Field>(n.decl);
    return f->is_bit_field ? f->bit_width : 0;
  }
  case NodeKind::Load:
  case NodeKind::Assign:
    return bitWidthOf(cx, n.a);
  case NodeKind::Update:
    return n.flags & Node::Postfix ? 0 : bitWidthOf(cx, n.a);
  case NodeKind::Comma:
  case NodeKind::StatementExpr:
    return bitWidthOf(cx, n.b);
  default:
    return 0;
  }
}

QualType Nodes::promotedType(const Cx &cx, NodeId e) {
  const Node &n = cx.node(e);
  if (n.type->isEnum() && n.type->enumeration->promoted)
    return n.type->enumeration->promoted;
  QualType type = underlying(n.type);
  if (!type->isBuiltinInteger() || type->isBitInt())
    return type.unqualified();
  // A bit-field counts with its own width.
  const uint32_t width = isCXX() && n.type->isEnum() ? 0 : bitWidthOf(cx, e);
  if (width && width <= 32)
    return u.types.get(width == 32 && !isSigned(type) ? TypeKind::UInt : TypeKind::Int);
  if (type->kind == TypeKind::Char32)
    return u.types.get(TypeKind::UInt);
  return type->kind < TypeKind::Int ? u.types.intType() : type.unqualified();
}

NodeId Nodes::promote(const Cx &cx, NodeId e) {
  if (e == Bad)
    return Bad;
  if (cx.typeOf(e)->kind == TypeKind::Half)
    return cast(cx, e, u.types.get(TypeKind::Float));
  if (!cx.typeOf(e)->isInteger())
    return e;
  return cast(cx, e, promotedType(cx, e));
}

// C23 6.3.1.1: a _BitInt has a higher rank than narrower types, and a lower one than a standard type of its width.
static QualType commonInteger(TypeTable &types, QualType a, QualType b) {
  if (isSigned(a) == isSigned(b))
    return widthOf(a) > widthOf(b) || (widthOf(a) == widthOf(b) && b->isBitInt()) ? a : b;
  if (isSigned(b))
    std::swap(a, b);
  // `a` is signed.
  return widthOf(a) > widthOf(b)                                       ? a
         : widthOf(a) == widthOf(b) && !a->isBitInt() && b->isBitInt() ? types.corresponding(a, false)
                                                                       : b;
}

static TypeKind commonInteger(TypeKind a, TypeKind b) {
  auto rank = [](TypeKind k) { return (unsigned(k) - unsigned(TypeKind::Int)) / 2; };
  auto is_unsigned = [](TypeKind k) { return (unsigned(k) - unsigned(TypeKind::Int)) & 1; };
  auto width = [](TypeKind k) { return k <= TypeKind::UInt ? 32 : k <= TypeKind::ULongLong ? 64 : 128; };
  if (is_unsigned(a) == is_unsigned(b))
    return rank(a) >= rank(b) ? a : b;
  if (is_unsigned(b))
    std::swap(a, b);
  if (rank(a) >= rank(b))
    return a;
  return width(b) > width(a) ? b : TypeKind(unsigned(b) + 1);
}

QualType Nodes::usualArithmetic(const Cx &cx, NodeId &a, NodeId &b) {
  a = promote(cx, a), b = promote(cx, b);
  if (anyBad(a, b))
    return {};
  QualType ta = cx.typeOf(a).unqualified(), tb = cx.typeOf(b).unqualified();
  if (ta->canonical == tb->canonical)
    return ta->canonical;
  if (ta->isComplex() || tb->isComplex() || ta->isFloat() || tb->isFloat()) {
    auto real = [](QualType t) { return t->isComplex() ? t.element() : t; };
    QualType ra = real(ta), rb = real(tb);
    auto integer = [](QualType t) { return std::max(underlying(t)->kind, TypeKind::Int); };
    QualType common = ra;
    if (!ra->isFloat() && !rb->isFloat() && (ra->isBitInt() || rb->isBitInt()))
      return a = cx.unsupported(cx.locOf(a), "complex integer with a _BitInt"), QualType();
    if (!ra->isFloat() && !rb->isFloat())
      common = u.types.get(commonInteger(integer(ra), integer(rb)));
    else if (!ra->isFloat() || (rb->isFloat() && rb->kind > ra->kind))
      common = rb;
    common = common->canonical;
    if (!ta->isComplex() && !tb->isComplex()) {
      a = cast(cx, a, common), b = cast(cx, b, common);
      return common;
    }
    // A real operand stays real: its imaginary part is not a zero that takes part in the arithmetic.
    QualType complex = u.types.complexOf(common);
    a = cast(cx, a, ta->isComplex() ? complex : common);
    b = cast(cx, b, tb->isComplex() ? complex : common);
    return complex;
  }
  QualType common = ta->isBitInt() || tb->isBitInt() ? commonInteger(u.types, ta, tb)
                                                     : u.types.get(commonInteger(ta->kind, tb->kind));
  a = cast(cx, a, common), b = cast(cx, b, common);
  return common;
}

NodeId Nodes::cast(const Cx &cx, NodeId e, QualType type, bool is_implicit) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  const SourceLoc loc = n.loc;
  type = type.unqualified();
  if (type->isVoid())
    return toVoid(cx, e);
  if (type->isMemberPointer() && !n.type->isMemberPointer())
    return u.init.nullMemberPointer(cx, e, type, loc);
  if (n.type == type)
    return e;
  const bool same = n.type->canonical == type->canonical;
  // Only exact conversions are folded: others depend on the rounding mode or set exception flags.
  const bool is_strict = cx.state && cx.body().is_strict_fp;
  // Every other number becomes true.
  if (type->isEnum() && underlying(type)->isBool() && !same && !n.type->isBool())
    return cast(cx, cast(cx, e, underlying(type), is_implicit), type, is_implicit);
  if (n.is(NodeKind::IntConst)) {
    Int v = n.int_value;
    if (type->isInteger() || type->isPointerLike()) {
      NodeId c = constant(cx, v, type, loc);
      cx.node(c).flags = n.flags;
      return c;
    }
    if (type->isFloat()) {
      const SoftFloat f(formatOf(type));
      const Int bits = f.fromInteger(v, isSigned(n.type));
      Int back;
      if (!is_strict || (f.toInteger(bits, 128, isSigned(n.type), back) && back == v))
        return floatConstant(cx, bits, type, loc);
    }
  }
  if (n.is(NodeKind::FloatConst)) {
    const SoftFloat f(formatOf(n.type));
    if (type->isFloat()) {
      const SoftFloat to(formatOf(type));
      const Int bits = f.convertTo(formatOf(type), n.int_value);
      if (!is_strict || to.convertTo(formatOf(n.type), bits) == n.int_value)
        return floatConstant(cx, bits, type, loc);
    }
    if (type->isBool())
      return constant(cx, !f.isZero(n.int_value), type, loc);
    Int v;
    if (type->isInteger() && f.toInteger(n.int_value, widthOf(type), isSigned(type), v) &&
        (!is_strict || f.fromInteger(v, isSigned(type)) == n.int_value))
      return constant(cx, v, type, loc);
  }
  if (same && !type->isPointer())
    return e;
  if (type->isComplex() && !n.type->isComplex()) {
    NodeId real = cast(cx, e, type.element());
    NodeId zero = cast(cx, constant(cx, 0, u.types.intType(), loc), type.element());
    return add(cx, NodeKind::MakeComplex, type, loc, real, zero);
  }
  if (!type->isComplex() && n.type->isComplex() && !type->isBool())
    return cast(cx, add(cx, NodeKind::Real, n.type.element(), loc, e), type);
  if (type->isVector() && type->is_ext && n.type->isReal())
    return splat(cx, e, type, loc);
  if (type->isVector() || n.type->isVector()) {
    if (sizeOf(type) != sizeOf(n.type))
      return cx.fail(loc, "invalid conversion between vector type and '" + u.print(type) + "'");
    return add(cx, NodeKind::BitCast, type, loc, e);
  }
  NodeId result = add(cx, NodeKind::Cast, type, loc, e);
  if (is_implicit && result != Bad)
    cx.node(result).flags |= Node::Implicit;
  return result;
}

// Of C; and what C++ does with scalars.
NodeId Nodes::explicitCast(const Cx &cx, NodeId e, QualType type, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  if (type->isVoid())
    return toVoid(cx, e);
  if (type->isRecord() && type->record->is_union && !cx.typeOf(e)->isRecord()) {
    e = rvalue(cx, e);
    if (e == Bad)
      return Bad;
    for (const Field *f : type->record->fields)
      if (u.types.areCompatible(f->type, cx.typeOf(e)))
        return add(cx, NodeKind::ToUnion, type.unqualified(), loc, e);
  }
  // The value of an atomic type has the type without _Atomic.
  if (type->kind == TypeKind::Atomic)
    type = type.element();
  e = rvalue(cx, e);
  if (e == Bad)
    return Bad;
  QualType from = cx.typeOf(e);
  if (from->isRecord() && u.types.areCompatible(from, type))
    return e;
  bool valid = (type->isScalar() || type->isVector()) && (from->isScalar() || from->isVector()) &&
               !(type->isPointer() && (from->isFloat() || from->isComplex())) &&
               !(from->isPointer() && (type->isFloat() || type->isComplex()));
  if ((type->kind == TypeKind::NullPtr && !isNullConstant(cx, e)) ||
      (!isCXX() && from->kind == TypeKind::NullPtr && !type->isBool() && !type->isPointerLike()))
    return cx.fail(loc, "cannot cast an object of type '" + u.print(from) + "' to '" + u.print(type) + "'");
  if (!valid)
    return cx.fail(loc, "invalid cast from '" + u.print(from) + "' to '" + u.print(type) + "'");
  if (type->isEnum() && !requireComplete(cx, type, loc, "cast to incomplete type"))
    return Bad;
  NodeId result = cast(cx, e, type, false);
  if (result == Bad)
    return Bad;
  // (void *)(void *)0 is no null pointer constant of C: its operand is no integer constant expression.
  if (!from->isArithmetic() && !isCXX() && cx.node(result).is(NodeKind::IntConst))
    cx.node(result).flags |= Node::Folded;
  if (result == e)
    return withoutBitField(cx, e);
  if (cx.node(result).loc)
    cx.node(result).loc = loc;
  return result;
}

// Whether "a = b" of pointers to these types is at most worth a warning.
static bool isAssignablePointee(TypeTable &types, QualType a, QualType b) {
  a = types.unqualified(a), b = types.unqualified(b);
  if (a->isVoid() || b->isVoid() || types.areCompatible(a, b))
    return true;
  // They differ only in the sign. An enumeration without one only fits its own type.
  if ((a->isEnum() && !isSigned(a)) || (b->isEnum() && !isSigned(b)))
    return false;
  if (a->isInteger() && b->isInteger())
    return underlying(types.corresponding(a, false))->canonical ==
               underlying(types.corresponding(b, false))->canonical &&
           !a->isBool() && !b->isBool();
  if (a->isPointer() && b->isPointer())
    return isAssignablePointee(types, a.element(), b.element()) && !a.element()->isVoid() && !b.element()->isVoid();
  return false;
}

NodeId Nodes::convert(const Cx &cx, NodeId e, QualType type, const char *what) {
  if (e == Bad)
    return Bad;
  if (isCXX())
    return u.init.convertCopy(cx, type, e, what, cx.locOf(e));
  e = rvalue(cx, e);
  if (type->kind == TypeKind::Atomic)
    type = type.element();
  if (e == Bad)
    return Bad;
  type = type.unqualified();
  QualType from = cx.typeOf(e);
  const SourceLoc loc = cx.locOf(e);
  if (from->canonical == type->canonical)
    return cast(cx, e, type);
  if (type->isArithmetic() && from->isArithmetic())
    return cast(cx, e, type);
  if (type->isRecord() && from->isRecord() && u.types.areCompatible(type, from))
    return e;
  if (type->isPointerLike() && isNullConstant(cx, e))
    return cast(cx, e, type);
  if (type->isBool() && from->isPointerLike())
    return cast(cx, e, type);
  auto ignores = [&](IgnorableErrors error) { return u.diags.sources.ignores(error, loc); };
  if (type->isPointer() && from->isPointer() &&
      ((isAssignablePointee(u.types, type.element(), from.element()) &&
        // GNU: a function that returns is no function that does not.
        (!type.element()->is_noreturn || from.element()->is_noreturn || !from.element()->isFunction())) ||
       ignores(type.element()->isFunction() && from.element()->isFunction() ? IncompatibleFunctions
                                                                            : IncompatiblePointers)))
    return cast(cx, e, type);
  if (ignores(IntConversions) && ((type->isPointer() && from->isInteger()) || (type->isInteger() && from->isPointer())))
    return cast(cx, e, type);
  if (type->isVector() && (from->isVector() ? sizeOf(type) == sizeOf(from) : type->is_ext && from->isReal()))
    return cast(cx, e, type);
  if (type->isRecord() && type->record->is_transparent_union)
    for (const Field *f : type->record->fields)
      if (f->type->canonical == from->canonical || (f->type->isPointer() && isNullConstant(cx, e)) ||
          (f->type->isPointer() && from->isPointer() &&
           isAssignablePointee(u.types, f->type.element(), from.element())))
        return add(cx, NodeKind::ToUnion, type, loc, cast(cx, e, f->type));
  return cx.fail(loc, u.init.conversionProblem(cx, what, type, e));
}

// [expr.context]/2: whether a volatile object is read when the expression is discarded.
static bool isReadIfDiscarded(const Cx &cx, NodeId e) {
  const Node &n = cx.node(e);
  if (!n.isLValue() || !cx.typeOf(e).isVolatile())
    return false;
  switch (n.kind) {
  case NodeKind::DeclRef:
  case NodeKind::Member:
  case NodeKind::Element:
  case NodeKind::MemberAccess:
    return true;
  case NodeKind::Deref:
    // A reference that has no name is from a call or cast.
    return !cx.typeOf(n.a)->isReference() || cx.node(n.a).is(NodeKind::Load);
  case NodeKind::Comma:
    return isReadIfDiscarded(cx, n.b);
  case NodeKind::Conditional:
    return isReadIfDiscarded(cx, n.b) && isReadIfDiscarded(cx, n.c);
  case NodeKind::ConditionalOrValue:
    return isReadIfDiscarded(cx, n.a) && isReadIfDiscarded(cx, n.b);
  default:
    return false;
  }
}

NodeId Nodes::toVoid(const Cx &cx, NodeId e) {
  if (e == Bad)
    return Bad;
  if (isCXX())
    e = u.operators.resolveName(cx, e);
  if (e == Bad)
    return Bad;
  if (cx.typeOf(e)->isVoid())
    return e;
  // The value of a class has to be destroyed.
  if (isCXX() && !cx.node(e).isLValue() && u.init.needsDestructor(cx.typeOf(e)))
    e = u.init.materialize(cx, e, cx.locOf(e));
  if (e == Bad)
    return Bad;
  if (!isCXX() && cx.typeOf(e)->isRecord() && !requireComplete(cx, cx.typeOf(e), cx.locOf(e)))
    return Bad;
  // An object is not read, unless it is volatile.
  if (isCXX() ? isReadIfDiscarded(cx, e) : cx.node(e).isLValue() && cx.typeOf(e).isVolatile())
    e = rvalue(cx, e);
  if (e == Bad)
    return Bad;
  return add(cx, NodeKind::Cast, u.types.voidType(), cx.locOf(e), e);
}

NodeId Nodes::condition(const Cx &cx, NodeId e) {
  if (e == Bad)
    return Bad;
  if (isCXX())
    return u.init.contextualBool(cx, e);
  e = rvalue(cx, e);
  if (e == Bad)
    return Bad;
  if (cx.typeOf(e)->isScalar())
    return e;
  return cx.fail(cx.locOf(e), "a scalar is required, not '" + u.print(cx.typeOf(e)) + "'");
}

//===----------------------------------------------------------------------===//
// Binary operators
//===----------------------------------------------------------------------===//

static bool isComparison(NodeKind op) { return op >= NodeKind::Less && op <= NodeKind::NotEqual; }

bool Nodes::hasOldShifts() const { return u.options.lang.isCXX() && !u.since(LangOptions::CXX20); }

NodeId Nodes::foldInteger(const Cx &cx, NodeKind op, NodeId a, NodeId b, QualType type, SourceLoc loc) {
  const Int x = cx.node(a).int_value, y = cx.node(b).int_value;
  const bool is_signed = isSigned(cx.typeOf(a));
  const __int128 sx = x, sy = y;
  Int r;
  switch (op) {
  case NodeKind::Mul:
    r = x * y;
    break;
  case NodeKind::Div:
  case NodeKind::Rem:
    // Undefined: evaluated only if the program gets there.
    if (!y || (is_signed && sy == -1 && wrap(-x, type) == x && x))
      return NodeId::None;
    if (is_signed)
      r = op == NodeKind::Div ? sx / sy : sx % sy;
    else
      r = op == NodeKind::Div ? x / y : x % y;
    break;
  case NodeKind::Add:
    r = x + y;
    break;
  case NodeKind::Sub:
    r = x - y;
    break;
  case NodeKind::Shl:
  case NodeKind::Shr:
    if (y >= widthOf(type))
      return NodeId::None;
    r = op == NodeKind::Shl ? x << unsigned(y) : is_signed ? Int(sx >> unsigned(y)) : x >> unsigned(y);
    break;
  case NodeKind::And:
    r = x & y;
    break;
  case NodeKind::Xor:
    r = x ^ y;
    break;
  case NodeKind::Or:
    r = x | y;
    break;
  case NodeKind::Less:
    r = is_signed ? sx < sy : x < y;
    break;
  case NodeKind::Greater:
    r = is_signed ? sx > sy : x > y;
    break;
  case NodeKind::LessEqual:
    r = is_signed ? sx <= sy : x <= y;
    break;
  case NodeKind::GreaterEqual:
    r = is_signed ? sx >= sy : x >= y;
    break;
  case NodeKind::Equal:
    r = x == y;
    break;
  case NodeKind::NotEqual:
    r = x != y;
    break;
  default:
    return NodeId::None;
  }
  const Decl *const v = cx.initialized_variable;
  const bool is_constexpr_of_c =
      !u.options.lang.isCXX() && v && v->kind == DeclKind::Variable && as<Variable>(v)->is_constexpr;
  if (op == NodeKind::Shl && hasOldShifts() && is_signed && (sx < 0 || (y && x >> (widthOf(type) - unsigned(y)))))
    return NodeId::None;
  if ((u.constants.checks_overflow || is_constexpr_of_c) && is_signed && !isComparison(op) &&
      overflows(op, {.bits = x}, {.bits = y}, {.bits = hir::wrap(r, type)}))
    return NodeId::None;
  NodeId result = constant(cx, r, type, loc);
  cx.node(result).flags = (cx.node(a).flags | cx.node(b).flags) & Node::Folded;
  return result;
}

NodeId Nodes::arithmetic(const Cx &cx, NodeKind op, NodeId a, NodeId b, QualType type, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  if (isIntConst(cx, a) && isIntConst(cx, b))
    if (NodeId r = foldInteger(cx, op, a, b, type, loc); r != NodeId::None)
      return r;
  if (cx.node(a).is(NodeKind::FloatConst) && cx.node(b).is(NodeKind::FloatConst)) {
    SoftFloat f(formatOf(cx.typeOf(a)));
    Int x = cx.node(a).int_value, y = cx.node(b).int_value;
    if (isComparison(op)) {
      int order = f.compare(x, y);
      bool r = op == NodeKind::Less           ? order == -1
               : op == NodeKind::Greater      ? order == 1
               : op == NodeKind::LessEqual    ? order == -1 || order == 0
               : op == NodeKind::GreaterEqual ? order == 0 || order == 1
               : op == NodeKind::Equal        ? order == 0
                                              : order != 0;
      return constant(cx, r, type, loc);
    }
    ConstantValue r;
    const ConstantValue vy{.kind = ConstantValue::Float, .bits = y};
    if (!cx.body().is_strict_fp &&
        foldBinary(op, {.kind = ConstantValue::Float, .bits = x}, vy, cx.typeOf(a), type, r) &&
        !isUndefined(op, vy, r, cx.typeOf(a)))
      return floatConstant(cx, r.bits, type, loc);
  }
  const NodeId r = add(cx, op, type, loc, a, b);
  if (op == NodeKind::Shl && hasOldShifts() && isSigned(type) && r != Bad)
    cx.node(r).extra = 1;
  return r;
}

NodeId Nodes::splat(const Cx &cx, NodeId scalar, QualType vector, SourceLoc loc) {
  if (scalar == Bad)
    return Bad;
  // As in OpenCL, true has all bits set.
  if (vector->is_ext && cx.typeOf(scalar)->isBool() && !vector.element()->isBool())
    scalar = unary(cx, Tok::Minus, cast(cx, scalar, u.types.intType()), loc);
  return add(cx, NodeKind::Splat, vector.unqualified(), loc, cast(cx, scalar, vector.element(), false));
}

// Which elements of a vector are (not) 0: as if all of them were compared.
NodeId Nodes::compareWithZero(const Cx &cx, NodeKind op, NodeId e, SourceLoc loc) {
  return vectorBinary(cx, op, e, constant(cx, 0, u.types.intType(), loc), loc);
}

// `a` is `c` if there is no second operand: then it is evaluated once.
NodeId Nodes::vectorConditional(const Cx &cx, NodeId c, NodeId a, NodeId b, SourceLoc loc) {
  a = rvalue(cx, a), b = rvalue(cx, b);
  if (anyBad(c, a, b))
    return Bad;
  const QualType tc = cx.typeOf(c);
  auto wrong = [&](const std::string &message) { return cx.fail(loc, message); };
  if (!tc.element()->isInteger())
    return wrong("value of type '" + u.print(tc) + "' is not contextually convertible to 'bool'");
  for (const NodeId e : {a, b})
    if (cx.typeOf(e)->isVoid())
      return wrong(std::string("GNU vector conditional operand cannot be ") +
                   (cx.node(e).is(NodeKind::Throw) ? "a throw expression" : "void"));
  if (cx.typeOf(a)->isVector() && cx.typeOf(b)->isVector()) {
    if (cx.typeOf(a)->is_ext != tc->is_ext)
      return wrong("cannot mix vectors and extended vectors in a vector conditional");
    if (cx.typeOf(a)->canonical != cx.typeOf(b)->canonical)
      return wrong("vector operands to the vector conditional must be the same type ('" + u.print(cx.typeOf(a)) +
                   "' and '" + u.print(cx.typeOf(b)) + "')");
  } else if (cx.typeOf(a)->isVector() || cx.typeOf(b)->isVector()) {
    if (!matchVectors(cx, a, b, loc))
      return Bad;
  } else {
    if (!cx.typeOf(a)->isReal() || !cx.typeOf(b)->isReal())
      return wrong("incompatible operand types ('" + u.print(cx.typeOf(a)) + "' and '" + u.print(cx.typeOf(b)) + "')");
    const QualType element =
        cx.typeOf(a)->canonical == cx.typeOf(b)->canonical ? cx.typeOf(a) : usualArithmetic(cx, a, b);
    if (!element)
      return Bad;
    if (element->isEnum())
      return wrong("enumeration type '" + u.print(element) + "' is not allowed in a vector conditional");
    const QualType vector = u.types.vectorOf(element, tc->count, tc->is_ext);
    a = add(cx, NodeKind::Splat, vector, loc, cast(cx, a, element)),
    b = add(cx, NodeKind::Splat, vector, loc, cast(cx, b, element));
  }
  if (anyBad(a, b))
    return Bad;
  const QualType type = cx.typeOf(a).unqualified();
  const bool has_count = type->count == tc->count;
  const bool is_bool = tc.element()->isBool();
  if (!has_count || (!is_bool && sizeOf(type.element()) != sizeOf(tc.element())))
    return wrong("vector condition type '" + u.print(tc) + "' and result type '" + u.print(type) + "' do not have " +
                 (has_count ? "elements of the same size" : "the same number of elements"));
  return add(cx, NodeKind::Conditional, type, loc, c, a, b);
}

// v.x, v.xyz, v.s01, v.lo and the like.
NodeId Nodes::vectorComponents(const Cx &cx, NodeId v, const Identifier *name, SourceLoc loc) {
  if (v == Bad)
    return Bad;
  const std::string_view text = name->name;
  const uint64_t count = cx.typeOf(v)->count;
  std::vector<uint64_t> chosen;
  if (text == "lo" || text == "hi" || text == "even" || text == "odd") {
    // The element behind the last one of an odd number has any value.
    const uint64_t half = (count + 1) / 2;
    for (uint64_t i = 0; i != half; ++i)
      chosen.push_back(text == "lo" ? i : text == "hi" ? half + i : 2 * i + (text == "odd"));
  } else {
    const bool is_hex = (text[0] == 's' || text[0] == 'S') && text.size() > 1;
    const std::string_view digits = "0123456789abcdef", points = "xyzw", colors = "rgba";
    const std::string_view names = is_hex || points.find(text[0]) + colors.find(text[0]) == 2 * points.npos ? digits
                                   : points.find(text[0]) != points.npos                                    ? points
                                                                                                            : colors;
    for (const char c : text.substr(is_hex)) {
      const size_t at = names.find(names == digits && c >= 'A' && c <= 'F' ? char(c + 32) : c);
      if (at == names.npos)
        return cx.fail(loc, std::string("illegal vector component name '") + c + "'");
      chosen.push_back(at);
    }
    if (*std::max_element(chosen.begin(), chosen.end()) >= count)
      return cx.fail(loc, "vector component access exceeds type '" + u.print(cx.typeOf(v)) + "'");
  }
  // v.xyz.x is an element of v.
  if (cx.node(v).is(NodeKind::BuiltinCall) && (cx.node(v).flags & Node::Components)) {
    const std::span<const NodeId> args = cx.body().list(cx.node(v));
    for (uint64_t &i : chosen)
      i = i < count ? uint64_t(cx.node(args[2 + i]).int_value) : ~0ull;
    v = cx.node(args[0]).a;
  }
  if (chosen.size() == 1)
    return subscript(cx, v, constant(cx, chosen[0], u.types.intType(), loc), loc);
  if (!cx.node(v).isLValue())
    return elementsOf(cx, v, chosen, loc);
  const NodeId r = elementsOf(cx, rvalue(cx, v), chosen, loc);
  if (r != Bad && cx.node(cx.body().list(cx.node(r))[0]).is(NodeKind::Load))
    cx.node(r).flags |= Node::Components;
  return r;
}

// Those behind the last element have any value.
NodeId Nodes::elementsOf(const Cx &cx, NodeId v, std::span<const uint64_t> chosen, SourceLoc loc) {
  if (v == Bad)
    return Bad;
  const QualType type = cx.typeOf(v).unqualified();
  SmallVector<NodeId> args{v, add(cx, NodeKind::Splat, type, loc, constant(cx, 0, type.element(), loc))};
  for (const uint64_t i : chosen)
    args.push_back(constant(cx, i < type->count ? __int128(i) : -1, u.types.intType(), loc));
  return u.builtins.shuffleVector(cx, args, loc);
}

// v.xy = e and v.xy += e: the whole vector is stored again. `op`: Assign, or the operation.
NodeId Nodes::assignComponents(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  const SmallVector<NodeId> args(cx.body().list(cx.node(a)).begin(), cx.body().list(cx.node(a)).end());
  const NodeId v = cx.node(args[0]).a;
  std::vector<uint64_t> chosen;
  for (const NodeId i : std::span(args).subspan(2)) {
    chosen.push_back(uint64_t(cx.node(i).int_value));
    if (std::find(chosen.begin(), chosen.end() - 1, chosen.back()) != chosen.end() - 1)
      return cx.fail(loc, "vector is not assignable (contains duplicate components)");
  }
  if (!checkAssignable(cx, v, loc))
    return Bad;
  const QualType whole = cx.typeOf(v).unqualified(), type = cx.typeOf(a);
  if (op == NodeKind::Assign)
    b = convert(cx, b, type, "assigning to");
  else
    b = rvalue(cx, b);
  if (b == Bad)
    return Bad;
  // One behind the other, as an Update has them.
  const NodeId old = opaque(cx, whole, loc);
  NodeId value = opaque(cx, cx.typeOf(b), loc);
  if (op != NodeKind::Assign)
    value = convert(cx, binary(cx, op, elementsOf(cx, old, chosen, loc), value, loc), type, "assigning to");
  if (value == Bad)
    return Bad;
  std::vector<uint64_t> places(whole->count, ~0ull);
  SmallVector<NodeId> all{old, NodeId::None};
  for (uint64_t i = 0; i != whole->count; ++i) {
    const uint64_t at = std::find(chosen.begin(), chosen.end(), i) - chosen.begin();
    if (at != chosen.size())
      places[i] = at;
    all.push_back(constant(cx, at != chosen.size() ? whole->count + i : i, u.types.intType(), loc));
  }
  all[1] = elementsOf(cx, value, places, loc);
  return elementsOf(cx, add(cx, NodeKind::Update, whole, loc, v, b, u.builtins.shuffleVector(cx, all, loc), old),
                    chosen, loc);
}

// Whether all elements can be the number. For a vector of GCC it may lose nothing.
bool Nodes::isElementOf(const Cx &cx, NodeId scalar, QualType vector) {
  const QualType from = cx.typeOf(scalar), to = vector.element();
  if (isCXX() && from->isEnum())
    return false;
  if (vector->is_ext || from->canonical == to->canonical)
    return !to->isInteger() || from->isInteger();
  if (from->isFloat() && to->isInteger())
    return sizeOf(from) == sizeOf(to);
  ConstantValue v;
  const bool is_known = u.constants.foldConst(cx, scalar, v) && !v.isBase();
  if (from->isFloat()) {
    const SoftFloat f(formatOf(from)), g(formatOf(to));
    return is_known
               ? f.isNaN(v.bits) || !f.compare(g.convertTo(formatOf(from), f.convertTo(formatOf(to), v.bits)), v.bits)
               : sizeOf(from) <= sizeOf(to);
  }
  if (to->isFloat()) {
    const SoftFloat f(formatOf(to));
    unsigned __int128 back;
    return is_known ? f.toInteger(f.fromInteger(v.bits, isSigned(from)), 128, true, back) && back == v.bits
                    : 8 * sizeOf(from) <= formatOf(to).precision;
  }
  if (is_known) {
    const bool is_negative = isSigned(from) && __int128(v.bits) < 0;
    const unsigned __int128 magnitude = is_negative ? ~v.bits : v.bits;
    const unsigned width = uint64_t(magnitude >> 64) ? 64 + std::bit_width(uint64_t(magnitude >> 64))
                                                     : std::bit_width(uint64_t(magnitude));
    return width + is_negative <= widthOf(to);
  }
  return widthOf(from) < widthOf(to) || (widthOf(from) == widthOf(to) && (isSigned(from) || !isSigned(to)));
}

// Makes a vector like the other operand of a number. False after an error.
bool Nodes::matchVectors(const Cx &cx, NodeId &a, NodeId &b, SourceLoc loc, bool is_compound) {
  if (anyBad(a, b))
    return false;
  const QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  if (ta->isVector() && tb->isVector())
    return true;
  const QualType vector = ta->isVector() ? ta : tb, from = ta->isVector() ? tb : ta;
  NodeId &scalar = ta->isVector() ? b : a;
  const std::string both = "('" + u.print(ta) + "' and '" + u.print(tb) + "')";
  if (!from->isReal() || (isCXX() && from->isEnum() && from->enumeration->is_scoped))
    return cx.failTo(loc, "cannot convert between vector and non-scalar values " + both);
  if (!isElementOf(cx, scalar, vector)) {
    // As in clang, a number of the size of a vector of GCC has its bits.
    if (!vector->is_ext && sizeOf(from) == sizeOf(vector) && from->kind != TypeKind::LongDouble &&
        (!is_compound || vector->count == 1)) {
      scalar = add(cx, NodeKind::BitCast, vector.unqualified(), loc, scalar);
      return scalar != Bad;
    }
    return cx.failTo(loc, vector->is_ext
                              ? "cannot convert between vector values of different size " + both
                              : "cannot convert between scalar type '" + u.print(from) + "' and vector type '" +
                                    u.print(vector) + "' as implicit conversion would cause truncation");
  }
  scalar = add(cx, NodeKind::Splat, vector.unqualified(), loc, cast(cx, scalar, vector.element()));
  return scalar != Bad;
}

static bool isForIntegers(NodeKind op) {
  return (op >= NodeKind::And && op <= NodeKind::Or) || op == NodeKind::Shl || op == NodeKind::Shr ||
         op == NodeKind::Rem;
}

NodeId Nodes::vectorBinary(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  const bool is_shift = op == NodeKind::Shl || op == NodeKind::Shr;
  auto invalid = [&] {
    return cx.fail(loc, "invalid operands to binary expression ('" + u.print(cx.typeOf(a)) + "' and '" +
                            u.print(cx.typeOf(b)) + "')");
  };
  auto has_integers = [&](NodeId e) {
    return cx.typeOf(e)->isVector() ? cx.typeOf(e).element()->isInteger() : cx.typeOf(e)->isInteger();
  };
  if (isForIntegers(op) && (!has_integers(a) || !has_integers(b)))
    return invalid();
  if (is_shift && cx.typeOf(a)->isVector() != cx.typeOf(b)->isVector()) {
    const QualType vector = cx.typeOf(cx.typeOf(a)->isVector() ? a : b).unqualified();
    NodeId &scalar = cx.typeOf(a)->isVector() ? b : a;
    scalar = add(cx, NodeKind::Splat, vector, loc, cast(cx, scalar, vector.element()));
  }
  if (!matchVectors(cx, a, b, loc))
    return Bad;
  QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  if (!ta->isVector() || !tb->isVector() || (is_shift && ta->count != tb->count) || sizeOf(ta) != sizeOf(tb))
    return invalid();
  // The bits of the right one are taken as they are.
  if (!ta->is_ext && tb->is_ext && !is_shift && ta.element()->canonical == tb.element()->canonical)
    a = add(cx, NodeKind::BitCast, tb.unqualified(), loc, a), ta = tb;
  else if (ta->canonical != tb->canonical)
    b = add(cx, NodeKind::BitCast, ta.unqualified(), loc, b);
  QualType type = ta.unqualified();
  if (isComparison(op))
    type = u.types.maskOf(ta);
  return add(cx, op, type, loc, a, b);
}

NodeId Nodes::binary(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc) {
  if (op == NodeKind::LogicalAnd || op == NodeKind::LogicalOr)
    return logical(cx, op, a, b, loc);
  a = rvalue(cx, a), b = rvalue(cx, b);
  if (anyBad(a, b))
    return Bad;
  if (cx.typeOf(a)->isVector() || cx.typeOf(b)->isVector())
    return vectorBinary(cx, op, a, b, loc);
  if (isComparison(op))
    return comparison(cx, op, a, b, loc);
  QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  auto invalid = [&] {
    return cx.fail(loc, "invalid operands to binary expression ('" + u.print(ta) + "' and '" + u.print(tb) + "')");
  };
  switch (op) {
  case NodeKind::Add:
    if (ta->isPointer() && tb->isInteger())
      return pointerAdd(cx, a, b, false, loc);
    if (ta->isInteger() && tb->isPointer())
      return pointerAdd(cx, b, a, false, loc, /*is_index_first=*/true);
    break;
  case NodeKind::Sub:
    if (ta->isPointer() && tb->isInteger())
      return pointerAdd(cx, a, b, true, loc);
    if (ta->isPointer() && tb->isPointer())
      return pointerDifference(cx, a, b, loc);
    break;
  case NodeKind::Shl:
  case NodeKind::Shr: {
    if (!ta->isInteger() || !tb->isInteger())
      return invalid();
    a = promote(cx, a), b = promote(cx, b);
    if (anyBad(a, b))
      return Bad;
    QualType type = cx.typeOf(a);
    // Both operands of the operator have one type; the count is too large long before it is cut off.
    if (widthOf(cx.typeOf(b)) > widthOf(type) && !isIntConst(cx, b))
      return arithmetic(cx, op, a, cast(cx, b, type), type, loc);
    if (!isIntConst(cx, b) || cx.node(b).int_value < widthOf(type))
      b = cast(cx, b, type);
    return arithmetic(cx, op, a, b, type, loc);
  }
  case NodeKind::Rem:
  case NodeKind::And:
  case NodeKind::Xor:
  case NodeKind::Or:
    if (!ta->isInteger() || !tb->isInteger())
      return invalid();
    break;
  default:
    break;
  }
  if (!ta->isArithmetic() || !tb->isArithmetic())
    return invalid();
  QualType type = usualArithmetic(cx, a, b);
  return arithmetic(cx, op, a, b, type, loc);
}

NodeId Nodes::comparison(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  QualType ta = cx.typeOf(a), tb = cx.typeOf(b), result = u.types.get(isCXX() ? TypeKind::Bool : TypeKind::Int);
  const bool is_equality = op == NodeKind::Equal || op == NodeKind::NotEqual;
  if (ta->isArithmetic() && tb->isArithmetic()) {
    if (!is_equality && (ta->isComplex() || tb->isComplex()))
      return cx.fail(loc, "complex numbers have no order");
    usualArithmetic(cx, a, b);
    return arithmetic(cx, op, a, b, result, loc);
  }
  // nullptr is equal to 0, too, but nothing has an order with it.
  const bool has_nullptr = ta->kind == TypeKind::NullPtr || tb->kind == TypeKind::NullPtr;
  auto is_pointer = [&](NodeId e) { return cx.typeOf(e)->isPointerLike() || (has_nullptr && isNullConstant(cx, e)); };
  if (is_pointer(a) && is_pointer(b) && (is_equality || !has_nullptr)) {
    // clang only warns about different u.types.
    if (tb->canonical != ta->canonical)
      isNullConstant(cx, a) && !isNullConstant(cx, b) ? a = cast(cx, a, tb) : b = cast(cx, b, ta);
    return arithmetic(cx, op, a, b, result, loc);
  }
  if (ta->isPointer() && tb->isInteger())
    return arithmetic(cx, op, a, cast(cx, b, ta), result, loc);
  if (ta->isInteger() && tb->isPointer())
    return arithmetic(cx, op, cast(cx, a, tb), b, result, loc);
  return cx.fail(loc, "invalid operands to binary expression ('" + u.print(ta) + "' and '" + u.print(tb) + "')");
}

// Only C computes with addresses of functions and of nothing.
bool Nodes::checkPointerArithmetic(const Cx &cx, QualType pointee, SourceLoc loc) {
  if (!isCXX() || (!pointee->isVoid() && !pointee->isFunction()))
    return true;
  return cx.failTo(loc, std::string("arithmetic on a pointer to ") + (pointee->isVoid() ? "void" : "a function type"));
}

NodeId Nodes::pointerAdd(const Cx &cx, NodeId pointer, NodeId index, bool is_negative, SourceLoc loc,
                         bool is_index_first) {
  if (anyBad(pointer, index))
    return Bad;
  QualType type = cx.typeOf(pointer).unqualified(), pointee = type.element();
  if (!checkPointerArithmetic(cx, pointee, loc))
    return Bad;
  if (!pointee->isVoid() && !pointee->isFunction() &&
      !requireComplete(cx, pointee, loc, "arithmetic on a pointer to an incomplete type"))
    return Bad;
  QualType long_type = u.types.get(TypeKind::Long);
  index = cast(cx, index, long_type);
  auto add_node = [&](QualType result, NodeId base) {
    const NodeId r = add(cx, NodeKind::PointerAdd, result, loc, base, index);
    cx.node(r).extra = is_index_first;
    return r;
  };
  if (is_negative)
    index = isIntConst(cx, index) ? constant(cx, -cx.node(index).int_value, long_type, loc)
                                  : add(cx, NodeKind::Neg, long_type, loc, index);
  if (isVariable(pointee)) {
    QualType char_pointer = u.types.pointerTo(u.types.charType());
    NodeId size = cast(cx, sizeOfNode(cx, pointee, loc), long_type);
    index = arithmetic(cx, NodeKind::Mul, index, size, long_type, loc);
    // A variable array of an incomplete type has no size.
    if (index == Bad)
      return Bad;
    return cast(cx, add_node(char_pointer, cast(cx, pointer, char_pointer)), type);
  }
  if (isIntConst(cx, pointer) && isIntConst(cx, index)) {
    uint64_t size = pointee->isVoid() ? 1 : sizeOf(pointee);
    NodeId r = constant(cx, cx.node(pointer).int_value + cx.node(index).int_value * size, type, loc);
    // An offset from null is no null pointer constant, even if it is 0.
    cx.node(r).flags |= Node::Folded;
    return r;
  }
  return add_node(type, pointer);
}

NodeId Nodes::pointerDifference(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  QualType ta = cx.typeOf(a).element(), tb = cx.typeOf(b).element(), long_type = u.types.get(TypeKind::Long);
  if (!u.types.areCompatible(u.types.unqualified(ta), u.types.unqualified(tb)))
    return cx.fail(loc, "'" + u.print(cx.typeOf(a)) + "' and '" + u.print(cx.typeOf(b)) +
                            "' are not pointers to compatible types");
  if (!checkPointerArithmetic(cx, ta, loc))
    return Bad;
  if (isVariable(ta)) {
    QualType char_pointer = u.types.pointerTo(u.types.charType());
    NodeId bytes = add(cx, NodeKind::PointerDiff, long_type, loc, cast(cx, a, char_pointer), cast(cx, b, char_pointer));
    return arithmetic(cx, NodeKind::Div, bytes, cast(cx, sizeOfNode(cx, ta, loc), long_type), long_type, loc);
  }
  if (!ta->isVoid() && !ta->isFunction() &&
      !requireComplete(cx, ta, loc, "arithmetic on a pointer to an incomplete type"))
    return Bad;
  return add(cx, NodeKind::PointerDiff, long_type, loc, a, b);
}

// Returns `value`, the constant that an expression has whose operand `other` is constant, too, or is not evaluated.
// Only if `other` is an integer constant expression, `value` is one: (void *)(0 && x) is no null pointer constant of C,
// nor is (void *)!1.5.
static NodeId foldedWith(const Cx &cx, NodeId value, NodeId other) {
  const Node &o = cx.node(other);
  if (Node &n = cx.node(value); n.is(NodeKind::IntConst))
    n.flags |= o.is(NodeKind::IntConst) ? o.flags & Node::Folded : Node::Folded;
  return value;
}

NodeId Nodes::logical(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  if (cx.typeOf(a)->isVector() || cx.typeOf(b)->isVector()) {
    a = rvalue(cx, a), b = rvalue(cx, b);
    if (anyBad(a, b))
      return Bad;
    const QualType vector = cx.typeOf(cx.typeOf(a)->isVector() ? a : b);
    if (isCXX() || vector->is_ext) {
      if (!matchVectors(cx, a, b, loc))
        return Bad;
      // Each operand of GCC's a && b is compared with 0 by itself, so the elements only need the same size.
      const QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
      if (ta->canonical == tb->canonical ||
          (!ta->is_ext && !tb->is_ext && ta->count == tb->count && sizeOf(ta) == sizeOf(tb)))
        return vectorBinary(cx, op == NodeKind::LogicalOr ? NodeKind::Or : NodeKind::And,
                            compareWithZero(cx, NodeKind::NotEqual, a, loc),
                            compareWithZero(cx, NodeKind::NotEqual, b, loc), loc);
    }
    return cx.fail(loc, "invalid operands to binary expression ('" + u.print(cx.typeOf(a)) + "' and '" +
                            u.print(cx.typeOf(b)) + "')");
  }
  a = condition(cx, a), b = condition(cx, b);
  if (anyBad(a, b))
    return Bad;
  const bool is_or = op == NodeKind::LogicalOr;
  QualType type = u.types.get(isCXX() ? TypeKind::Bool : TypeKind::Int);
  if (cx.node(a).is(NodeKind::IntConst) || cx.node(a).is(NodeKind::FloatConst)) {
    if (isZero(cx, a) != is_or)
      return foldedWith(cx, foldedWith(cx, constant(cx, is_or, type, loc), a), b);
    if (cx.node(b).is(NodeKind::IntConst) || cx.node(b).is(NodeKind::FloatConst))
      return foldedWith(cx, foldedWith(cx, constant(cx, !isZero(cx, b), type, loc), a), b);
  }
  return add(cx, op, type, loc, a, b);
}

//===----------------------------------------------------------------------===//
// Unary operators, members
//===----------------------------------------------------------------------===//

// Whether `e` is a part of a variable of C that is declared with register.
static bool isInRegister(const Cx &cx, NodeId e) {
  for (;; e = cx.node(e).a) {
    const Node n = cx.node(e);
    if (n.is(NodeKind::DeclRef))
      return n.decl->kind == DeclKind::Variable && as<Variable>(*n.decl).storage == Storage::Register;
    // a[i] is *(a + i).
    if (n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::PointerAdd))
      e = cx.node(n.a).a;
    if (!cx.node(e).is(NodeKind::Member) && !cx.node(e).is(NodeKind::Decay) && !cx.node(e).is(NodeKind::Real) &&
        !cx.node(e).is(NodeKind::Imag))
      return false;
  }
}

NodeId Nodes::unary(const Cx &cx, Tok op, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  if (op == Tok::Amp)
    return isInRegister(cx, e) ? cx.fail(loc, "address of register variable requested") : addressOf(cx, e, loc);
  if (op == Tok::Real || op == Tok::Imag) {
    NodeKind kind = op == Tok::Real ? NodeKind::Real : NodeKind::Imag;
    QualType type = cx.typeOf(e);
    if (type->isComplex()) {
      if (cx.node(e).is(NodeKind::MakeComplex))
        return op == Tok::Real ? cx.node(e).a : cx.node(e).b;
      // Like clang, the part of a constant is none.
      NodeId r = add(cx, kind, u.types.qualified(type.element(), type.quals() & ~QualType::Const), loc, e);
      cx.node(r).flags = cx.node(e).flags & Node::LValue;
      return r;
    }
    if (type->isReal() && op == Tok::Real)
      return e;
    e = rvalue(cx, e);
    if (e == Bad)
      return Bad;
    if (!cx.typeOf(e)->isReal())
      return cx.fail(loc, "invalid type '" + u.print(type) + "' to __real or __imag");
    if (op == Tok::Real)
      return e;
    return add(cx, NodeKind::Comma, cx.typeOf(e), loc, toVoid(cx, e),
               cast(cx, constant(cx, 0, u.types.intType(), loc), cx.typeOf(e)));
  }
  e = rvalue(cx, e);
  if (e == Bad)
    return Bad;
  QualType type = cx.typeOf(e);
  if (op == Tok::Star)
    return dereference(cx, e, loc);
  if (op == Tok::Exclaim) {
    if (type->isVector() && type->is_ext)
      return compareWithZero(cx, NodeKind::Equal, rvalue(cx, e), loc);
    e = condition(cx, e);
    if (e == Bad)
      return Bad;
    if (cx.node(e).is(NodeKind::IntConst) || cx.node(e).is(NodeKind::FloatConst))
      return foldedWith(cx, constant(cx, isZero(cx, e), u.types.intType(), loc), e);
    return add(cx, NodeKind::LogicalNot, u.types.intType(), loc, e);
  }
  bool is_valid = type->isVector()   ? op != Tok::Tilde || type.element()->isInteger()
                  : op == Tok::Tilde ? type->isInteger() || type->isComplex()
                                     : type->isArithmetic();
  if (!is_valid)
    return cx.fail(loc, "invalid argument type '" + u.print(type) + "' to unary expression");
  e = promote(cx, e);
  if (e == Bad)
    return Bad;
  type = cx.typeOf(e);
  if (op == Tok::Plus)
    return withoutBitField(cx, e);
  if (op == Tok::Tilde && type->isComplex())
    return add(cx, NodeKind::Conj, type, loc, e);
  const Int value = isIntConst(cx, e) ? cx.node(e).int_value : 0;
  const bool is_overflow =
      u.constants.checks_overflow && op == Tok::Minus && value && isSigned(type) && hir::wrap(-value, type) == value;
  if (isIntConst(cx, e) && !is_overflow) {
    NodeId r = constant(cx, op == Tok::Minus ? -cx.node(e).int_value : ~cx.node(e).int_value, type, loc);
    cx.node(r).flags = cx.node(e).flags & Node::Folded;
    return r;
  }
  if (cx.node(e).is(NodeKind::FloatConst))
    return floatConstant(cx, SoftFloat(formatOf(type)).negate(cx.node(e).int_value), type, loc);
  if (op == Tok::Minus && cx.node(e).is(NodeKind::MakeComplex))
    return add(cx, NodeKind::MakeComplex, type, loc, unary(cx, op, cx.node(e).a, loc),
               unary(cx, op, cx.node(e).b, loc));
  return add(cx, op == Tok::Minus ? NodeKind::Neg : NodeKind::Not, type, loc, e);
}

NodeId Nodes::addressOf(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  if (n.type->isFunction() && n.is(NodeKind::Deref))
    return cx.typeOf(n.a)->isPointer() ? n.a : cast(cx, n.a, u.types.pointerTo(n.type));
  if (n.type->isFunction())
    return add(cx, NodeKind::Decay, u.types.pointerTo(n.type), loc, e);
  if (n.is(NodeKind::Deref))
    return cx.typeOf(n.a)->isPointer() && n.type == cx.typeOf(n.a).element() ? n.a
                                                                             : cast(cx, n.a, u.types.pointerTo(n.type));
  const Field *f = n.is(NodeKind::Member) ? as<Field>(n.decl) : nullptr;
  if (!n.isLValue() || n.is(NodeKind::Element) || (f && f->is_bit_field))
    return cx.fail(loc, n.is(NodeKind::Element) ? "address of vector element requested"
                        : f && f->is_bit_field  ? "address of bit-field requested"
                                                : "cannot take the address of this expression");
  return add(cx, NodeKind::AddressOf, u.types.pointerTo(n.type), loc, e);
}

NodeId Nodes::dereference(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  QualType type = cx.typeOf(e);
  if (!type->isPointer())
    return cx.fail(loc, "indirection requires pointer operand ('" + u.print(type) + "' invalid)");
  if (isCXX() && type.element()->isVoid())
    return cx.fail(loc, "indirection not permitted on operand of type '" + u.print(type) + "'");
  NodeId r = add(cx, NodeKind::Deref, type.element(), loc, e);
  cx.node(r).flags = Node::LValue;
  return r;
}

NodeId Nodes::subscript(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  if (cx.typeOf(a)->isVector()) {
    b = rvalue(cx, b);
    if (b == Bad)
      return Bad;
    if (!cx.typeOf(b)->isInteger())
      return cx.fail(loc, "the subscript of a vector is not an integer");
    QualType vector = cx.typeOf(a);
    NodeId r = add(cx, NodeKind::Element, u.types.qualified(vector.element(), vector.quals()), loc, a,
                   cast(cx, b, u.types.get(TypeKind::Long)));
    cx.node(r).flags = cx.node(a).flags & (Node::LValue | Node::XValue);
    return r;
  }
  // As in gcc, an array in a register has elements.
  auto value_of = [&](NodeId e) { return cx.typeOf(e)->isArray() ? decay(cx, e) : rvalue(cx, e); };
  a = value_of(a), b = value_of(b);
  if (anyBad(a, b))
    return Bad;
  const bool is_swapped = cx.typeOf(a)->isInteger();
  if (is_swapped)
    std::swap(a, b);
  const QualType index = cx.typeOf(b);
  if (!cx.typeOf(a)->isPointer() || !index->isInteger() || (index->isEnum() && index->enumeration->is_scoped))
    return cx.fail(loc, cx.typeOf(a)->isPointer() ? "array subscript is not an integer"
                                                  : "subscripted value is not an array, pointer, or vector");
  if (cx.typeOf(a).element()->isFunction())
    return cx.fail(loc, "subscript of pointer to function type '" + u.print(cx.typeOf(a).element()) + "'");
  const NodeId p = pointerAdd(cx, a, b, false, loc, is_swapped);
  if (p != Bad && cx.node(p).is(NodeKind::PointerAdd))
    cx.node(p).flags |= Node::Subscript;
  return dereference(cx, p, loc);
}

bool Nodes::findField(const Record &r, const Identifier *name, SmallVectorImpl<const Field *> &path) {
  for (const Field *f : r.fields)
    if (f->name == name) {
      path.push_back(f);
      return true;
    }
  for (const Field *f : r.fields)
    if (f->is_anonymous) {
      path.push_back(f);
      if (findField(*f->type->record, name, path))
        return true;
      path.pop_back();
    }
  return false;
}

NodeId Nodes::member(const Cx &cx, NodeId base, const Field *f, SourceLoc loc) {
  if (base == Bad)
    return Bad;
  const unsigned quals = cx.typeOf(base).quals() & ~(f->is_mutable ? unsigned(QualType::Const) : 0);
  const QualType type = f->type->isReference() ? f->type : u.types.qualified(f->type, quals);
  NodeId r = add(cx, NodeKind::Member, type, loc, base);
  cx.node(r).decl = f;
  cx.node(r).flags = cx.node(base).flags & (Node::LValue | Node::XValue);
  return r;
}

NodeId Nodes::member(const Cx &cx, NodeId e, Identifier *name, bool is_arrow, SourceLoc loc) {
  if (is_arrow)
    e = dereference(cx, rvalue(cx, e), loc);
  if (e == Bad)
    return Bad;
  QualType type = cx.typeOf(e);
  if (type->isVector() && type->is_ext)
    return vectorComponents(cx, e, name, loc);
  if (!type->isRecord())
    return cx.fail(loc, "member reference base type '" + u.print(type) + "' is not a structure or union");
  if (!requireComplete(cx, type, loc, "member access into incomplete type"))
    return Bad;
  SmallVector<const Field *> path;
  if (!findField(*type->record, name, path))
    return cx.follow(loc, "no member named '" + std::string(name->name) + "' in '" + u.print(type) + "'", {name, type},
                     /*is_lookup=*/true);
  u.operators.checkAvailable(cx, *path.back(), loc);
  if (u.references)
    u.references->choose(cx, loc, *path.back());
  for (const Field *f : path)
    e = member(cx, e, f, loc);
  return e;
}

//===----------------------------------------------------------------------===//
// Assignment, conditional expression
//===----------------------------------------------------------------------===//

// Clang's rule for vectors; the rest is checked where 1 is added.
bool Nodes::checkIncrement(const Cx &cx, NodeId e, Tok op, SourceLoc loc) {
  if (e == Bad)
    return false;
  if (!cx.typeOf(e)->isVector())
    return true;
  return cx.failTo(loc, std::string("cannot ") + (op == Tok::PlusPlus ? "increment" : "decrement") +
                            " value of type '" + u.print(cx.typeOf(e)) + "'");
}

// The name in a structured binding whose object has the name "DC1a1bE".
static std::string_view nameInBinding(std::string_view names, uint64_t index) {
  names.remove_prefix(2);
  while (true) {
    size_t size = 0, digits = 0;
    while (digits != names.size() && names[digits] >= '0' && names[digits] <= '9')
      size = size * 10 + (names[digits++] - '0');
    if (!digits || size > names.size() - digits)
      return {};
    if (!index--)
      return names.substr(digits, size);
    names.remove_prefix(digits + size);
  }
}

// The first const member of an object of the type `r`, those of its members behind its own.
static const Field *constMember(const Record &r, bool &is_nested) {
  SmallVector<const Record *> records;
  records.push_back(&r);
  for (size_t i = 0; i != records.size(); ++i)
    for (const Field *f : records[i]->fields) {
      if (Classes::isTopConst(f->type))
        return is_nested = i, f;
      if (const QualType t = elementOf(f->type);
          t->isRecord() && std::ranges::find(records, t->record) == records.end())
        records.push_back(t->record);
    }
  return nullptr;
}

// The message for an assignment to `e`, which is const: like clang it tells what makes it so.
std::string Nodes::whyConst(const Cx &cx, NodeId e) const {
  auto named = [](std::string_view what, const Decl &d) {
    return "cannot assign to " + std::string(what) + " '" + std::string(d.name ? d.name->name : "") + "' with ";
  };
  auto in_method = [&] {
    const Function *f = cx.function();
    for (const BodyState::Lambda *l = cx.state->lambda; l; l = l->outer_cx->state->lambda)
      f = l->outer_cx->function();
    return "cannot assign to non-static data member within const member function '" + u.operators.nameOf(*f) + "'";
  };
  if (const Node &n = cx.node(e); !n.type.isConst()) {
    bool is_nested = false;
    if (const Field *f = constMember(*n.type->record, is_nested))
      return (n.is(NodeKind::DeclRef)  ? named("variable", *n.decl)
              : n.is(NodeKind::Member) ? named("non-static data member", *n.decl)
                                       : "cannot assign to lvalue with ") +
             (is_nested ? "nested " : "") + "const-qualified data member '" +
             std::string(f->name ? f->name->name : "") + "'";
  }
  // Behind "->" it is what a pointer points to that is const.
  bool is_arrow = false;
  auto is_const = [&](QualType type) {
    if (type->isReference())
      type = type.element();
    return Classes::isTopConst(is_arrow && type->isPointer() ? type.element() : type);
  };
  auto with_type = [&](QualType type) { return "const-qualified type '" + u.print(type) + "'"; };
  const std::string generic = "read-only variable is not assignable";
  // The type and number of a name of a structured binding, whose object is still to be found.
  QualType bound;
  uint64_t index = 0;
  for (NodeId at = e;;) {
    const Node &n = cx.node(at);
    if (n.flags & Node::Binding && (n.is(NodeKind::Member) || n.is(NodeKind::Deref) || n.is(NodeKind::Element))) {
      if (!is_const(n.type))
        break;
      bound = n.type;
    }
    if (n.is(NodeKind::Load) || n.is(NodeKind::Decay) || n.is(NodeKind::ToBase) || n.is(NodeKind::Element) ||
        (n.is(NodeKind::Cast) && n.flags & Node::Implicit)) {
      index = n.is(NodeKind::Element) && cx.node(n.b).is(NodeKind::IntConst) ? uint64_t(cx.node(n.b).int_value) : index;
      at = n.a;
    } else if (n.is(NodeKind::Member)) {
      const auto &f = *as<Field>(n.decl);
      // In a template that is no instance, the object has no record.
      const Record &r = cx.typeOf(n.a)->isRecord() ? *cx.typeOf(n.a)->record : *as<Record>(f.scope->owner);
      if (r.is_lambda) {
        // It stands for a variable or for "this".
        if (is_const(f.type))
          return f.name->name == "this"
                     ? in_method()
                     : named("variable", f) + with_type(f.type->isReference() ? f.type.element() : f.type);
        if (at == e)
          return "cannot assign to a variable captured by copy in a non-mutable lambda";
        break;
      }
      if (f.is_mutable && !bound)
        break;
      if (!bound && is_const(f.type))
        return named("non-static data member", f) + with_type(f.type);
      index = std::count_if(r.fields.begin(), r.fields.begin() + f.index,
                            [](const Field *other) { return other->name || other->is_anonymous; });
      NodeId whole = n.a;
      while (cx.node(whole).is(NodeKind::ToBase))
        whole = cx.node(whole).a;
      const Node &object = cx.node(whole);
      is_arrow = object.is(NodeKind::Deref) && !cx.typeOf(object.a)->isReference() &&
                 !cx.node(object.a).is(NodeKind::PointerAdd);
      at = is_arrow ? object.a : whole;
    } else if (n.is(NodeKind::Deref) && cx.typeOf(n.a)->isReference()) {
      at = n.a;
    } else if (n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::PointerAdd)) {
      const Node &sum = cx.node(n.a);
      index = cx.node(sum.b).is(NodeKind::IntConst) ? uint64_t(cx.node(sum.b).int_value) : 0;
      at = sum.a, is_arrow = false;
    } else if (n.is(NodeKind::Call)) {
      const Node &callee = cx.node(n.a), &f = callee.is(NodeKind::Decay) ? cx.node(callee.a) : callee;
      if (!f.is(NodeKind::DeclRef) || !is_const(f.decl->type.element()))
        break;
      return "cannot assign to return value because function '" + u.operators.nameOf(*f.decl) +
             "' returns a const value";
    } else if (n.is(NodeKind::Comma) && cx.node(n.b).is(NodeKind::DeclRef) &&
               cx.node(n.b).decl->kind == DeclKind::Variable && as<Variable>(cx.node(n.b).decl)->is_static_member) {
      // object.member
      return named("static data member", *cx.node(n.b).decl) + with_type(cx.node(n.b).decl->type);
    } else if (n.is(NodeKind::DeclRef)) {
      if (const Function *const f = cx.function(); f && n.decl == f->this_param)
        return is_const(n.decl->type) ? in_method() : generic;
      if (bound && n.decl->name && n.decl->name->name.starts_with("DC"))
        return "cannot assign to variable '" +
               std::string(nameInBinding(n.decl->name->name, as<Variable>(n.decl)->rare->nameOfPart(index))) +
               "' with " + with_type(bound);
      if (n.decl->kind != DeclKind::Variable || !is_const(n.decl->type))
        break;
      return named("variable", *n.decl) + with_type(n.decl->type);
    } else {
      break;
    }
  }
  return generic;
}

bool Nodes::checkAssignable(const Cx &cx, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return false;
  const Node &n = cx.node(e);
  if (!n.isLValue() || n.isXValue() || n.type->isFunction() || n.type->isArray() || n.type->isVoid())
    return cx.failTo(loc, "expression is not assignable");
  if (n.type.isConst() || (n.type->isRecord() && n.type->record->has_const_field))
    return cx.failTo(loc, whyConst(cx, e));
  return requireComplete(cx, n.type, loc);
}

static bool isComponents(const Node &n) { return n.is(NodeKind::BuiltinCall) && (n.flags & Node::Components); }

NodeId Nodes::assign(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  if (isComponents(cx.node(a)))
    return assignComponents(cx, NodeKind::Assign, a, b, loc);
  if (!checkAssignable(cx, a, loc))
    return Bad;
  b = convert(cx, b, cx.typeOf(a), "assigning to");
  QualType type = cx.typeOf(a)->kind == TypeKind::Atomic ? cx.typeOf(a).element() : cx.typeOf(a);
  return add(cx, NodeKind::Assign, type.unqualified(), loc, a, b);
}

NodeId Nodes::compoundAssign(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc, bool is_postfix) {
  if (anyBad(a, b))
    return Bad;
  if (isComponents(cx.node(a)))
    return assignComponents(cx, op, a, b, loc);
  if (!checkAssignable(cx, a, loc))
    return Bad;
  b = rvalue(cx, b);
  if (b == Bad)
    return Bad;
  // A number gets the type of the elements, not a promotion. The count of a shift can have more bits than they, and
  // vectorBinary refuses a floating-point number for an operator on integers.
  const bool is_shift = op == NodeKind::Shl || op == NodeKind::Shr;
  if (cx.typeOf(a)->isVector() && !cx.typeOf(b)->isVector() && !is_shift &&
      (cx.typeOf(b)->isInteger() || !isForIntegers(op))) {
    if (NodeId vector = a; !matchVectors(cx, vector, b, loc, /*is_compound=*/true))
      return Bad;
    b = cx.node(b).a;
  }
  QualType type = cx.typeOf(a)->kind == TypeKind::Atomic ? cx.typeOf(a).element() : cx.typeOf(a);
  type = type.unqualified();
  NodeId old = opaque(cx, type, loc);
  if (cx.node(a).is(NodeKind::Member))
    if (const Field *f = as<Field>(cx.node(a).decl); f->is_bit_field)
      cx.node(old).extra = f->bit_width;
  // A constant needs no evaluation before.
  NodeId operand = NodeId::None, right = b;
  if (!cx.node(b).is(NodeKind::IntConst) && !cx.node(b).is(NodeKind::FloatConst)) {
    operand = b;
    right = opaque(cx, cx.typeOf(b), loc);
    if (QualType promoted = promotedType(cx, b);
        cx.typeOf(b)->isInteger() && !type->isVector() && promoted->canonical != cx.typeOf(b)->canonical) {
      operand = cast(cx, b, promoted);
      cx.node(right).type = promoted;
    }
  }
  NodeId value = binary(cx, op, old, right, loc);
  value = convert(cx, value, type, "assigning to");
  NodeId r = add(cx, NodeKind::Update, type, loc, a, operand, value, old);
  if (is_postfix && r != Bad)
    cx.node(r).flags |= Node::Postfix;
  return r;
}

QualType Nodes::conditionalType(const Cx &cx, NodeId &a, NodeId &b, SourceLoc loc) {
  if (anyBad(a, b))
    return {};
  QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  if (ta->isVector() || tb->isVector()) {
    if (!matchVectors(cx, a, b, loc))
      return a = Bad, QualType();
    ta = cx.typeOf(a).unqualified(), tb = cx.typeOf(b);
    if (sizeOf(ta) != sizeOf(tb))
      return {};
    if (ta->canonical != tb->canonical)
      b = add(cx, NodeKind::BitCast, ta, loc, b);
    return ta;
  }
  if (ta->isArithmetic() && tb->isArithmetic()) {
    if (ta->canonical == tb->canonical && !ta->isInteger())
      return ta.unqualified();
    QualType type = usualArithmetic(cx, a, b);
    if (!type)
      return {};
    // Here a real number becomes a complex one.
    a = cast(cx, a, type), b = cast(cx, b, type);
    return type;
  }
  if (ta->isVoid() || tb->isVoid()) {
    a = toVoid(cx, a), b = toVoid(cx, b);
    return u.types.voidType();
  }
  if (ta->isRecord())
    return u.types.areCompatible(ta, tb) ? ta.unqualified() : QualType();
  // C23: 0 is a null pointer constant only for a pointer.
  if (!isCXX() && (ta->kind == TypeKind::NullPtr ? tb->isInteger() : tb->kind == TypeKind::NullPtr && ta->isInteger()))
    return {};
  QualType type;
  if (ta->isPointerLike() && isNullConstant(cx, b) && !(isNullConstant(cx, a) && tb->isPointer())) {
    type = ta;
  } else if (tb->isPointerLike() && isNullConstant(cx, a)) {
    type = tb;
  } else if (ta->isPointer() && tb->isPointer()) {
    const QualType pa = ta.element(), pb = tb.element();
    unsigned quals = elementOf(pa).quals() | elementOf(pb).quals();
    QualType common = u.types.composite(u.types.unqualified(pa), u.types.unqualified(pb));
    if (!common) {
      // clang warns about types that do not agree, or a function and void, and uses void *.
      if (!(pa->isVoid() && !pb->isFunction()) && !(pb->isVoid() && !pa->isFunction()))
        quals = 0;
      // [C17 6.7.3]/9: only the elements of an array are qualified; since C23, also the array.
      else if (u.options.lang.standard < LangOptions::C23)
        quals = pa.quals() | pb.quals();
      common = u.types.voidType();
    }
    type = u.types.pointerTo(u.types.qualified(common, quals));
  } else if (ta->isPointer() && tb->isInteger()) {
    type = ta;
  } else if (ta->isInteger() && tb->isPointer()) {
    type = tb;
  } else {
    return {};
  }
  type = type.unqualified();
  a = cast(cx, a, type), b = cast(cx, b, type);
  return type;
}

NodeId Nodes::conditional(const Cx &cx, NodeId c, NodeId a, NodeId b, SourceLoc loc) {
  c = rvalue(cx, c), a = rvalue(cx, a), b = rvalue(cx, b);
  if (anyBad(c, a, b))
    return Bad;
  if (cx.typeOf(c)->isVector() && cx.typeOf(c)->is_ext)
    return vectorConditional(cx, c, a, b, loc);
  c = condition(cx, c);
  QualType type = conditionalType(cx, a, b, loc);
  if (anyBad(c, a, b))
    return Bad;
  if (!type)
    return cx.fail(loc,
                   "incompatible operand types ('" + u.print(cx.typeOf(a)) + "' and '" + u.print(cx.typeOf(b)) + "')");
  if (cx.node(c).is(NodeKind::IntConst) || cx.node(c).is(NodeKind::FloatConst)) {
    a = withoutBitField(cx, a), b = withoutBitField(cx, b);
    return isZero(cx, c) ? foldedWith(cx, foldedWith(cx, b, c), a) : foldedWith(cx, foldedWith(cx, a, c), b);
  }
  return add(cx, NodeKind::Conditional, type, loc, c, a, b);
}

NodeId Nodes::conditionalOrValue(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  // In C++, this is only for vectors: Operators::conditionalOrObject.
  if (cx.typeOf(a)->isVector() && (isCXX() || cx.typeOf(a)->is_ext)) {
    a = rvalue(cx, a);
    return vectorConditional(cx, a, a, b, loc);
  }
  a = condition(cx, a), b = rvalue(cx, b);
  if (anyBad(a, b))
    return Bad;
  // The value is evaluated once and used twice.
  NodeId value = opaque(cx, cx.typeOf(a), loc);
  cx.node(value).extra = bitWidthOf(cx, a);
  if (isIntConst(cx, a))
    value = a;
  NodeId test = value;
  QualType type = conditionalType(cx, value, b, loc);
  if (anyBad(value, b))
    return Bad;
  if (!type)
    return cx.fail(loc,
                   "incompatible operand types ('" + u.print(cx.typeOf(a)) + "' and '" + u.print(cx.typeOf(b)) + "')");
  if (isIntConst(cx, a))
    return isZero(cx, a) ? withoutBitField(cx, b) : value;
  // The value as the result, with the opaque node inside.
  NodeId r = add(cx, NodeKind::ConditionalOrValue, type, loc, a, b, value, test);
  return r;
}

//===----------------------------------------------------------------------===//
// Calls, sizes
//===----------------------------------------------------------------------===//

NodeId Nodes::callNode(const Cx &cx, NodeId callee, QualType result, std::span<const NodeId> args, SourceLoc loc) {
  if (std::ranges::find(args, Bad) != args.end())
    return Bad;
  uint32_t first = cx.body().lists.extend(args.size());
  std::copy(args.begin(), args.end(), cx.body().lists.begin() + first);
  return add(cx, NodeKind::Call, result.unqualified(), loc, callee, NodeId(first), NodeId(args.size()));
}

NodeId Nodes::call(const Cx &cx, NodeId callee, SmallVector<NodeId> &args, SourceLoc loc) {
  if (callee == Bad || std::ranges::find(args, Bad) != args.end())
    return Bad;
  const Fn *sized = nullptr;
  if (cx.node(callee).is(NodeKind::DeclRef) && cx.node(callee).decl->kind == DeclKind::Function) {
    auto *f = as<Function>(cx.node(callee).decl);
    sized = as<Fn>(f)->numSizes() ? as<Fn>(f) : nullptr;
    if (u.builtins.isKnown(cx, *f)) {
      NodeId r = u.builtins.builtinCall(cx, f->builtin, args, loc);
      if (r != NodeId::None)
        return r;
    }
    cx.node(callee).type = f->type;
  }
  callee = rvalue(cx, callee);
  if (callee == Bad)
    return Bad;
  QualType type = cx.typeOf(callee);
  if (!type->isPointer() || !type.element()->isFunction())
    return cx.fail(loc, "called object type '" + u.print(type) + "' is not a function or function pointer");
  QualType f = type.element();
  const size_t num_params = f->params.size() - (sized ? sized->numSizes() : 0);
  if (f->has_prototype && (args.size() < num_params || (args.size() > num_params && !f->is_variadic)))
    return cx.fail(loc, "wrong number of arguments: expected " + std::to_string(num_params) + ", have " +
                            std::to_string(args.size()));
  for (size_t i = 0; i != args.size(); ++i) {
    // With the attributes of the parameter types: they may align a copy.
    if (i < num_params) {
      args[i] =
          convert(cx, args[i], type.element().raw()->params.size() > i ? type.element().raw()->params[i] : f->params[i],
                  "passing to a parameter of type");
      if (args[i] == Bad)
        return Bad;
      continue;
    }
    NodeId a = rvalue(cx, args[i]);
    if (a == Bad)
      return Bad;
    if (cx.typeOf(a)->isInteger())
      a = promote(cx, a);
    else if (cx.typeOf(a)->isFloat() && cx.typeOf(a)->kind <= TypeKind::Float)
      a = cast(cx, a, u.types.get(TypeKind::Double));
    else if (cx.typeOf(a)->isVoid() || !requireComplete(cx, cx.typeOf(a), cx.locOf(a)))
      return cx.fail(cx.locOf(a), "argument type '" + u.print(cx.typeOf(a)) + "' is incomplete");
    args[i] = a;
  }
  if (sized) {
    const SmallVector<NodeId> variadic(args.begin() + num_params, args.end());
    args.resize(num_params);
    if (!u.builtins.addObjectSizes(cx, *sized, args, 0, loc))
      return Bad;
    args.insert(args.end(), variadic.begin(), variadic.end());
  }
  QualType result = f.element();
  if (!result->isVoid() && !requireCompleteResult(cx, callee, result, loc))
    return Bad;
  return callNode(cx, callee, result, args, loc);
}

NodeId Nodes::countOf(const Cx &cx, QualType array, SourceLoc loc) {
  // [*] has no count, and what is computed from it is no constant.
  if (array->is_variable && !array->size_variable) {
    const NodeId one = constant(cx, 1, u.types.sizeType(), loc);
    return add(cx, NodeKind::Comma, u.types.sizeType(), loc, one, one);
  }
  return array->is_variable ? rvalue(cx, u.operators.nameVariable(cx, *array->size_variable, loc))
                            : constant(cx, array->count, u.types.sizeType(), loc);
}

NodeId Nodes::sizeOfNode(const Cx &cx, QualType type, SourceLoc loc) {
  if (!isVariable(type)) {
    if (type->isVoid() || type->isFunction())
      return constant(cx, 1, u.types.sizeType(), loc);
    return requireComplete(cx, type, loc, "invalid application of 'sizeof' to an incomplete type")
               ? constant(cx, sizeOf(type), u.types.sizeType(), loc)
               : Bad;
  }
  NodeId element = sizeOfNode(cx, type.element(), loc);
  return arithmetic(cx, NodeKind::Mul, countOf(cx, type, loc), element, u.types.sizeType(), loc);
}
} // namespace lamvil::front
