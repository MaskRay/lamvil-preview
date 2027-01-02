//===- Types.cpp - From trees to types ------------------------------------===//
#include "Front/Unit.h"
#include "Support/X86Features.h"
#include <charconv>

namespace lamvil::front {
// Expressions need a body, also where a type is read outside of one.
static Cx withState(const Cx &cx, Scratch &scratch) {
  Cx c = cx;
  if (!c.state)
    c.state = &scratch.state;
  return c;
}

QualType Types::adjustParameter(QualType t) {
  // With `template <class T, class> using First = T;`, First<const int, U> is dependent.
  const QualType target = Templates::targetOfAlias(t);
  if (target->isArray())
    return u.types.pointerTo(u.types.qualified(target.element(), target.quals()));
  return target->isFunction() ? u.types.pointerTo(target) : target.quals() != t.quals() ? target : t;
}

Class *Types::classOf(QualType t) {
  if (t->isRecord())
    return as<Class>(t->record);
  if (t->kind == TypeKind::TemplateId && t->decl->kind == DeclKind::Template) {
    Tmpl &tmpl = u.templates.templateOf(*t->decl);
    if (tmpl.template_kind == Template::Class)
      return &u.templates.openClass(tmpl);
  }
  return nullptr;
}

QualType Types::ofDecl(const Cx &cx, Decl *d) {
  d = targetOf(d);
  if (!d)
    return {};
  switch (d->kind) {
  case DeclKind::Record:
  case DeclKind::Enum:
    return d->type;
  case DeclKind::Typedef:
    // Only one that a tree declares can have no type yet.
    if (d->type || u.decls.typed(as<Alias>(*d)) || cx.failed())
      return d->type;
    cx.follow(d->loc, "the type of '" + std::string(d->name ? d->name->name : "") + "' has an error");
    return d->type;
  default:
    return {};
  }
}

//===----------------------------------------------------------------------===//
// Names
//===----------------------------------------------------------------------===//

// What messages call a typedef or template. `d`: null for a type that the compiler declares, such as __int128_t.
const char *Types::kindOf(const DeclTree *d) const {
  const DeclTree *const pattern = d && d->kind == DeclTreeKind::Template ? as<TemplateTree>(d)->pattern : nullptr;
  if (d && d->kind == DeclTreeKind::Template)
    return pattern && pattern->kind == DeclTreeKind::Typedef ? "alias template" : "template";
  return d && u.tokens[d->base + d->extent.first].is(Tok::Using) ? "type alias" : "typedef";
}

// Why `key` in struct A a; does not fit to the declaration `d` of A, or "". `has_args`: a template is named with them.
std::string Types::tagError(const DeclTree *d, Tok key, bool has_args) const {
  const DeclTree *const of = d && d->kind == DeclTreeKind::Template ? as<TemplateTree>(d)->pattern : d;
  if (!of || !of->name)
    return {};
  const std::string name = "'" + std::string(of->name->name) + "'";
  if (of->kind == DeclTreeKind::Typedef || (of->kind == DeclTreeKind::Class && of != d && !has_args))
    return kindOf(d) + (" " + name) + " cannot be referenced with the '" + spelling(key) + "' specifier";
  auto kind = [](Tok k) { return k == Tok::Union || k == Tok::Enum ? k : Tok::Class; };
  const bool fits = of->kind == DeclTreeKind::Class  ? kind(as<ClassTree>(of)->key) == kind(key)
                    : of->kind == DeclTreeKind::Enum ? key == Tok::Enum
                                                     : true;
  return fits ? "" : "use of " + name + wrong_tag;
}

QualType Types::ofName(const Cx &cx, const NameTree &n, bool only_types) {
  if (!n.id)
    return n.scope_type() ? of(cx, *n.scope_type()) : n.scope() ? ofName(cx, *n.scope()) : QualType();
  const SourceLoc loc = cx.loc(n.extent);
  auto word = [&] { return "'" + std::string(n.id->name) + "'"; };
  Decl *d = nullptr;
  if (n.symbol && (n.symbol->kind == SymbolKind::TypeParam || n.symbol->kind == SymbolKind::TemplateParam)) {
    TemplateArg a;
    if (!u.templates.argOfParam(cx, *n.symbol, a))
      return cx.fail(loc, "the template parameter " + word() + " stands for no type here"), QualType();
    if (a.kind == TemplateArg::Type)
      return a.type;
    if (a.kind != TemplateArg::Template)
      return cx.fail(loc, word() + " does not name a type"), QualType();
    d = const_cast<Decl *>(a.decl);
  } else {
    QualType scope;
    if (!u.lookup.isBound(cx, n) && !u.lookup.scopeType(cx, n, scope))
      return {};
    const Class *const open = scope && scope->is_dependent ? u.lookup.openClassIn(cx, scope) : nullptr;
    auto of_instance = [&] {
      ArgList args;
      return n.has_args && !u.templates.argsOf(cx, n.args(), args) ? QualType()
                                                                   : u.types.dependentName(scope.unqualified(), n.id, args);
    };
    if (scope && scope->is_dependent && !open)
      return of_instance();
    // The type around it may be private, or name something private.
    if (const NameTree *o = n.scope(); o && !scope && o->symbol) {
      const bool is_member = o->symbol->scope && o->symbol->scope->kind == Scope::Class;
      if (QualType around; (is_member || o->has_args) && !u.lookup.scopeType(cx, n, around))
        return {};
    }
    d = u.lookup.findType(cx, n, scope, only_types || n.op != Tok::Eof);
    if (!d && !cx.failed() && open && Lookup::hasOpenBase(*open))
      return of_instance();
    if (!d && u.isBroken(n.id))
      return cx.follow(loc, {}), QualType();
    if (!d && !cx.failed() && scope && !u.lookup.checkScope(cx, n, scope))
      return {};
    if (!d && !cx.failed() && !n.isQualified() && n.local_class())
      return cx.fail(loc, "use of undeclared identifier " + word()), QualType();
    if (!d && !cx.failed())
      cx.follow(loc,
                std::string("no ") + (n.op == Tok::Eof ? "type" : spelling(n.op)) + " named " + word() +
                    (scope ? " in '" + u.print(scope) + "'" : ""),
                {scope}, /*is_lookup=*/true);
    if (!d)
      return {};
    const bool is_injected = n.symbol && n.symbol->is_injected && d->kind == DeclKind::Record;
    const Class *const of = is_injected ? as<Class>(d) : Templates::classAround(d->scope);
    // What is public in a private base is private, and a using-declaration can make it private, too.
    const ClassTree *const definition = of && of->tree ? of->tree->definition : nullptr;
    if (d->access != Access::Public || (of && of->is_hidden_base) || (definition && definition->has_hidden_member)) {
      QualType owner = scope;
      if (n.isQualified() && !owner && !u.lookup.scopeType(cx, n, owner))
        return {};
      if (!u.operators.checkNamedType(cx, *d, loc, owner && owner->isRecord() ? owner->record : nullptr, is_injected))
        return {};
    }
  }
  Decl *const target = targetOf(d);
  // struct T::A
  if (n.op != Tok::Eof)
    if (const std::string message = tagError(treeOf(*target), n.op, n.has_args); !message.empty())
      return cx.fail(message.starts_with("use of") ? cx.base[n.extent.first - 1].loc : loc, message), QualType();
  // Inside of itself the name of a class is that of its template, too.
  Tmpl *t = target->kind == DeclKind::Template ? as<Tmpl>(target) : nullptr;
  if (!t && n.has_args && target->kind == DeclKind::Record)
    t = as<Class>(target)->tmpl;
  if (t && t->primary)
    t = &u.templates.templateOf(*t->primary);
  if (!t) {
    const QualType type = ofDecl(cx, target);
    if (type)
      u.operators.checkAvailable(cx, *target, loc);
    else if (!cx.failed())
      cx.fail(loc, word() + " does not name a type");
    return type;
  }
  if (!n.has_args)
    return u.types.templateId(t, {});
  ArgList args;
  if (!u.templates.argsOf(cx, n.args(), args, t) || (n.symbol && n.symbol->kind == SymbolKind::TemplateParam &&
                                                     !u.templates.completeForParam(cx, *n.symbol, *t, args)))
    return {};
  const QualType type = u.templates.typeOf(cx, *t, args, loc);
  if (type && type->isRecord())
    u.operators.checkAvailable(cx, *type->record, loc);
  return type;
}

//===----------------------------------------------------------------------===//
// Trees
//===----------------------------------------------------------------------===//

// For typeof_unqual, which also takes _Atomic off, but not off elements.
static QualType unqualifiedAtomic(TypeTable &types, QualType t) {
  return t->kind == TypeKind::Atomic ? t.element().unqualified() : types.unqualified(t);
}

static const Variable *sizeVariableOf(QualType type) {
  for (; type; type = type.element()) {
    if (type->isArray() && type->is_variable && type->size_variable)
      return type->size_variable;
    if (!type->isArray() && !type->isPointer() && !type->isReference())
      break;
  }
  return nullptr;
}

bool Types::checkLocalVLA(const Cx &cx, QualType type, SourceLoc loc) {
  const Variable *v = sizeVariableOf(type);
  if (!v || !v->function || (cx.state && v->function == cx.function()))
    return true;
  bool in_local_class = false;
  for (const Env *e = cx.env; e; e = e->outer) {
    if (e->kind == Env::OfFrame && e->frame->function == v->function)
      break;
    if (e->kind == Env::OfClass && !e->cls->is_lambda && e->cls->is_local)
      in_local_class = true;
  }
  if (!in_local_class && cx.access_class && !cx.access_class->is_lambda && cx.access_class->is_local)
    in_local_class = true;
  if (!in_local_class)
    return true;
  return cx.fail(loc, "variably modified type '" + u.print(type) +
                          "' cannot be used in a local class because its size is evaluated in an enclosing function"),
         false;
}

QualType Types::of(const Cx &cx, const TypeTree &t) {
  if (t.known)
    return t.known;
  if (t.mask & HasError)
    return cx.errors->silence(), QualType();
  const uint64_t num_access_checks = u.num_access_checks;
  const QualType type = make(cx, t);
  if (type && !cx.is_unevaluated && cx.state && cx.function() && !checkLocalVLA(cx, type, cx.loc(t.extent)))
    return {};
  // The bound of a variable array is another value each time, and only some instances may be friends of a class.
  if (type && !t.mask && !isVariablyModified(type) && !cx.ignores_access &&
      (!cx.env || u.num_access_checks == num_access_checks))
    t.known = type;
  return type;
}

QualType Types::make(const Cx &cx, const TypeTree &t) {
  const SourceLoc loc = cx.loc(t.extent);
  auto fail = [&](std::string message) { return cx.fail(loc, std::move(message)), QualType(); };
  switch (t.kind) {
  case TypeTreeKind::Auto:
    if (t.name) {
      ArgList args;
      const Tmpl *const constraint = u.templates.conceptOf(cx, *t.name, args);
      return constraint ? u.types.constrainedAuto(t.builtin, constraint, args) : QualType();
    }
    [[fallthrough]];
  case TypeTreeKind::Builtin:
    return u.types.get(t.builtin);
  case TypeTreeKind::BitInt: {
    if (Expressions::isDependent(cx, t.value->mask)) {
      const TemplateArg width = u.encoding.of(cx, *t.value);
      if (width.kind != TemplateArg::Integer)
        return width.kind == TemplateArg::None ? QualType() : u.types.dependentBitInt(width, t.is_unsigned_bit_int);
    }
    Scratch scratch;
    __int128 width;
    if (!u.exprs.constant(withState(cx, scratch), *t.value, width, "the width of a _BitInt"))
      return {};
    if (width < (t.is_unsigned_bit_int ? 1 : 2))
      return fail(t.is_unsigned_bit_int ? "unsigned _BitInt must have a bit size of at least 1"
                                        : "signed _BitInt must have a bit size of at least 2");
    if (width > 128)
      return cx.unsupported(loc, "'_BitInt' of more than 128 bits"), QualType();
    return u.types.bitInt(width, t.is_unsigned_bit_int);
  }
  case TypeTreeKind::Name:
  case TypeTreeKind::Deduced:
    return ofName(cx, *t.name, /*only_types=*/false);
  case TypeTreeKind::Tag: {
    const DeclTree *tree = t.decl;
    Decl *d = tree->symbol ? u.lookup.entityOf(cx, *tree->symbol) : nullptr;
    if (d && d->kind == DeclKind::Template)
      return u.templates.openClass(as<Tmpl>(*d)).type;
    // In C nothing else looks at a structure in a parameter or cast.
    if (d && !u.options.lang.isCXX()) {
      const bool is_enum = tree->kind == DeclTreeKind::Enum;
      const bool is_definition = is_enum ? as<EnumTree>(tree)->is_definition : as<ClassTree>(tree)->is_definition;
      if (is_definition && !(is_enum ? u.decls.complete(as<EnumDecl>(*d)) : u.decls.complete(as<Class>(*d))))
        return {};
      if (Symbol *first = is_enum ? as<EnumTree>(tree)->repeated : as<ClassTree>(tree)->repeated)
        d = u.lookup.entityOf(cx, *first);
    }
    if (d)
      u.operators.checkAvailable(cx, *d, loc);
    return ofDecl(cx, d);
  }
  case TypeTreeKind::Decltype:
  case TypeTreeKind::Typeof: {
    if (Expressions::isDependent(cx, t.mask))
      return u.encoding.typeOf(cx, t);
    Scratch scratch;
    const QualType type = u.exprs.typeOf(withState(cx, scratch), *t.value, t.kind == TypeTreeKind::Decltype);
    return type && t.is_unqualified ? unqualifiedAtomic(u.types, type) : type;
  }
  case TypeTreeKind::PackElement: {
    if (Expressions::isDependent(cx, t.mask))
      return u.encoding.typeOf(cx, t);
    Scratch scratch;
    Cx element = withState(cx, scratch);
    return u.exprs.enterElement(element, *t.element->name, *t.value, loc) ? of(element, *t.element) : QualType();
  }
  case TypeTreeKind::Array:
    // [dcl.array] and C 6.7.7.3: only for the outermost array of a parameter, which is no array type.
    if (t.is_static || t.bracket_quals)
      return fail((t.is_static ? "'static'" : "type qualifier") + std::string(" used in ") +
                  (cx.bounds == Bounds::OfParameter ? "non-outermost array type derivation"
                                                    : "array declarator outside of function prototype"));
    return arrayOf(cx, t);
  case TypeTreeKind::Function: {
    std::vector<Variable *> params;
    std::vector<PackDecl *> packs;
    Frame frame{t.function->tree, cx.state ? cx.function() : nullptr,
                u.arena.array<Decl *>(t.function->tree->num_slots)};
    return ofFunction(cx, t, *u.arena.create<Frame>(frame), /*is_declaration=*/false, params, packs);
  }
  default:
    break;
  }

  const QualType element = of(cx, *t.element);
  if (!element)
    return {};
  // f() const is no type of an object.
  const bool is_method = element->isFunction() && (element->method_quals || element->ref_qualifier);
  if (Initialization::isDeducedClass(element) && t.kind != TypeTreeKind::Qualified)
    return fail(std::string("cannot form ") + (t.kind == TypeTreeKind::Pointer ? "pointer" : "reference") +
                " to deduced class template specialization type");
  switch (t.kind) {
  case TypeTreeKind::Pointer:
    if (element->isReference())
      return fail("'" + u.print(element) + "' declared as a pointer to a reference");
    if (is_method)
      return fail("cannot form a pointer to the function type '" + u.print(element) + "'");
    return u.types.pointerTo(element);
  case TypeTreeKind::LValueReference:
  case TypeTreeKind::RValueReference:
    if (element->isVoid())
      return fail("cannot form a reference to 'void'");
    if (is_method)
      return fail("cannot form a reference to the function type '" + u.print(element) + "'");
    return u.types.referenceTo(element, t.kind == TypeTreeKind::RValueReference);
  case TypeTreeKind::MemberPointer: {
    const QualType of_class = ofName(cx, *t.name);
    if (!of_class)
      return {};
    if (!of_class->isRecord() && !of_class->is_dependent)
      return fail("member pointer refers into non-class type '" + u.print(of_class) + "'");
    if (element->isReference())
      return fail("member pointer declared as a pointer to a reference of type '" + u.print(element) + "'");
    if (element->isVoid())
      return fail("member pointer of a member of type 'void'");
    return u.types.memberPointerTo(element, of_class.unqualified());
  }
  case TypeTreeKind::Qualified: {
    if (t.quals & QualType::Restrict) {
      const QualType pointer = elementOf(element);
      const bool may_have_it = pointer->isPointer() || pointer->isReference() || pointer->isMemberPointer() ||
                               pointer->isFunction() || pointer->is_dependent || u.init.containsAuto(pointer);
      if (!may_have_it || (!pointer->isPointer() && !u.options.lang.isCXX()))
        return fail("restrict requires a pointer or reference ('" + u.print(element) + "' is invalid)");
      if (pointer->isPointer() && !u.options.lang.isCXX() && pointer.element()->isFunction())
        return fail("pointer to function type '" + u.print(pointer.element()) + "' may not be 'restrict' qualified");
    }
    // Those that an alias or a parameter of a template brings to a reference or function mean nothing.
    const QualType type = element->isFunction() ? element : u.types.qualified(element, t.quals);
    Attributes attrs;
    return t.attributes().empty() ? type : withAttributes(cx, type, t.attributes(), attrs);
  }
  case TypeTreeKind::Atomic: {
    if (element->is_dependent)
      return u.encoding.typeOf(cx, t);
    if (element->isAuto()) {
      if (t.is_atomic_specifier)
        return fail(u.options.lang.isCXX() ? "'auto' not allowed here" : "'__auto_type' not allowed here");
      return u.types.atomicOf(element);
    }
    if (element->isFunction())
      return fail("_Atomic cannot be applied to function type '" + u.print(element) + "'");
    if (element->isArray())
      return fail("_Atomic cannot be applied to array type '" + u.print(element) + "'");
    if (element->isReference())
      return fail("_Atomic cannot be applied to reference type '" + u.print(element) + "'");
    if (t.is_atomic_specifier) {
      if (element.quals())
        return fail("_Atomic cannot be applied to qualified type '" + u.print(element) + "'");
      if (element->kind == TypeKind::Atomic)
        return fail("_Atomic cannot be applied to atomic type '" + u.print(element) + "'");
    }
    if (element->isRecord() && !element->record->is_complete)
      u.decls.complete(as<Class>(*element->record));
    else if (element->isEnum() && !element->enumeration->is_complete)
      u.decls.complete(as<EnumDecl>(*element->enumeration));
    if (!isComplete(element))
      return fail("_Atomic cannot be applied to incomplete type '" + u.print(element) + "'");
    if (element->kind == TypeKind::Atomic)
      return element;
    return u.types.qualified(u.types.atomicOf(element.unqualified()), element.quals());
  }
  case TypeTreeKind::Complex:
    return u.types.complexOf(element);
  case TypeTreeKind::TypeofType: {
    const QualType type = element->isReference() ? element.element() : element;
    return t.is_unqualified ? unqualifiedAtomic(u.types, type) : type;
  }
  case TypeTreeKind::Transform:
    return element->is_dependent ? u.encoding.typeOf(cx, t) : u.traits.transform(cx, t.transform, element, loc);
  default:
    return fail("unknown type");
  }
}

// The elements of an array follow each other without space, whatever a typedef says about their alignment.
bool Types::checkElement(const Cx &cx, QualType element, SourceLoc loc) {
  if (element->is_dependent || !isComplete(element) || element->isFunction() || element->isVoid() || !sizeOf(element) ||
      !(sizeOf(element) % alignOf(element)))
    return true;
  auto bytes = [](uint64_t n) { return std::to_string(n) + (n == 1 ? " byte" : " bytes"); };
  return cx.failTo(loc, "size of array element of type '" + u.print(element) + "' (" + bytes(sizeOf(element)) +
                            ") isn't a multiple of its alignment (" + bytes(alignOf(element)) + ")");
}

QualType Types::arrayOf(const Cx &outer, const TypeTree &t, bool is_parameter) {
  Scratch scratch;
  Cx cx = withState(outer, scratch);
  cx.is_discarded |= is_parameter;
  const SourceLoc loc = cx.loc(t.extent);
  auto fail = [&](std::string message) { return cx.fail(loc, std::move(message)), QualType(); };
  SmallVector<NodeId> &sizes = cx.state->pending_sizes;
  const size_t first_size = sizes.size();
  const QualType element = of(cx, *t.element);
  if (!element)
    return {};
  const size_t end_of_element = sizes.size();
  if (Initialization::isDeducedClass(element))
    return fail("cannot form array of deduced class template specialization type");
  if (element->isReference())
    return fail("array of references of type '" + u.print(element) + "'");
  QualType scalar = element;
  while (scalar->isArray() && !scalar->is_unbounded)
    scalar = scalar.element();
  if (element->isFunction() || element->isVoid() ||
      (!element->is_dependent && (!scalar->isRecord() || !u.options.lang.isCXX()) && !u.init.containsAuto(element) &&
       !u.nodes.tryComplete(element) && !isVariable(element)))
    return fail("array has incomplete element type '" + u.print(element) + "'");
  if (!checkElement(cx, element, loc))
    return {};
  if (t.is_star && outer.bounds != Bounds::OfParameter)
    return fail("star modifier used outside of function prototype");
  if (!t.value)
    return t.is_star ? u.types.variableArrayOf(element, nullptr) : u.types.unboundedArrayOf(element);
  if (Expressions::isDependent(cx, t.value->mask)) {
    const TemplateArg bound = u.encoding.of(cx, *t.value);
    if (bound.kind == TemplateArg::Integer && bound.value >= 0)
      return u.types.arrayOf(element, bound.value);
    return bound.kind == TemplateArg::None ? QualType() : u.types.dependentArrayOf(element, bound);
  }
  const bool is_cxx = u.options.lang.isCXX();
  Cx inner = cx;
  if (outer.bounds == Bounds::Folded)
    inner.bounds = Bounds::Plain;
  const uint32_t first_node = cx.body().nodes.size();
  const NodeId size = is_cxx ? u.operators.contextualInteger(cx, u.exprs.check(inner, *t.value))
                             : u.nodes.rvalue(cx, u.exprs.check(inner, *t.value));
  if (size == Bad)
    return {};
  if (!cx.typeOf(size)->isInteger() || (cx.typeOf(size)->isEnum() && cx.typeOf(size)->enumeration->is_scoped))
    return fail("size of array has non-integer type '" + u.print(cx.typeOf(size)) + "'");
  // Extensions make no overload viable.
  const bool is_quiet_instance = cx.is_instance && cx.rejectsExtensions();
  __int128 count = 0;
  const bool is_in_function = outer.state && outer.function();
  auto is_constant_in_c = [&] {
    ConstantValue v;
    if (u.nodes.isIntConst(cx, size))
      return count = cx.node(size).int_value, true;
    return outer.bounds != Bounds::OfParameter && (!is_in_function || outer.bounds == Bounds::Folded) &&
           u.constants.foldInteger(cx, size, v) && (count = v.bits, true);
  };
  const bool is_dep_elem = element->is_dependent || ((t.element->mask & ~UsesFrame) && !(t.value->mask & ~UsesFrame));
  const bool may_fold = !is_quiet_instance && !is_parameter && !is_dep_elem && outer.bounds != Bounds::OfParameter &&
                        outer.bounds != Bounds::Constant && (!is_in_function || outer.bounds == Bounds::Folded);
  if (is_cxx ? (may_fold ? u.constants.foldedInteger(cx, size, count) : u.constants.constantInteger(cx, size, count))
             : is_constant_in_c()) {
    u.operators.markUnevaluated(cx, first_node);
    const bool has_size = !element->is_dependent && !isVariable(element) && isComplete(element);
    if (count < 0)
      return cx.fail(cx.base[t.value->extent.first].loc, t.slot ? "'" + std::string(textOf(cx.base[t.slot - 1])) +
                                                                      "' declared as an array with a negative size"
                                                                : "array size is negative"),
             QualType();
    if (!count && is_quiet_instance)
      return fail("zero-length arrays are not permitted in C++");
    if (count > INT64_MAX / std::max<__int128>(1, has_size ? sizeOf(element) : 1))
      return fail("the array is too large");
    return u.types.arrayOf(element, count);
  }
  if (cx.failed())
    return {};
  if (outer.bounds == Bounds::Constant)
    return u.constants.failTo(cx, loc, "array size is not a constant expression"), QualType();
  // Statements::functionBody evaluates the bound.
  if (is_parameter)
    return is_quiet_instance ? fail("variable length array cannot be formed during template argument deduction")
                             : u.types.unboundedArrayOf(element);
  // That of a prototype has no value.
  if (!is_in_function && outer.bounds == Bounds::OfParameter)
    return is_quiet_instance ? fail("variable length array cannot be formed during template argument deduction")
                             : u.types.variableArrayOf(element, nullptr);
  if (!is_in_function && !is_cxx)
    return fail("variable length array declaration not allowed at file scope");
  if (!is_in_function)
    return u.constants.failTo(cx, t.slot ? cx.base[t.slot - 1].loc : loc,
                              cx.access_class ? "fields must have a constant size: 'variable length array in "
                                                "structure' extension will never be supported"
                                              : "variable length array declaration not allowed at file scope"),
           QualType();
  if (cx.body().coroutine)
    return fail("variable length arrays in a coroutine are not supported");
  Var *v = u.init.createLocal(cx, u.types.sizeType(), nullptr, loc);
  v->function = cx.function();
  sizes.push_back(u.stmts.declareNode(cx, v, u.nodes.cast(cx, size, u.types.sizeType()), loc));
  // "int a[f()][g()]" calls f first, as with clang.
  std::rotate(sizes.begin() + first_size, sizes.begin() + end_of_element, sizes.end());
  return u.types.variableArrayOf(element, v);
}

//===----------------------------------------------------------------------===//
// Functions
//===----------------------------------------------------------------------===//

Var *Types::parameter(const Cx &cx, const ParamTree &p, QualType type, uint32_t index) {
  Var *v = u.create<Var>(DeclKind::Variable, cx.loc(p.extent), p.name, type);
  v->env = cx.env, v->typed = State::Known;
  v->is_local = v->is_parameter = true;
  v->is_object = p.is_object;
  v->storage = p.specifiers ? p.specifiers->storage : Storage::None;
  v->local_number = index, v->list_depth = p.list_depth - 1;
  if (u.unit.written)
    noteWritten(cx, *v, *p.type, type);
  if (Attributes attrs; !p.attributes().empty()) {
    attributesOf(cx, p.attributes(), attrs);
    v->attrs.assign(attrs, u.arena);
  }
  return v;
}

// Whether something in front of the body needs the parameters, or they have more than a type and a name.
static bool needsVariables(const TypeTree &t) {
  return (t.element && (t.element->mask & UsesFrame)) ||
         std::any_of(t.function->params.begin(), t.function->params.end(), [](const ParamTree *p) {
           return p->is_pack || p->is_object || !p->attributes().empty() || (p->type->mask & UsesFrame);
         });
}

// Whether only an instance knows the type: f(T) is no f(void).
static bool isDependentName(const TypeTree &t) {
  const NameTree *const n = t.kind == TypeTreeKind::Name ? t.name : nullptr;
  return n && !n->has_args && (n->symbol ? n->symbol->kind == SymbolKind::TypeParam : (n->mask & ~UsesFrame) != 0);
}

bool Types::meansNoParameters(const ParamTree &only, QualType type) {
  return type->isVoid() && !type.quals() && !isDependentName(*only.type);
}

bool Types::parameters(const Cx &cx, const FunctionTypeTree &f, Frame &frame, bool may_wait,
                       std::vector<Variable *> &params, std::vector<PackDecl *> &packs,
                       SmallVectorImpl<QualType> &types) {
  if (!may_wait)
    params.reserve(f.params.size());
  types.reserve(f.params.size());
  for (const ParamTree *p : f.params) {
    const SourceLoc loc = cx.loc(p->extent);
    QualType known;
    // Returns null after an error, or void for f(V) where V stands for that.
    auto add = [&](const Cx &c, bool is_expansion) -> Var * {
      const bool is_array = p->type->kind == TypeTreeKind::Array;
      QualType type = is_array ? arrayOf(c, *p->type, /*is_parameter=*/u.options.lang.isCXX())
                      : known  ? known
                               : of(c, *p->type);
      if (!type || !checkLocalVLA(c, type, loc))
        return nullptr;
      Attributes attrs;
      if (!p->attributes().empty()) {
        attributesOf(c, p->attributes(), attrs);
        type = applyAttributes(c, type, attrs, loc);
      }
      if (c.failed())
        return nullptr;
      // In an instance, clang and g++ accept a type that an argument gives.
      if (type->isFunction() && (type->method_quals || type->ref_qualifier) && !c.is_instance)
        return c.fail(loc, "non-member function of type '" + u.print(type) + "' cannot have a qualifier"), nullptr;
      type = adjustParameter(type);
      if (p->type->kind == TypeTreeKind::Array)
        type = type.with(type.quals() | p->type->bracket_quals);
      if (type->isVoid())
        return cx.fail(loc, p->name || isDependentName(*p->type) ? "argument may not have 'void' type"
                            : f.params.size() == 1 && type.quals()
                                ? "'void' as parameter must not have type qualifiers"
                                : "'void' must be the first and only parameter if specified"),
               nullptr;
      if (is_expansion)
        type = u.types.packExpansion(type);
      if (may_wait)
        return types.push_back(type), nullptr;
      Var *v = parameter(c, *p, type, params.size());
      v->function = frame.function;
      params.push_back(v), types.push_back(type.unqualified());
      return v;
    };
    Decl *unnamed = nullptr;
    // A symbol without a slot is newer than the frame: another instance has read the body meanwhile.
    Decl *&slot = p->symbol && p->symbol->slot < frame.slots.size() ? frame.slots[p->symbol->slot] : unnamed;
    if (!p->is_pack) {
      if (f.params.size() == 1 && !f.is_variadic && !p->name && !p->is_object && p->type->kind != TypeTreeKind::Array) {
        known = of(cx, *p->type);
        if (known && meansNoParameters(*p, known))
          return true;
      }
      const size_t num_types = types.size();
      if (!(slot = add(cx, false)) && types.size() == num_types)
        return false;
      continue;
    }
    Templates::PackShape shape;
    if (!u.templates.shapeOf(cx, {.type = p->type}, shape, loc))
      return false;
    SmallVector<Decl *> elements;
    // A<T, S>... where only T has elements already: S has as many. The name of a function would say so.
    if (shape.is_open && shape.has_known && !shape.expansions.empty())
      return cx.unsupported(loc, "expansion of a pack with elements and one without"), false;
    shape.is_open &= !shape.has_known;
    if (shape.is_open)
      shape.expansions.assign(1, true);
    for (size_t i = 0; i != shape.expansions.size(); ++i) {
      Var *v = add(cx.withPack(shape.is_open ? -1 : int32_t(i)), shape.expansions[i]);
      if (!v)
        return false;
      elements.push_back(v);
    }
    auto *pack = u.create<PackDecl>(DeclKind::Pack, loc, p->name, {});
    pack->is_variable = true;
    pack->elements = u.arena.copy(std::span<Decl *const>(elements));
    slot = pack;
    packs.push_back(pack);
  }
  // const can come from a typedef or an argument, which the type of the function does not keep.
  const bool has_all = may_wait && std::equal(types.begin(), types.end(), f.params.begin(),
                                              [](QualType t, const ParamTree *p) { return t.quals() == qualsOf(*p); });
  for (size_t i = 0; may_wait && i != types.size(); ++i) {
    if (!has_all) {
      const ParamTree &p = *f.params[i];
      params.push_back(parameter(cx, p, types[i], i));
      params[i]->function = frame.function;
      if (p.symbol && p.symbol->slot < frame.slots.size())
        frame.slots[p.symbol->slot] = params[i];
    }
    types[i] = types[i].unqualified();
  }
  return true;
}

// `type`: the name of a class template, where nothing says the arguments.
QualType Types::failDeduced(const Cx &cx, QualType type, SourceLoc loc, const char *place) {
  cx.fail(loc, "use of class template '" + std::string(type->decl->name->name) + "' requires template arguments" +
                   (u.since(LangOptions::CXX17) ? std::string("; argument deduction") + place : ""));
  return {};
}

QualType Types::ofFunction(const Cx &outer, const TypeTree &t, Frame &frame, bool is_declaration,
                           std::vector<Variable *> &params, std::vector<PackDecl *> &packs) {
  const FunctionTypeTree &f = *t.function;
  const SourceLoc loc = outer.loc(t.extent);
  if (f.num_sizes && !is_declaration)
    return outer.unsupported(loc, "pass_object_size in the type of a function"), QualType();
  if (f.named) {
    const QualType type = of(outer, *f.named);
    if (!type || !type->isFunction())
      return {};
    for (const QualType p : type->params) {
      Var *v = u.create<Var>(DeclKind::Variable, loc, nullptr, p);
      v->is_parameter = v->is_local = true;
      v->typed = v->initialized = State::Known;
      v->function = frame.function;
      params.push_back(v);
    }
    return type;
  }
  Cx cx = outer;
  cx.bounds = Bounds::OfParameter;
  Env env{Env::OfFrame};
  env.outer = outer.env, env.frame = &frame, env.open = outer.env ? outer.env->open : 0;
  cx.env = &u.envs.emplace_back(env);
  SmallVector<QualType> types;
  // C: a definition has its own, with the types that it gives them.
  const bool may_wait = is_declaration && !needsVariables(t) &&
                        (u.options.lang.isCXX() || (f.has_prototype && !frame.tree->is_definition));
  // CWG1227: arguments are substituted in the order of the text, up to the first that fails.
  QualType result;
  if (const bool is_first = outer.is_instance && outer.errors->isQuiet() && t.element && !f.has_trailing_result;
      is_first && !(result = of(outer, *t.element)))
    return {};
  if (!parameters(cx, f, frame, may_wait, params, packs, types))
    return {};
  for (const QualType type : types) {
    if (Initialization::isDeducedClass(type))
      return failDeduced(outer, type, loc, " not allowed in function prototype");
    if ((!is_declaration || !u.options.lang.isCXX()) && u.init.containsAuto(type))
      return outer.fail(loc, std::string("'auto' not allowed in function prototype") +
                                 (is_declaration ? "" : " that is not a function declaration")),
             QualType();
  }
  if (!u.options.lang.isCXX()) {
    if (!t.element)
      return outer.fail(loc, u.options.lang.standard < LangOptions::C23
                                 ? "type specifier missing, defaults to 'int'; ISO C99 and later do not support "
                                   "implicit int"
                                 : "a type specifier is required for all declarations"),
             QualType();
    const QualType result = of(outer, *t.element);
    if (!result)
      return {};
    if (result->isFunction() || result->isArray())
      return outer.fail(loc, std::string("function cannot return ") + (result->isArray() ? "array" : "function") +
                                 " type '" + u.print(result) + "'"),
             QualType();
    if (is_declaration && isVariablyModified(result))
      return outer.fail(loc, "function declaration cannot have variably modified type"), QualType();
    if (!f.has_prototype && !types.empty() && !frame.tree->is_definition)
      return outer.fail(outer.loc(frame.tree->params[0]->extent),
                        "a parameter list without types is only allowed in a function definition"),
             QualType();
    if (!f.has_prototype)
      types.clear();
    return u.types.function(result.unqualified(), types, f.has_prototype, f.is_variadic, f.is_noreturn);
  }
  // What follows is behind the parameters: see typeInSignature.
  cx.bounds = outer.bounds;
  const Fn *own = is_declaration ? frame.function : nullptr;
  if (own && own->parent && !own->is_static_member && !own->parent->is_lambda)
    cx.this_type = u.types.pointerTo(own->parent->type.with(f.quals & ~unsigned(QualType::Restrict)))
                       .with(f.quals & QualType::Restrict);
  // Constructors and destructors have none.
  if (!result)
    result = !t.element ? u.types.voidType() : of(f.has_trailing_result ? cx : outer, *t.element);
  if (!result)
    return {};
  if (Initialization::isDeducedClass(result))
    return failDeduced(outer, result, loc, " not allowed in function return type");
  if (result->isFunction() || result->isArray())
    return outer.fail(loc, std::string("function cannot return ") + (result->isArray() ? "array" : "function") +
                               " type '" + u.print(result) + "'"),
           QualType();
  if (is_declaration && isVariablyModified(result))
    return outer.fail(loc, "function declaration cannot have variably modified type"), QualType();
  bool is_noexcept = f.isNoexcept();
  QualType type = u.types.function(result, types, true, f.is_variadic);
  // The condition of a declaration is only read when it matters.
  if (f.noexcept_value && !is_declaration) {
    if (Expressions::isDependent(cx, f.noexcept_value->mask)) {
      const TemplateArg condition = u.encoding.of(cx, *f.noexcept_value);
      if (condition.kind == TemplateArg::None)
        return {};
      if (condition.kind == TemplateArg::Integer)
        is_noexcept = condition.value;
      else
        type = u.types.dependentNoexcept(type, condition);
    } else {
      Scratch scratch;
      const std::optional<bool> value = u.exprs.noexceptValue(withState(cx, scratch), *f.noexcept_value);
      if (!value)
        return {};
      is_noexcept = *value;
    }
  }
  return u.types.method(type, f.quals, f.ref_qualifier, is_noexcept);
}

//===----------------------------------------------------------------------===//
// Attributes
//===----------------------------------------------------------------------===//

std::string_view spellingOf(const Token &t) {
  // __alignof__ can have another value than alignof.
  if (t.is(Tok::Alignof))
    return t.ident->name.starts_with("__") ? "__alignof" : t.ident->name;
  return isPunctuator(t.kind) || isKeyword(t.kind) ? std::string_view(spelling(t.kind)) : textOf(t);
}

std::string textOf(const Token *base, const Extent &e) {
  std::string text;
  auto is_word = [](const Token &t) { return t.is(Tok::Identifier) || isKeyword(t.kind); };
  for (uint32_t i = e.first; base && i <= e.last; ++i) {
    const bool has_space = base[i].flags & (Token::LeadingSpace | Token::StartOfLine);
    if (i != e.first && (has_space || base[i - 1].is(Tok::Comma) || (is_word(base[i - 1]) && is_word(base[i]))))
      text += ' ';
    text += spellingOf(base[i]);
  }
  return text;
}

// Whether code for the processor that is compiled for does the same as with all instructions of attribute target.
static bool isPlainTarget(std::string_view features, uint32_t x86_features) {
  // fma contracts expressions and avx passes vectors in other registers, unless `x86_features`, which all functions
  // have, includes them.
  static constexpr std::string_view plain_ones[] = {
      "mmx",   "sse",  "sse2",    "sse3",     "ssse3",   "sse4.1", "sse4.2", "crc32",  "popcnt", "bmi",   "bmi2",
      "lzcnt", "adx",  "aes",     "movbe",    "pclmul",  "prfchw", "rdrnd",  "rdseed", "sha",    "cx16",  "neon",
      "sha2",  "sha3", "dotprod", "fullfp16", "fp16fml", "v8.1a",  "v8.2a",  "v8.3a",  "v8.4a",  "v8.5a"};
  while (!features.empty()) {
    const size_t end = std::min(features.find(','), features.size());
    const std::string_view name = features.substr(0, end);
    const X86Extension *const extension = findX86Extension(name);
    if (std::ranges::find(plain_ones, name) == std::end(plain_ones) &&
        !(extension && (extension->bits & ~x86_features) == 0))
      return false;
    features.remove_prefix(std::min(end + 1, features.size()));
  }
  return true;
}

static bool isNeonElement(QualType type, NeonKind neon) {
  switch (type->kind) {
  case TypeKind::UChar:
  case TypeKind::UShort:
  case TypeKind::ULong:
  case TypeKind::ULongLong:
    return true;
  case TypeKind::SChar:
  case TypeKind::Short:
  case TypeKind::Int:
  case TypeKind::UInt:
  case TypeKind::Long:
  case TypeKind::LongLong:
  case TypeKind::Float16:
  case TypeKind::Half:
  case TypeKind::BFloat16:
  case TypeKind::MFloat8:
  case TypeKind::Float:
  case TypeKind::Double:
    return neon == NeonKind::Vector;
  default:
    return false;
  }
}

// Alignments are stored in 32 bits. Returns false after an error.
static bool checkAlignment(const Cx &cx, uint64_t align, SourceLoc loc) {
  if (!std::has_single_bit(align))
    return cx.failTo(loc, "the alignment is not a power of 2");
  if (align > 1u << 31)
    return cx.failTo(loc, "the alignment is greater than 2147483648");
  return true;
}

// alignas(4), alignas(T), alignas(T...).
void Types::alignmentOf(const Cx &cx, const AttributeTree &t, Attributes &a) {
  const SourceLoc loc = cx.loc(t.extent);
  if (!a.alignas_token)
    a.alignas_token = uint32_t(cx.base - u.tokens.begin()) + t.extent.at + 1;
  // The instances have the number.
  if (Expressions::isDependent(cx, t.mask))
    return;
  uint64_t align = 0;
  if (t.type) {
    auto add = [&](const Cx &c) {
      const QualType type = of(c, *t.type);
      if (!type || !u.nodes.requireComplete(c, type, loc))
        return false;
      align = std::max<uint64_t>(align, alignOf(type));
      return true;
    };
    if (t.is_expansion ? !u.exprs.expand(cx, *t.type, add) : !add(cx))
      return;
  } else {
    auto add = [&](const Cx &c, const ExprTree &e) {
      __int128 value = 0;
      if (!u.exprs.constant(c, e, value, "the argument of alignas"))
        return false;
      align = std::max(align, uint64_t(value));
      return true;
    };
    const ExprTree &e = *t.args[0];
    if (e.kind == ExprKind::Expansion ? !u.exprs.expand(cx, *e.a(), [&](const Cx &c) { return add(c, *e.a()); })
                                      : !add(cx, e))
      return;
  }
  if (!align || checkAlignment(cx, align, loc))
    a.align = std::max<uint64_t>(a.align, align);
}

void Types::attributesOf(const Cx &outer, AttributeTrees attributes, Attributes &a) {
  if (attributes.empty())
    return;
  Scratch scratch;
  const Cx cx = withState(outer, scratch);
  for (const AttributeTree &t : attributes) {
    if (cx.failed())
      return;
    if (t.is_alignas) {
      alignmentOf(cx, t, a);
    } else if (t.base) {
      Cx there = cx;
      there.base = t.base;
      attributeOf(there, t, a);
    } else {
      attributeOf(cx, t, a);
    }
  }
}

bool Types::checkPlaces(const Cx &cx, AttributeTrees attributes, uint32_t place) {
  for (const AttributeTree &t : attributes)
    if (t.rule && !t.is_placed)
      if (const std::string error = t.written().checkPlace(*t.rule, place); !error.empty())
        return cx.failTo(cx.loc(t.extent), error);
  return true;
}

void Types::tagsOf(const Cx &cx, AttributeTrees attributes, Attributes &a) {
  for (const AttributeTree &t : attributes)
    if (!t.is_alignas && !t.mask)
      attributesOf(cx, {&t, 1}, a);
}

// 65536 * major + 256 * minor + the third number of 14, 10.15, 10.15.4 or 10_15, or 0 if it is none.
uint32_t parseMacOSVersion(std::string_view text) {
  unsigned numbers[3] = {};
  const char *p = text.data(), *const end = p + text.size();
  for (unsigned &n : numbers) {
    const auto [last, error] = std::from_chars(p, end, n);
    if (error != std::errc())
      return 0;
    p = last;
    if (p == end || (*p != '.' && *p != '_'))
      break;
    ++p;
  }
  if (p != end)
    return 0;
  auto &[major, minor, third] = numbers;
  // 26 follows on 15, and 11 on 10.15.
  if (major >= 16 && major < 26)
    major += 10;
  if (major == 10 && minor == 16)
    major = 11, minor = 0;
  return std::min(major, 255u) << 16 | std::min(minor, 255u) << 8 | std::min(third, 255u);
}

// Whether availability(macos, introduced = VERSION) names a version behind the one that is compiled for.
static bool isIntroducedLater(const Token *t, const Token *end, const Triple &target) {
  if (!target.isMacOS() || end - t < 3 || (textOf(t[2]) != "macos" && textOf(t[2]) != "macosx"))
    return false;
  bool is_later = false;
  for (; end - t > 2; ++t) {
    // Then it is unavailable and not weak.
    if (textOf(*t) == "strict")
      return false;
    if (textOf(*t) != "introduced")
      continue;
    is_later = parseMacOSVersion(textOf(t[2])) > uint32_t(target.macos_version) << 8;
  }
  return is_later;
}

void Types::attributeOf(const Cx &cx, const AttributeTree &t, Attributes &a) {
  const std::string_view name = plainAttribute(t.name->name);
  const SourceLoc loc = cx.loc(t.extent);
  if (t.rule)
    if (const std::string error = t.written().addTo(a.exclusive, *t.rule); !error.empty())
      return void(cx.fail(loc, error));
  auto number = [&](size_t i = 0) -> uint64_t {
    // The instances have the number.
    if (Expressions::isDependent(cx, t.mask))
      return 1;
    __int128 value = 0;
    return i < t.args.size() && u.exprs.constant(cx, *t.args[i], value, "the argument of an attribute") ? value : 0;
  };
  auto priority = [&]() -> uint64_t {
    if (!t.args.empty() && !Expressions::isDependent(cx, t.mask)) {
      const NodeId e = u.exprs.check(cx.unevaluated(), *t.args[0]);
      if (e == Bad)
        return 0;
      const QualType type = cx.typeOf(e);
      if (!type->isInteger() || (type->isEnum() && type->enumeration->is_scoped))
        return cx.fail(loc, "'" + std::string(name) + "' attribute requires an integer constant"), 0;
    }
    return number();
  };
  auto text = [&](size_t i = 0) -> std::string_view {
    std::string s;
    if (i >= t.args.size() || !u.exprs.text(cx, *t.args[i], s))
      return cx.failed() ? "" : (cx.fail(loc, "expected a string literal as argument of the attribute"), "");
    return u.arena.save(std::string_view(s));
  };
  const bool has_args = !t.args.empty() || t.type || t.word;
  // Those without arguments that matter.
  static constexpr std::pair<std::string_view, void (*)(Attributes &)> flags[] = {
      {"packed", [](Attributes &x) { x.packed = true; }},
      {"may_alias", [](Attributes &x) { x.may_alias = true; }},
      {"transparent_union", [](Attributes &x) { x.transparent_union = true; }},
      {"weak", [](Attributes &x) { x.weak = true; }},
      {"weak_import", [](Attributes &x) { x.weak_import = true; }},
      {"used", [](Attributes &x) { x.used = true; }},
      {"retain", [](Attributes &x) { x.retain = true; }},
      {"unused", [](Attributes &x) { x.unused = true; }},
      {"maybe_unused", [](Attributes &x) { x.unused = true; }},
      {"nocommon", [](Attributes &x) { x.no_common = true; }},
      {"always_inline", [](Attributes &x) { x.always_inline = true; }},
      {"noinline", [](Attributes &x) { x.no_inline = true; }},
      {"optnone", [](Attributes &x) { x.no_inline = true; }},
      {"gnu_inline", [](Attributes &x) { x.gnu_inline = true; }},
      {"noreturn", [](Attributes &x) { x.is_noreturn = true; }},
      {"_Noreturn", [](Attributes &x) { x.is_noreturn = true; }},
      {"cold", [](Attributes &x) { x.cold = true; }},
      {"no_stack_protector", [](Attributes &x) { x.no_stack_protector = true; }},
      {"no_instrument_function", [](Attributes &x) { x.no_instrument_function = true; }},
      {"disable_tail_calls", [](Attributes &x) { x.disable_tail_calls = true; }},
      {"not_tail_called", [](Attributes &x) { x.not_tail_called = true; }},
      {"const", [](Attributes &x) { x.is_const = true; }},
      {"pure", [](Attributes &x) { x.is_pure = true; }},
      {"returns_twice", [](Attributes &x) { x.returns_twice = true; }},
      {"nothrow", [](Attributes &x) { x.nothrow = true; }},
      {"fallthrough", [](Attributes &x) { x.fallthrough = true; }},
      {"no_unique_address", [](Attributes &x) { x.no_unique_address = true; }},
      {"require_constant_initialization", [](Attributes &x) { x.is_constinit = true; }},
      {"trivial_abi", [](Attributes &x) { x.trivial_abi = true; }},
      {"exclude_from_explicit_instantiation", [](Attributes &x) { x.is_not_instantiated = true; }},
      {"internal_linkage", [](Attributes &x) { x.is_internal = true; }},
      {"no_destroy", [](Attributes &x) { x.no_destroy = true; }},
      {"uninitialized", [](Attributes &x) { x.is_uninitialized = true; }},
  };
  if (const auto *f = std::ranges::find(flags, name, [](const auto &p) { return p.first; }); f != std::end(flags)) {
    f->second(a);
  } else if (name == "alloc_size") {
    // Lowering ignores a number of no parameter.
    auto parameter = [&](size_t i) -> uint8_t {
      const uint64_t value = number(i);
      return value <= UINT8_MAX ? value : 0;
    };
    a.alloc_size = parameter(0), a.alloc_count = parameter(1);
  } else if (name == "malloc") {
    // With arguments it only names the function that frees.
    a.is_malloc |= !has_args;
  } else if (name == "aligned") {
    uint64_t align = 16;
    if (t.type) {
      const QualType type = of(cx, *t.type);
      align = type && u.nodes.requireComplete(cx, type, loc) ? alignOf(type) : 0;
    } else if (!t.args.empty()) {
      align = number();
    }
    if (!cx.failed() && checkAlignment(cx, align, loc))
      a.align = std::max<uint32_t>(a.align, align);
  } else if (name == "vector_size" || name == "ext_vector_type" || name == "neon_vector_type" ||
             name == "neon_polyvector_type") {
    if (name.starts_with("neon_")) {
      if (!u.options.target.isAArch64())
        return void(cx.fail(loc, "'" + std::string(name) + "' attribute is not supported on targets missing 'neon'"));
      a.neon = name == "neon_vector_type" ? NeonKind::Vector : NeonKind::Poly;
    }
    const TemplateArg *&size = name == "vector_size" ? a.vector_size : a.vector_count;
    if (Expressions::isDependent(cx, t.mask) && !t.args.empty())
      size = u.arena.create<TemplateArg>(u.encoding.of(cx, *t.args[0]));
    else if (const uint64_t value = number())
      size = u.arena.create<TemplateArg>(TemplateArg::ofInteger(u.types.intType(), value));
    else if (!cx.failed())
      cx.fail(loc, "zero vector size");
  } else if (name == "mode") {
    a.mode = t.word ? plainAttribute(t.word->name) : "";
  } else if (name == "section") {
    a.section = text();
  } else if (name == "alias" || name == "ifunc") {
    a.is_ifunc |= name == "ifunc";
    a.alias = text();
  } else if (name == "weakref") {
    a.is_weakref = true;
    if (!t.args.empty() && (a.alias = text()).empty())
      cx.unsupported(loc, "weakref of a symbol without a name");
  } else if (name == "preserve_none" && !t.rule) {
    // gnu::preserve_none does not exist.
  } else if (const bool is_x86 = !u.options.target.isAArch64();
             name == "preserve_none" || name == "cdecl" || (is_x86 && (name == "ms_abi" || name == "sysv_abi"))) {
    const CallConv convention = name == "preserve_none" ? CallConv::PreserveNone
                                : name == "ms_abi"      ? CallConv::MS
                                                        : CallConv::Default;
    if (a.convention && *a.convention != convention)
      cx.fail(loc, std::string(nameOf(convention)) + " and " + std::string(nameOf(*a.convention)) +
                       " attributes are not compatible");
    a.convention = convention;
  } else if (name == "unavailable" && t.rule) {
    a.unavailable = has_args ? text() : "";
  } else if (name == "abi_tag") {
    a.is_abi_tag |= t.args.empty();
    std::vector<std::string_view> tags(a.abi_tags.begin(), a.abi_tags.end());
    for (size_t i = 0; i != t.args.size(); ++i)
      tags.push_back(text(i));
    a.abi_tags = u.arena.copy(std::span<const std::string_view>(tags));
  } else if (name == "constructor" || name == "destructor") {
    const bool is_constructor = name == "constructor";
    a.is_constructor |= is_constructor;
    a.is_destructor |= !is_constructor;
    if (!t.args.empty())
      (is_constructor ? a.constructor_priority : a.destructor_priority) = priority();
  } else if (name == "init_priority") {
    a.init_priority = priority();
    if (a.init_priority > 65535)
      cx.fail(loc, "the priority is not between 0 and 65535");
  } else if (name == "visibility" || name == "type_visibility") {
    const std::string_view v = text();
    const uint8_t value = v == "default" ? 1 : v == "internal" || v == "hidden" ? 3 : v == "protected" ? 4 : 0;
    // clang ignores an unknown one.
    if (!value)
      return;
    uint8_t &own = name == "visibility" ? a.own_visibility : a.type_visibility;
    if (own && own != value)
      cx.fail(loc, "visibility does not match previous declaration");
    own = value;
    if (name == "visibility")
      a.visibility = value;
  } else if (name == "tls_model") {
    a.tls_model = tlsKindOf(text());
    if (a.tls_model == TLSKind::None && !cx.failed())
      cx.fail(loc, "unknown tls_model");
  } else if (name == "target") {
    a.is_target = true;
    if (const std::string_view target = text(); target == "default")
      cx.unsupported(loc, "several versions of a function");
    else {
      a.needs_extension |= !isPlainTarget(target, u.options.x86_features);
      for (std::string_view rest = target; !rest.empty();) {
        const size_t end = std::min(rest.find(','), rest.size());
        a.x86_features |= x86FeaturesOf(rest.substr(0, end));
        rest.remove_prefix(std::min(end + 1, rest.size()));
      }
    }
  } else if (name == "enable_if") {
    enableIf(cx, t, a);
  } else if (name == "counted_by" || name == "counted_by_or_null") {
    a.counted_by = t.word;
    a.counted_by_or_null = name == "counted_by_or_null";
  } else if (name == "cleanup") {
    const NodeId e = t.args.empty() ? Bad : u.exprs.check(cx.unevaluated(), *t.args[0]);
    Errors quiet(u);
    Cx there = cx.unevaluated();
    there.errors = &quiet;
    const NodeId f = e == Bad ? Bad : u.operators.resolveName(there, e);
    if (f == Bad && e != Bad && t.args[0]->kind == ExprKind::Name)
      return void(
          cx.fail(loc, "'cleanup' argument '" + std::string(t.args[0]->name->id->name) + "' is not a single function"));
    if (f != Bad && Nodes::isOpen(cx, f))
      return cx.errors->silence();
    const Decl *d = f != Bad && cx.node(f).kind == NodeKind::DeclRef ? cx.node(f).decl : nullptr;
    if (d && d->kind == DeclKind::Function)
      a.cleanup = const_cast<Function *>(as<Function>(d));
    else if (!cx.failed())
      cx.fail(loc, d && d->name ? "'cleanup' argument '" + std::string(d->name->name) + "' is not a function"
                                : "'cleanup' argument is not a function");
  } else if (name == "private_extern") {
    a.visibility = a.own_visibility = 3;
  } else if (name == "common" && !u.options.lang.isCXX()) {
    a.common = true;
  } else if (name == "common") {
    cx.fail(loc, "'common' attribute is not supported in C++");
  } else if (name == "availability") {
    a.weak_import |= isIntroducedLater(cx.base + t.extent.first, cx.base + t.extent.last + 1, u.options.target);
  } else if (name == "nocf_check") {
    a.no_cf_check |= u.options.tracks_branches;
  } else if (name == "optimize") {
    a.no_strict_aliasing |=
        std::ranges::any_of(std::span(cx.base + t.extent.first, cx.base + t.extent.last + 1), [&](const Token &x) {
          return x.is(Tok::String) && textOf(x).find("no-strict-aliasing") != std::string_view::npos;
        });
  } else {
    static constexpr std::string_view unsupported[] = {"address_space",
                                                       "cpu_dispatch",
                                                       "cpu_specific",
                                                       "force_align_arg_pointer",
                                                       "function_return",
                                                       "intel_ocl_bicc",
                                                       "interrupt",
                                                       "loader_uninitialized",
                                                       "matrix_type",
                                                       "ms_abi",
                                                       "ms_struct",
                                                       "naked",
                                                       "no_caller_saved_registers",
                                                       "overflow_behavior",
                                                       "patchable_function_entry",
                                                       "personality",
                                                       "preserve_all",
                                                       "preserve_most",
                                                       "regcall",
                                                       "selectany",
                                                       "speculative_load_hardening",
                                                       "strict_flex_arrays",
                                                       "swiftasynccall",
                                                       "swiftcall",
                                                       "target_clones",
                                                       "target_version",
                                                       "trivial_auto_var_init",
                                                       "using_if_exists",
                                                       "vectorcall",
                                                       "zero_call_used_regs"};
    if (std::ranges::find(unsupported, name) != std::end(unsupported))
      cx.unsupported(loc, "attribute '" + std::string(name) + "'");
  }
}

// The condition is checked for each call; declarations and symbols see its text.
void Types::enableIf(const Cx &cx, const AttributeTree &t, Attributes &a) {
  if (t.args.empty()) {
    cx.unsupported(cx.loc(t.extent), "attribute 'enable_if'");
    return;
  }
  const Token *open = cx.base + t.extent.first;
  while (!open->is(Tok::LParen))
    ++open;
  if (!a.enable_if_token)
    a.enable_if_token = uint32_t(open - u.tokens.begin()) + 1, a.enable_if_hash = 2166136261;
  for (const Token *p = open; p <= &u.tokens[open->match]; ++p)
    for (const char c : std::string(spellingOf(*p)) + ' ')
      a.enable_if_hash = (a.enable_if_hash ^ uint8_t(c)) * 16777619;
}

bool Types::checkAlignas(const Cx &cx, const Attributes &a, QualType type) {
  return !a.alignas_token || !a.align || type->is_dependent || type->kind == TypeKind::TemplateId ||
         u.init.containsAuto(type) || !u.nodes.tryComplete(type) || a.align >= alignOf(type) ||
         cx.failTo(u.tokens[a.alignas_token - 1].loc, "requested alignment is less than minimum alignment of " +
                                                          std::to_string(alignOf(type)) + " for type '" +
                                                          u.print(type) + "'");
}

bool Types::checkAlignas(const Cx &cx, const VariableTree &t, QualType type) {
  Attributes a;
  attributesOf(cx, t.specifiers->attributes, a);
  attributesOf(cx, t.attributes(), a);
  return checkAlignas(cx, a, type);
}

// The attributes preserve_none, ms_abi and nocf_check apply to the outermost function: to f and the function that p
// points to in
//   PN void (*f())();
//   PN void (*p)();
static QualType changeFunction(TypeTable &types, QualType t, auto change) {
  if (t->isFunction())
    return change(t);
  if (!t->isPointer() && !t->isReference() && !t->isMemberPointer() && (!t->isArray() || t->is_dependent))
    return t;
  return types.withElement(t, changeFunction(types, t.element(), change));
}

QualType Types::applyAttributes(const Cx &cx, QualType type, Attributes &a, SourceLoc loc) {
  if (!a.mode.empty() && !type->is_dependent) {
    static constexpr std::pair<std::string_view, unsigned> integers[] = {
        {"QI", 1},  {"byte", 1}, {"HI", 2},      {"SI", 4},         {"DI", 8},
        {"TI", 16}, {"word", 8}, {"pointer", 8}, {"unwind_word", 8}};
    static constexpr std::pair<std::string_view, TypeKind> floats[] = {{"HF", TypeKind::Float16},
                                                                       {"SF", TypeKind::Float},
                                                                       {"DF", TypeKind::Double},
                                                                       {"XF", TypeKind::LongDouble},
                                                                       {"TF", TypeKind::Float128}};
    QualType result;
    const std::string_view mode = std::exchange(a.mode, {});
    if (type->isInteger())
      for (auto [name, size] : integers)
        if (mode == name)
          result = u.types.integer(size, isSigned(type));
    if (type->isFloat())
      for (auto [name, kind] : floats)
        if (mode == name)
          result = u.types.get(kind);
    if (type->isComplex() && mode.size() == 2 && mode[1] == 'C')
      result = u.types.complexOf(u.types.get(mode[0] == 'S'   ? TypeKind::Float
                                             : mode[0] == 'D' ? TypeKind::Double
                                             : mode[0] == 'X' ? TypeKind::LongDouble
                                                              : TypeKind::Float128));
    if (!result) {
      cx.unsupported(loc, "mode '" + std::string(mode) + "'");
      return type;
    }
    type = result.with(type.quals());
  }
  // They apply to the innermost type.
  if ((a.vector_size || a.vector_count) && (type->isPointer() || type->isReference() || type->isMemberPointer() ||
                                            type->isArray() || type->isFunction())) {
    if (!type->isArray() || !type->is_dependent)
      return u.types.withElement(type, applyAttributes(cx, type.element(), a, loc));
    cx.unsupported(loc, "attribute 'vector_size' on this type");
    return type;
  }
  if (const TemplateArg *size = std::exchange(a.vector_size, nullptr)) {
    if (type->is_dependent || (size->isDependent() && type->isReal()))
      return u.types.dependentVectorOf(type, *size, /*is_ext=*/false).with(type.quals());
    if (type->isBitInt())
      return cx.unsupported(loc, "vector of _BitInt"), type;
    if (!(type->isReal() || type->kind == TypeKind::BFloat16) || type->isBool() || size->value % sizeOf(type)) {
      cx.fail(loc, "invalid vector element type '" + u.print(type) + "'");
      return type;
    }
    type = u.types.vectorOf(type, size->value / sizeOf(type)).with(type.quals());
  }
  if (const TemplateArg *count = std::exchange(a.vector_count, nullptr)) {
    const NeonKind neon = std::exchange(a.neon, NeonKind::None);
    if (neon != NeonKind::None && (type->is_dependent || count->isDependent())) {
      cx.unsupported(loc, "attribute 'neon_vector_type' on this type");
      return type;
    }
    if (type->isBitInt())
      return cx.unsupported(loc, "vector of _BitInt"), type;
    if (!type->is_dependent && !(neon == NeonKind::None ? type->isReal() : isNeonElement(type, neon))) {
      cx.fail(loc, "invalid vector element type '" + u.print(type) + "'");
      return type;
    }
    if (const uint64_t size = neon == NeonKind::None ? 16 : count->value * sizeOf(type); size != 8 && size != 16) {
      cx.fail(loc, "Neon vector size must be 64 or 128 bits");
      return type;
    }
    // Qualifiers would be those of the elements.
    type = count->isDependent() ? u.types.dependentVectorOf(type, *count, /*is_ext=*/true)
                                : u.types.vectorOf(type, count->value, neon == NeonKind::None, neon);
  }
  if (a.convention)
    type = changeFunction(u.types, type, [&](QualType f) { return u.types.withConvention(f, *a.convention); });
  if (a.no_cf_check)
    type = changeFunction(u.types, type, [&](QualType f) { return u.types.withoutCFCheck(f); });
  // In C++, only the function has it.
  if (a.is_noreturn && !u.options.lang.isCXX()) {
    const QualType f = type->isPointer() ? type.element() : type;
    if (f->isFunction())
      return type->isPointer() ? u.types.pointerTo(u.types.withNoReturn(f)).with(type.quals()) : u.types.withNoReturn(f);
  }
  return type;
}

QualType Types::withAttributes(const Cx &cx, QualType t, AttributeTrees attributes, Attributes &a) {
  attributesOf(cx, attributes, a);
  t = applyAttributes(cx, t, a, attributes.empty() ? 0 : cx.loc(attributes[0].extent));
  if (cx.failed() || (t && !checkAlignas(cx, a, t)))
    return {};
  if (a.align || a.may_alias)
    t = u.types.attributed(t, a.align, a.may_alias);
  if (a.transparent_union && t->isRecord() && t->record->is_union)
    t->record->is_transparent_union = true;
  return t;
}
} // namespace lamvil::front
