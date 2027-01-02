//===- Operators.cpp - Names, captures, access and operators --------------===//
#include "Front/References.h"

namespace lamvil::front {
static Class &classOf(const Record &r) { return const_cast<Class &>(as<Class>(r)); }
static const Record *ownerOf(const Decl &d) {
  return d.scope && d.scope->kind == DeclScope::Class ? as<Record>(d.scope->owner) : nullptr;
}
// The class with a name around a member of unions and structures without one.
static const Record *namedOwnerOf(const Decl &d, const Record *stop = nullptr) {
  const Record *r = ownerOf(d);
  while (r != stop && !r->name && ownerOf(*r))
    r = ownerOf(*r);
  return r;
}
// The one whose access `d` has: a member of an anonymous union has that of the union.
static const Decl &memberWithAccess(const Decl &d) {
  const Decl *member = &d;
  if (d.kind == DeclKind::Field)
    while (const Field *const f = anonymousMember(*ownerOf(*member)))
      member = f;
  return *member;
}
// The members with the name of an operator. False after an error.
static bool findOperator(Unit &u, const Cx &cx, Record &r, std::string_view name, SmallVector<Decl *> &found,
                         SourceLoc loc) {
  return u.lookup.findMembers(cx, classOf(r), u.lookup.special(name), found, loc) || !cx.failed();
}
static std::string quotedName(const Decl &d) { return "'" + std::string(d.name ? d.name->name : "") + "'"; }

//===----------------------------------------------------------------------===//
// Variables
//===----------------------------------------------------------------------===//

bool Operators::isInLambda(const Cx &cx) {
  const Fn *f = cx.function();
  return f && f->parent && f->parent->is_lambda && f->special == SpecialMember::None;
}

// The lambda whose body `cx` reads, or null.
static BodyState::Lambda *openLambda(const Cx &cx) {
  BodyState::Lambda *l = cx.state->lambda;
  return l && cx.function() && l->record == cx.function()->parent ? l : nullptr;
}

std::span<const Capture> Operators::currentCaptures(const Cx &cx) {
  if (const BodyState::Lambda *l = openLambda(cx))
    return l->captures;
  return cx.function()->parent->captures;
}

NodeId Operators::captureObject(const Cx &cx, const Capture &c, SourceLoc loc) {
  const Fn &f = *cx.function();
  const Field &field = *c.field;
  NodeId closure;
  if (f.hasExplicitObject()) {
    closure = nameVariable(cx, *f.params[0], loc);
    if (closure != Bad && cx.typeOf(closure)->isRecord() && cx.typeOf(closure)->record != f.parent)
      closure = u.overloading.toBase(cx, closure, *f.parent, loc);
  } else {
    const NodeId self = u.nodes.reference(cx, f.this_param, loc);
    closure =
        u.nodes.dereference(cx, u.nodes.add(cx, NodeKind::Load, f.this_param->type.unqualified(), loc, self), loc);
  }
  return closure == Bad ? Bad : memberOf(cx, closure, field, loc);
}

static QualType objectType(const Variable &v) { return v.type->isReference() ? v.type.element() : v.type; }

// Whether the closure is const in its operator(), and so are its copies.
static bool isClosureConst(const Function &f) {
  if (!f.hasExplicitObject())
    return f.type->method_quals & QualType::Const;
  const QualType self = f.type.raw()->params[0];
  return (self->isReference() ? self.element() : f.params[0]->type).isConst();
}

// Returns the type of the copy that a lambda has of an entity of type `type`. `is_const`: the lambda is not mutable. A
// function type gets no const, as functions are captured by reference.
static QualType copiedType(Unit &u, QualType type, bool is_const) {
  return is_const && !type->isFunction() ? u.types.qualified(type, QualType::Const) : type;
}

// The type of the copy that the lambda with the operator() `f` has, or null.
QualType Operators::typeOfCopy(const Variable &v, const Function &f) {
  const LambdaTree &l = *as<Class>(*f.parent).tree->lambda;
  bool by_copy = l.captures_by_copy;
  for (const CaptureTree &c : l.captures)
    if (const Identifier *name = c.variable ? c.variable->name : c.name ? c.name->id : nullptr; name == v.name)
      by_copy = !c.by_reference;
  const bool is_const = f.hasExplicitObject() ? isClosureConst(f) : !l.is_mutable;
  return by_copy ? copiedType(u, objectType(v), is_const) : QualType();
}

QualType Operators::typeInContext(const Variable &v, const Cx &context) {
  const BodyState::Lambda *l = openLambda(context);
  if (v.function == context.function())
    return objectType(v);
  if (l)
    return typeInLambda(v, *l, isClosureConst(*l->record->call_operator));
  // [=]() noexcept(...) is read when the body is known.
  for (const Function *f = context.function(); f && f != v.function && f->parent && f->parent->is_lambda;
       f = f->parent->function)
    if (const QualType copy = typeOfCopy(v, *f))
      return copy;
  return objectType(v);
}

QualType Operators::typeInSignature(const Variable &v, const Cx &cx) {
  const Env *e = cx.env;
  const Fn *f = e && e->kind == Env::OfFrame ? e->frame->function : nullptr;
  // The parameters are in front of "mutable", so they do not know the copies yet.
  if (!f || !f->parent || !f->parent->is_lambda || !f->tree || v.function == f || cx.bounds == Bounds::OfParameter)
    return {};
  return typeOfCopy(v, *f);
}

QualType Operators::typeToCopy(const Variable &v, const Cx &context) {
  if (v.function == context.function() || !isInLambda(context))
    return objectType(v);
  for (const Capture &c : currentCaptures(context))
    if (c.variable == &v)
      return c.field->type->isReference() ? c.field->type.element() : c.field->type;
  const BodyState::Lambda *l = openLambda(context);
  if (!l)
    return objectType(v);
  return l->captures_by_copy ? typeToCopy(v, *l->outer_cx) : typeInContext(v, *l->outer_cx);
}

QualType Operators::typeInLambda(const Variable &v, const BodyState::Lambda &l, bool is_const) {
  for (const Capture &c : l.captures)
    if (c.variable == &v)
      return c.field->type->isReference() ? c.field->type.element()
                                          : copiedType(u, c.field->type, is_const);
  if (!l.captures_by_copy)
    return typeInContext(v, *l.outer_cx);
  return copiedType(u, typeToCopy(v, *l.outer_cx), is_const);
}

Capture *Operators::addCapture(const Cx &cx, const Variable *v, QualType type, SourceLoc loc) {
  if (isVariable(type)) {
    cx.fail(loc, "variable-sized object may not be initialized");
    return nullptr;
  }
  // The lambda also needs the bounds.
  for (QualType t = v ? v->type : type; t->isArray() || t->isPointer() || t->isReference() || t->isFunction();
       t = t.element())
    if (const Variable *bound = t->is_variable ? t->size_variable : nullptr;
        bound &&
        std::ranges::none_of(cx.state->lambda->captures, [&](const Capture &c) { return c.variable == bound; }) &&
        !addCapture(cx, bound, bound->type, loc))
      return nullptr;
  if (type->isRecord() && !u.nodes.requireComplete(cx, type, loc))
    return nullptr;
  BodyState::Lambda &l = *cx.state->lambda;
  auto *f = u.create<FieldDecl>(DeclKind::Field, loc, v && v->name ? v->name : u.lookup.special("this"), type);
  f->scope = &l.record->members;
  f->access = Access::Private, f->captured = v;
  l.captures.push_back({v, f, !v});
  l.inits.push_back(NodeId::None);
  return &l.captures.back();
}

NodeId Operators::captureVariable(const Cx &cx, const Variable &v, SourceLoc loc) {
  for (const Capture &c : currentCaptures(cx))
    if (c.variable == &v)
      return captureObject(cx, c, loc);
  if (v.alias() != NodeId::None && !v.is_binding)
    return cloneAlias(cx, *v.body, v.alias(), loc);
  const BodyState::Lambda *l = openLambda(cx);
  // The bound of a variable array.
  const bool is_bound = !v.name && !v.is_binding;
  if (!l && is_bound)
    return cx.unsupported(loc, "bound of a variable array in a generic lambda");
  if (!l || (!l->captures_by_copy && !l->captures_by_reference && !is_bound))
    return cx.fail(loc, "variable " + quotedName(v) +
                            " cannot be implicitly captured in a lambda with no capture-default specified");
  const bool is_reference = l->captures_by_reference && !is_bound;
  QualType type = is_reference ? typeInContext(v, *l->outer_cx) : typeToCopy(v, *l->outer_cx);
  if (is_reference || type->isFunction())
    type = u.types.referenceTo(type, false);
  const Capture *c = addCapture(cx, &v, type, loc);
  return c ? captureObject(cx, *c, loc) : Bad;
}

bool Operators::captureConstant(const Cx &cx, NodeId e) {
  erase(cx.state->named_constants, e);
  if (uint32_t(e) >= cx.body().nodes.size())
    return true;
  const Node n = cx.node(e);
  if (!n.is(NodeKind::DeclRef) || n.decl->kind != DeclKind::Variable)
    return true;
  const auto &v = as<Variable>(*n.decl);
  if (v.function == cx.function())
    return true;
  if (!isInLambda(cx))
    return cx.failTo(n.loc, "reference to local variable " + quotedName(v) + " declared in enclosing function");
  const NodeId object = captureVariable(cx, v, n.loc);
  if (object == Bad)
    return false;
  cx.node(e) = Node(cx.node(object));
  return true;
}

bool Operators::captureConstants(const Cx &cx) {
  while (!cx.state->named_constants.empty())
    if (!captureConstant(cx, cx.state->named_constants.front()))
      return false;
  return true;
}

// Whether a constant of the type is not one ConstantValue, so that it is read from its object.
static bool hasNoSingleValue(QualType t) { return t->isAggregate() || t->isVector() || isMethodPointer(t); }

NodeId Operators::readConstant(const Cx &cx, NodeId load) {
  if (load == Bad)
    return Bad;
  SmallVector<NodeId> &named = cx.state->named_constants;
  NodeId root = cx.node(load).a;
  while (!cx.node(root).is(NodeKind::DeclRef)) {
    const Node &n = cx.node(root);
    // a[i] reads a part of the array, *a needs its address.
    if (n.is(NodeKind::Deref) && cx.node(n.a).is(NodeKind::Decay))
      return load;
    if (!n.is(NodeKind::Member) && !n.is(NodeKind::Deref) && !n.is(NodeKind::PointerAdd) && !n.is(NodeKind::Decay) &&
        !n.is(NodeKind::MemberAccess) && !n.is(NodeKind::ToBase))
      return load;
    root = n.a;
  }
  if (std::ranges::find(named, root) == named.end())
    return load;
  const SourceLoc loc = cx.locOf(load);
  ConstantValue value;
  bool is_known = u.constants.evaluate(cx, cx.body(), load, value);
  // A string can be a node of the other body.
  if (is_known && value.isBase())
    value = {}, is_known = u.constants.interpreter.evaluate(cx.body(), load, value) && !cx.failed() &&
                           u.constants.settle(cx.body(), value);
  if (is_known) {
    erase(named, root);
    return u.constants.constantNode(cx, value, cx.typeOf(load), loc);
  }
  auto &v = const_cast<Variable &>(as<Variable>(*cx.node(root).decl));
  ConstantObject *o = hasNoSingleValue(v.type) ? u.constants.interpreter.constantVariable(v) : nullptr;
  const NodeId init =
      o && !u.constants.interpreter.lacks_layout ? u.constants.objectNode(cx, *o, v.type, loc) : NodeId::None;
  if (init == Bad)
    return Bad;
  if (init == NodeId::None)
    return load;
  erase(named, root);
  if (isMethodPointer(v.type))
    return init;
  // A vector, or which part it is depends on an index: the function gets a copy of the object.
  auto *copy = u.create<Var>(DeclKind::Variable, loc, v.name, v.type);
  copy->typed = copy->initialized = State::Known;
  copy->linkage = Linkage::None;
  copy->attrs.ownRare(u.arena).asm_name = ".L__const";
  copy->is_constexpr = copy->is_defined = true;
  // It is no variable of the function, which would make it linkonce like the function.
  copy->body = &cx.body();
  copy->init = init;
  cx.node(root).decl = copy;
  return load;
}

QualType Operators::thisTypeIn(const Cx &c, bool is_captured) {
  if (c.initialized_object != NodeId::None)
    return c.typeOf(c.initialized_object);
  const Fn *f = c.function();
  bool is_const = false;
  if (f && f->parent && f->parent->is_lambda) {
    for (const Capture &capture : is_captured ? std::span<const Capture>() : currentCaptures(c))
      if (QualType type = capture.field->type; capture.is_this) {
        if (type->isPointer())
          return type;
        // [*this] has the object itself.
        if (as<FieldDecl>(*capture.field).is_const_copy)
          type = u.types.unqualified(type);
        return u.types.pointerTo(u.types.qualified(type, isClosureConst(*f) ? QualType::Const : 0));
      }
    const BodyState::Lambda *l = openLambda(c);
    if (l)
      return thisTypeIn(*l->outer_cx, is_captured);
    // An instance of a generic one, which is read later.
    for (; f && f->parent && f->parent->is_lambda; f = as<Fn>(f->parent->function)) {
      const auto &captures = as<Class>(*f->parent).tree->lambda->captures;
      is_const |= isClosureConst(*f) && std::ranges::any_of(captures, &CaptureTree::is_star_this);
    }
  }
  if (c.is_default_argument)
    return {};
  const QualType own = f && f->this_param ? f->this_param->type : c.this_type;
  return own && is_const && !is_captured ? u.types.pointerTo(u.types.qualified(own.element(), QualType::Const)) : own;
}

NodeId Operators::captureThis(const Cx &cx, SourceLoc loc) {
  const Capture *found = nullptr;
  for (const Capture &c : currentCaptures(cx))
    if (c.is_this)
      found = &c;
  if (!found) {
    const QualType type = thisTypeIn(cx);
    const BodyState::Lambda *l = openLambda(cx);
    // Only its type matters.
    if (cx.is_unevaluated && type)
      return u.nodes.opaque(cx, type, loc);
    if (!type || !l || (!l->captures_by_copy && !l->captures_by_reference))
      return cx.fail(loc, "'this' cannot be implicitly captured in this context");
    found = addCapture(cx, nullptr, type, loc);
    if (!found)
      return Bad;
  }
  // [*this] has the object itself.
  const bool is_pointer = found->field->type->isPointer();
  const NodeId object = captureObject(cx, *found, loc);
  if (object == Bad)
    return Bad;
  if (is_pointer)
    return u.nodes.rvalue(cx, object);
  cx.node(object).type = thisTypeIn(cx).element();
  return u.init.addressOfObject(cx, object, loc);
}

NodeId Operators::cloneAlias(const Cx &cx, const Body &from, NodeId id, SourceLoc loc) {
  Node n = from[id];
  if (n.is(NodeKind::DeclRef)) {
    const NodeId object = nameVariable(cx, as<Variable>(*n.decl), loc);
    return object != Bad && n.decl->type->isReference() ? cx.node(object).a : object;
  }
  if (n.is(NodeKind::Load) && from[n.a].is(NodeKind::DeclRef) && n.type->isReference()) {
    // What a reference refers to, whatever captured it.
    const NodeId object = nameVariable(cx, as<Variable>(*from[n.a].decl), loc);
    if (object == Bad)
      return Bad;
    return u.nodes.cast(cx, u.init.addressOfObject(cx, object, loc), n.type);
  }
  if (n.a != NodeId::None && !n.is(NodeKind::IntConst))
    n.a = cloneAlias(cx, from, n.a, loc);
  const bool has_index = n.is(NodeKind::PointerAdd) || n.is(NodeKind::Element);
  if (has_index)
    n.b = cloneAlias(cx, from, n.b, loc);
  if (!n.is(NodeKind::IntConst) && (n.a == Bad || (has_index && n.b == Bad)))
    return Bad;
  n.loc = loc;
  return cx.body().nodes.push(n);
}

// The node for a structured binding says so: decltype does not see the member.
NodeId Operators::nameBinding(const Cx &cx, const Variable &v, SourceLoc loc) {
  const NodeId e = cloneAlias(cx, *v.body, v.alias(), loc);
  if (v.is_binding && e != Bad)
    cx.node(e).flags |= Node::Binding;
  return e;
}

// Whether the address of the entity is a constant.
static bool isStatic(const Decl &d) {
  return d.kind != DeclKind::Variable || (!as<Variable>(d).is_local && as<Variable>(d).tls == TLSKind::None);
}

NodeId Operators::nameVariable(const Cx &cx, const Variable &cv, SourceLoc loc) {
  auto &v = const_cast<Var &>(as<Var>(cv));
  auto invalid = [&] { return cx.follow(loc, "the declaration of " + quotedName(v) + " is invalid"); };
  if (!v.request.loc)
    u.setRequest(v.request, loc);
  // A default argument has only variables of lambdas in it.
  auto refers_to_static = [&](ConstantValue &value) {
    return v.type->isReference() && v.init != NodeId::None && v.init != Bad && v.body &&
           u.constants.evaluate(cx, *v.body, v.init, value) && value.decl && isStatic(*value.decl);
  };
  const bool is_bound = !v.name && !v.is_binding;
  if (ConstantValue value;
      cx.default_loc && !cx.is_unevaluated && v.function &&
      (v.is_parameter || (v.is_local && !is_bound) || (cx.is_default_argument && v.storage == Storage::Static)) &&
      !(isInLambda(cx) && v.function == cx.function()) && !cx.state->lambda &&
      (v.is_parameter || !(v.is_constexpr || u.constants.constantOf(v, value) || refers_to_static(value))))
    return cx.fail(loc, "default argument references " +
                            (v.is_parameter ? "parameter " + quotedName(v)
                                            : "local variable " + quotedName(v) + " of enclosing function"));
  if (v.tree && (!u.decls.typed(v) || !u.decls.update(v)))
    return invalid();
  // In a template that is no instance. Without arguments it is a class that the initializer tells.
  if (v.type->is_dependent && !u.init.containsAuto(v.type) &&
      !(v.type->kind == TypeKind::TemplateId && v.type->args.empty()))
    return u.nodes.open(cx, loc);
  if (u.init.containsAuto(v.type) || v.type->kind == TypeKind::TemplateId) {
    if (v.initialized != State::InProgress && !u.decls.initialize(v))
      return invalid();
    if (v.initialized == State::Failed)
      return invalid();
    if (u.init.containsAuto(v.type) || v.type->kind == TypeKind::TemplateId)
      return cx.fail(loc,
                     "variable " + quotedName(v) + " declared with deduced type cannot appear in its own initializer");
  }
  // The bound of an array may be with its definition outside of the class template, or in the initializer.
  if (v.type->isArray() && v.type->is_unbounded && (v.is_static_member || v.instance || v.tmpl))
    u.constants.findInitializer(v);
  const bool is_of_function = v.is_local || v.is_parameter || v.alias() != NodeId::None;
  bool is_named_constant = false;
  const bool is_in_open = cx.state->lambda && cx.state->lambda->is_open;
  const bool is_own_param = v.is_parameter && cx.bounds == Bounds::OfParameter && cx.env &&
                            cx.env->kind == Env::OfFrame && cx.env->frame->function == v.function;
  if (is_of_function && v.function && v.function != cx.function() && !is_own_param && !cx.is_unevaluated &&
      (!cx.is_discarded || is_in_open)) {
    ConstantValue value;
    if (v.type->isReference() && v.init != NodeId::None && Evaluator(*v.body).evaluate(v.init, value) && value.decl &&
        isStatic(*value.decl)) {
      const NodeId object = u.init.referTo(cx, u.constants.constantNode(cx, value, v.type, loc), loc);
      // It is not captured, but has the type of the copy.
      if (object != Bad && isInLambda(cx))
        cx.node(object).type = typeInContext(v, cx);
      return object;
    }
    if (u.constants.constantOf(v, value) || (v.is_constexpr && hasNoSingleValue(v.type))) {
      is_named_constant = cx.function();
    } else if (isInLambda(cx)) {
      return captureVariable(cx, v, loc);
    } else if (cx.function() || cx.initialized_object == NodeId::None) {
      return cx.fail(loc, is_bound
                              ? "variably modified type cannot be used in a local class because its size is "
                                "evaluated in an enclosing function"
                              : "reference to local variable " + quotedName(v) + " declared in enclosing function");
    }
  } else if (is_of_function && isInLambda(cx) && v.function != cx.function()) {
    // A template argument reads the constant itself; elsewhere the member has the same type.
    if (!v.is_constexpr && (cx.function()->this_param || cx.function()->hasExplicitObject()))
      for (const Capture &c : currentCaptures(cx))
        if (c.variable == &v)
          return captureObject(cx, c, loc);
  }
  if (v.alias() != NodeId::None)
    return nameBinding(cx, v, loc);
  if (v.initialized == State::Unknown && v.is_static_member && !v.is_noted && !cx.is_unevaluated && !cx.is_discarded &&
      !cx.errors->isQuiet())
    v.is_noted = true, u.unchecked.push(&v);
  if (!v.is_constexpr && !cx.is_unevaluated && !cx.is_discarded && !cx.errors->isQuiet())
    u.emission.noteName(v);
  NodeId e = u.nodes.reference(cx, &v, loc);
  if (is_named_constant)
    cx.state->named_constants.push_back(e);
  if (v.type->isReference())
    e = u.init.referTo(cx, u.nodes.add(cx, NodeKind::Load, v.type, loc, e), loc);
  // [expr.prim.id.unqual]/4: in an unevaluated operand, the name has the type of the member that it would capture.
  if (cx.is_unevaluated && is_of_function && v.function && v.function != cx.function() &&
      (cx.state->lambda || isInLambda(cx)))
    cx.node(e).type = typeInContext(v, cx);
  return e;
}

//===----------------------------------------------------------------------===//
// Access
//===----------------------------------------------------------------------===//

static bool isFriend(const Record &r, const Decl *d) { return d && std::ranges::find(r.friends, d) != r.friends.end(); }

// Whether `a`, which template <class T> friend struct A<T>::B; names, is `b` in some specialization of A.
static bool isSameMember(const Decl &a, const Decl &b) {
  const Record *const in_a = ownerOf(a), *const in_b = ownerOf(b);
  if (a.kind != b.kind || a.name != b.name || !in_a || !in_b)
    return false;
  auto template_of = [](const Record &r) {
    return r.instance && r.instance->from ? r.instance->from : as<Class>(r).tmpl;
  };
  if (!as<Class>(in_a)->is_open)
    return isSameMember(*in_a, *in_b);
  // The open class of a partial specialization and its instances have the same tree, but not the same template.
  return as<Class>(in_a)->tree == as<Class>(in_b)->tree ||
         (template_of(*in_a) && template_of(*in_a) == template_of(*in_b));
}

// Whether `d`, which is in `in`, is one of the members of all instances that a friend declaration names.
static bool isFriendMember(const Record &owner, const Decl &d, const Record *in) {
  const Instance *const i = in ? in->instance : nullptr;
  return i && std::ranges::any_of(owner.friends, [&](const Decl *e) {
           return e->kind == DeclKind::Using && e->name == d.name && as<UsingDecl>(e)->target == i->from;
         });
}

// The class that a copy for the deduction of its arguments stands for, or `r`.
static const Record *standsFor(const Record &r) {
  const Class *const c = as<Class>(r).made_by_guide;
  return c ? c : &r;
}

// Whether code of the class or function may use members of `owner` with the access.
static bool hasAccess(Unit &u, const Record &owner, Access access, const Record *object, const Record *r,
                      const Function *f) {
  if (!u.options.access_control)
    return true;
  for (; r; r = ownerOf(*r)) {
    if (standsFor(*r) == standsFor(owner) || isFriend(owner, r) ||
        (r->instance && isFriend(owner, r->instance->from)) || isFriend(owner, as<Class>(r)->tmpl) ||
        isFriend(owner, r->member_of) || isFriendMember(owner, *r, ownerOf(*r)))
      return true;
    const Template *const from = r->instance ? r->instance->from : nullptr;
    if (std::ranges::any_of(owner.friends,
                            [&](const Decl *d) { return isSameMember(*d, *r) || (from && isSameMember(*d, *from)); }))
      return true;
    // Static members can be named without completing their class.
    if (access == Access::Protected && (u.decls.completeBases(classOf(*r)), isDerivedFrom(*r, owner)) &&
        (!object || object == r || isDerivedFrom(*object, *r)))
      return true;
    if (r->function && r->function != f && hasAccess(u, owner, access, object, nullptr, r->function))
      return true;
  }
  if (!f)
    return false;
  // The friend can be a member of all classes made from a template.
  if (isFriendMember(owner, *f, f->parent) || isFriend(owner, f) ||
      (f->instance && isFriend(owner, f->instance->from)) || isFriend(owner, as<Fn>(f)->tmpl))
    return true;
  // A friend that a class defines is in the scope of that class.
  if (const FunctionTree *t = u.templates.definitionOf(as<Fn>(*f)).tree;
      t && t->specifiers && t->specifiers->is_friend) {
    const Template *const from = f->instance ? f->instance->from : nullptr;
    const auto [first, last] = u.friend_owners.equal_range(from ? static_cast<const Decl *>(from) : f);
    if (std::any_of(first, last, [&](const auto &i) { return hasAccess(u, owner, access, object, i.second, nullptr); }))
      return true;
  }
  return f->parent && hasAccess(u, owner, access, object, f->parent, nullptr);
}

static const Function *accessFunction(const Cx &cx) {
  return cx.access_function ? cx.access_function : cx.state ? cx.function() : nullptr;
}

bool Operators::mayAccess(const Cx &cx, const Record &owner, Access access, const Record *object) {
  if (hasAccess(u, owner, access, object, cx.access_class, accessFunction(cx)) ||
      (cx.alias_class && hasAccess(u, owner, access, object, cx.alias_class, nullptr)))
    return true;
  for (const BodyState::Lambda *l = cx.state ? cx.state->lambda : nullptr; l; l = l->outer_cx->state->lambda)
    if (hasAccess(u, owner, access, object, l->outer_cx->access_class, accessFunction(*l->outer_cx)))
      return true;
  // [temp.res.general]/6: what is wrong in a template that is not instantiated need not be reported. A friend function
  // template of the same name can be this one in a specialization, although it is declared with another expression:
  // range-v3 has "(bool)copyable<T>" in the friend declaration and "copyable<T>" in the definition of any_cast.
  const Function *const f = accessFunction(cx);
  return f && cx.env && cx.env->open && std::ranges::any_of(owner.friends, [&](const Decl *d) {
           return d->kind == DeclKind::Template && d->name == f->name && d->scope == f->scope;
         });
}

// Whether the members of `base` are members of `r` that have an access there: no base behind the direct one is private.
static bool isInheritedBase(const Record &r, const Record &base, bool is_direct) {
  return std::ranges::any_of(r.bases, [&](const BaseClass &b) {
    return (is_direct || b.access != Access::Private) &&
           (b.record == &base || isInheritedBase(*b.record, base, /*is_direct=*/false));
  });
}

bool Operators::mayUseBase(const Cx &cx, const Record &derived, const Record &base) {
  auto find = [&](auto &self, const Record &r) -> bool {
    if (&r == &base)
      return true;
    for (const BaseClass &b : r.bases)
      if (isDerivedFrom(*b.record, base) || b.record == &base)
        if ((b.access == Access::Public || mayAccess(cx, r, b.access)) && self(self, *b.record))
          return true;
    // A member or friend of `r` may use what is a private or protected member of `r`.
    return isInheritedBase(r, base, /*is_direct=*/true) && mayAccess(cx, r, Access::Private);
  };
  return cx.ignores_base_access || &derived == &base || !isDerivedFrom(derived, base) || find(find, derived);
}

// [class.access.base]/5: whether code here is in a member or friend of `object`, or of a base of it, that has the
// protected members of its base `owner`.
bool Operators::mayUseAsDerived(const Cx &cx, const Record &object, const Record &owner) {
  return (isInheritedBase(object, owner, /*is_direct=*/true) && mayAccess(cx, object, Access::Private)) ||
         std::ranges::any_of(object.bases, [&](const BaseClass &b) { return mayUseAsDerived(cx, *b.record, owner); });
}

bool Operators::checkBaseAccess(const Cx &cx, const Record &derived, const Record &base, SourceLoc loc) {
  return mayUseBase(cx, derived, base) ||
         cx.failTo(loc, "cannot cast '" + u.print(derived.type) + "' to its private base class '" + u.print(base.type) +
                            "'");
}

const DeclTree *treeOf(const Decl &d) {
  switch (d.kind) {
  case DeclKind::Function:
    return as<Fn>(d).tree;
  case DeclKind::Variable:
    return as<Var>(d).tree;
  case DeclKind::Field:
    return as<FieldDecl>(d).tree;
  case DeclKind::Record:
    return as<Class>(d).tree;
  case DeclKind::Enum:
    return as<EnumDecl>(d).tree;
  case DeclKind::Typedef:
    return as<Alias>(d).tree;
  case DeclKind::Template:
    return as<Tmpl>(d).tree;
  default:
    return nullptr;
  }
}

static bool isSameTree(const DeclTree *declared, const DeclTree *tree) {
  return declared && tree &&
         (declared == tree ||
          (declared->kind == DeclTreeKind::Template && as<TemplateTree>(declared)->pattern == tree));
}

// Whether the declarations that a using-declaration names, from the newest on, have `d` among them.
static bool namesDecl(const Symbol *s, const Decl &d) {
  const DeclTree *tree = treeOf(d);
  for (; s; s = s->prev) {
    if (s->entity == &d || isSameTree(s->tree, tree) || (d.kind == DeclKind::EnumConstant && s->name == d.name) ||
        (s->kind == SymbolKind::Using && namesDecl(s->target(), d)))
      return true;
    for (const Symbol *x : s->set())
      if (namesDecl(x, d))
        return true;
  }
  return false;
}

bool Operators::hasHiddenUsing(const Class &c) {
  const ClassTree *const definition = c.tree ? c.tree->definition : nullptr;
  return definition && definition->has_hidden_using;
}

// Whether code here may use the member `d` of `owner` by the name of the class `r`.
// `access`: that of the member in this class; Private in one of its bases is None.
bool Operators::mayUseMember(const Cx &cx, const Record &r, const Decl &d, const Record &owner, const Record *object,
                             std::optional<Access> &access) {
  access.reset();
  Class &c = classOf(r);
  const ClassTree *definition = c.tree && c.tree->definition ? c.tree->definition : c.tree;
  for (Symbol *s = definition && definition->inner ? definition->inner->find(d.name) : nullptr; s; s = s->prev) {
    if (s->kind != SymbolKind::Using)
      continue;
    // All conversion functions have one name, but it names those with its type.
    const bool is_conversion =
        d.kind == DeclKind::Function && as<Function>(d).function_kind == FunctionKind::Conversion;
    bool names_it = s->target() && !is_conversion && namesDecl(s->target(), d);
    if (!s->target() || is_conversion)
      if (const Decl *u_decl = u.lookup.memberAt(c, *s); u_decl && u_decl->kind == DeclKind::Using)
        names_it = std::ranges::any_of(as<Import>(u_decl)->found, [&](Decl *x) {
          // In an instance, a using-declaration can find another one.
          for (; x; x = x->kind == DeclKind::Using ? as<UsingDecl>(x)->target : nullptr)
            if (x == &d || isSameTree(treeOf(*x), treeOf(d)))
              return true;
          return false;
        });
    if (names_it)
      access = s->access;
  }
  if (access || &r == &owner) {
    // The class itself: its injected name is public.
    access = access.value_or(&d == &owner ? Access::Public : memberWithAccess(d).access);
    return *access == Access::Public || mayAccess(cx, r, *access, object);
  }
  bool is_usable_in_base = false;
  for (const BaseClass &b : r.bases) {
    if (b.record != &owner && !isDerivedFrom(*b.record, owner))
      continue;
    std::optional<Access> inner;
    is_usable_in_base |= mayUseMember(cx, *b.record, d, owner, object, inner) &&
                         (b.access == Access::Public || mayAccess(cx, r, b.access, object));
    // [class.paths]: the path that gives most access decides.
    if (inner && *inner != Access::Private)
      access = std::min(access.value_or(Access::Private), std::max(b.access, *inner));
  }
  return is_usable_in_base || (access && (*access == Access::Public || mayAccess(cx, r, *access, object)));
}

std::string Operators::nameOf(const Decl &d) {
  if (const Function *f = d.kind == DeclKind::Function ? &as<Function>(d) : nullptr) {
    if (f->function_kind == FunctionKind::Conversion)
      return "operator " + u.print(f->type.element());
    if (f->parent && f->parent->name &&
        (f->function_kind == FunctionKind::Constructor || f->function_kind == FunctionKind::Destructor))
      return (f->function_kind == FunctionKind::Destructor ? "~" : "") + std::string(f->parent->name->name);
  }
  return std::string(d.name ? d.name->name : "");
}

std::string Operators::nameOf(SpecialMember kind) {
  const bool is_copy = kind == SpecialMember::CopyConstructor || kind == SpecialMember::CopyAssignment;
  return std::string(kind == SpecialMember::DefaultConstructor ? "default"
                     : is_copy                                 ? "copy"
                                                               : "move") +
         (assigns(kind) ? " assignment operator" : " constructor");
}

void Operators::noteUnavailable(const Decl &d, const Attributes &a) {
  if (a.unavailable)
    unavailable.emplace(&d, *a.unavailable);
}

void Operators::findUnavailable(const Cx &cx, const Decl &d, SourceLoc loc) {
  const auto it = unavailable.find(&d);
  if (it == unavailable.end() || cx.ignores_access)
    return;
  if ((cx.state && cx.function() && unavailable.contains(cx.function())) ||
      unavailable.contains(cx.initialized_variable))
    return;
  for (const Env *e = cx.env; e; e = e->outer)
    if ((e->kind == Env::OfClass && unavailable.contains(e->cls)) ||
        (e->kind == Env::OfFrame && unavailable.contains(e->frame->function)))
      return;
  const Instance *const i = d.kind == DeclKind::Function ? as<Function>(d).instance
                            : d.kind == DeclKind::Record ? as<Record>(d).instance
                                                         : nullptr;
  const std::string message = "'" + (d.name ? nameOf(d) : u.print(d.type)) + (i && i->from ? print(i->args) : "") +
                              "' is unavailable" + (it->second.empty() ? "" : ": " + std::string(it->second));
  // It counts in the deduction of arguments, too.
  cx.errors->isQuiet() ? cx.errors->report(loc, message) : cx.errors->note(loc, message);
}

bool Operators::checkAccess(const Cx &cx, const Decl &d, SourceLoc loc, const Record *naming, const Record *object,
                            bool is_injected) {
  if (cx.ignores_access)
    return true;
  checkAvailable(cx, d, loc);
  const Decl &member = memberWithAccess(d);
  const Record *owner = is_injected ? as<Record>(&d) : ownerOf(member);
  const Access own = is_injected ? Access::Public : member.access;
  // An inherited constructor has the access of that of the base.
  if (d.kind == DeclKind::Function && as<Function>(d).inherited()) {
    const Function &from = *as<Function>(d).inherited();
    return (from.access == Access::Protected && owner &&
            hasAccess(u, *owner, Access::Protected, nullptr, cx.access_class, accessFunction(cx))) ||
           checkAccess(cx, from, loc);
  }
  if (!owner)
    return true;
  const bool has_path = naming && naming != owner && isDerivedFrom(*naming, *owner);
  if (own == Access::Public && !(has_path && (naming->has_hidden_base || hasHiddenUsing(classOf(*naming)))))
    return true;
  ++u.num_access_checks;
  std::optional<Access> access;
  const auto *const f = d.kind == DeclKind::Function ? as<Function>(&d) : nullptr;
  if (f && f->function_kind == FunctionKind::Constructor)
    object = cx.initialized_base == owner ? nullptr : owner;
  else if ((f && f->is_static_member) || cx.is_base_assignment)
    object = nullptr;
  auto may_use = [&] {
    return has_path ? mayUseMember(cx, *naming, d, *owner, object, access) ||
                          (access == Access::Protected && object && mayUseAsDerived(cx, *object, *naming))
                    : mayAccess(cx, *owner, own, object) ||
                          (own == Access::Protected && object && mayUseAsDerived(cx, *object, *owner));
  };
  if (owner->is_lambda || may_use())
    return true;
  // Only a complete class knows its friends.
  for (const Record *r : {owner, has_path ? naming : owner})
    if (Class &c = classOf(*r); !c.is_complete)
      if ((!u.decls.complete(c) && c.bases_known != State::Known) || may_use())
        return true;
  // An instance can be a friend or have the class as a base.
  if (isInOpenClass(accessFunction(cx)) && (own == Access::Protected || !owner->friends.empty()))
    return true;
  if (const ClassTree *t = classOf(*owner).tree; t && t->has_broken_member)
    return cx.errors->silence(), false;
  const std::string kind = access.value_or(own) == Access::Protected ? "protected" : "private";
  const std::string type = "'" + u.print(owner->type) + "'";
  const FunctionKind of = f ? f->function_kind : FunctionKind::Plain;
  if (of == FunctionKind::Constructor || of == FunctionKind::Destructor)
    return cx.followTo(loc,
                       "calling a " + kind + (of == FunctionKind::Constructor ? " constructor" : " destructor") +
                           " of class " + type,
                       {owner->type});
  return cx.failTo(loc, "'" + nameOf(d) + "' is a " + kind + " member of " + type);
}

// The class around code that has the member `d` of a base without a qualifier; null if that is of no base.
static const Record *namingClassOf(const Cx &cx, const Decl &d) {
  const Record *const owner = ownerOf(memberWithAccess(d));
  const Function *const f = owner ? accessFunction(cx) : nullptr;
  for (const Record *r = cx.access_class ? cx.access_class
                         : f             ? f->parent
                                         : nullptr;
       owner && r && r != owner; r = ownerOf(*r))
    if (isDerivedFrom(*r, *owner))
      return r;
  const BodyState::Lambda *const l = owner && cx.state ? cx.state->lambda : nullptr;
  return l ? namingClassOf(*l->outer_cx, d) : nullptr;
}

bool Operators::checkMemberAccess(const Cx &cx, const Decl &d, SourceLoc loc) {
  return checkAccess(cx, d, loc, namingClassOf(cx, d));
}

// The class whose member the class or the function around it is, or null.
static const Record *classAround(const Record &r) {
  return !ownerOf(r) && r.function ? r.function->parent : ownerOf(r);
}

bool Operators::checkNamedType(const Cx &cx, const Decl &d, SourceLoc loc, const Record *naming, bool is_injected) {
  const Record *owner = is_injected ? as<Record>(&d) : ownerOf(d);
  if (!owner || cx.ignores_access)
    return true;
  const Function *f = accessFunction(cx);
  for (const Record *r = cx.access_class ? cx.access_class
                         : f             ? f->parent
                                         : nullptr;
       r && (!naming || d.access == Access::Protected); r = classAround(*r)) {
    u.decls.completeBases(classOf(*r));
    if (naming)
      continue;
    if (r == owner || isDerivedFrom(*r, *owner))
      naming = r;
  }
  // The type of a friend may name it, but only the type tells which function that is.
  if (const auto *own = as<Fn>(f); f && own->typed == State::InProgress) {
    if (own->tree && own->tree->specifiers && own->tree->specifiers->is_friend)
      return true;
    // A class that is read lazily does not know its friends before it is complete. A member can be of a class in
    // `owner`, which has to be complete first.
    if (d.access != Access::Public && !f->parent)
      u.decls.complete(classOf(*owner));
    if (std::ranges::any_of(owner->friends, [&](const Decl *e) { return e->name == f->name; }))
      return true;
  }
  return checkAccess(cx, d, loc, naming, nullptr, is_injected);
}

//===----------------------------------------------------------------------===//
// Names
//===----------------------------------------------------------------------===//

NodeId Operators::memberOf(const Cx &cx, NodeId object, const Field &f, SourceLoc loc) {
  const NodeId m = u.nodes.member(cx, object, &f, loc);
  return m != Bad && f.type->isReference() ? u.init.referTo(cx, u.nodes.add(cx, NodeKind::Load, f.type, loc, m), loc)
                                           : m;
}

// `object`: of the class that has the field, of one derived from it, or around the union without a name with it.
NodeId Operators::accessField(const Cx &cx, NodeId object, const Field &f, SourceLoc loc) {
  if (object == Bad)
    return Bad;
  const Record &owner = *ownerOf(f);
  if (!cx.node(object).isLValue())
    object = u.init.materialize(cx, object, loc);
  if (object != Bad && cx.typeOf(object)->record != &owner && !owner.name && ownerOf(owner))
    for (const Field *g : ownerOf(owner)->fields)
      if (g->is_anonymous && g->type->record == &owner) {
        object = accessField(cx, object, *g, loc);
        break;
      }
  if (object != Bad && cx.typeOf(object)->record != &owner)
    object = u.overloading.toBase(cx, object, owner, loc);
  return object == Bad ? Bad : memberOf(cx, object, f, loc);
}

// object.value => (void)object, value
NodeId Operators::evaluateObject(const Cx &cx, NodeId object, NodeId value, SourceLoc loc) {
  if (object == NodeId::None || value == Bad || cx.node(object).is(NodeKind::DeclRef) || cx.is_unevaluated)
    return value;
  const Node v = cx.node(value);
  const NodeId r = u.nodes.add(cx, NodeKind::Comma, v.type, loc, u.nodes.toVoid(cx, object), value);
  // Implicit: for decltype, p->s is a name and no comma expression.
  if (r != Bad)
    cx.node(r).flags = (v.flags & (Node::LValue | Node::XValue)) | Node::Implicit;
  return r;
}

NodeId Operators::overloadSet(const Cx &cx, const Overloads &o, NodeId object, unsigned flags, SourceLoc loc) {
  const auto number = NodeId(uint32_t(u.overloads.size()));
  u.overloads.push_back(o);
  const NodeId e = u.nodes.add(cx, NodeKind::OverloadSet, u.types.get(TypeKind::Overload), loc, object, number);
  if (e == Bad)
    return Bad;
  cx.node(e).decl = o.decls.empty() ? nullptr : o.decls[0];
  cx.node(e).extra = flags;
  return e;
}

NodeId Operators::memberConstant(const Cx &cx, const Decl &d, SourceLoc loc) {
  const Record *owner = ownerOf(d);
  if (!owner->name && d.kind == DeclKind::Field && ownerOf(*owner)) {
    const Record *const named = namedOwnerOf(d);
    u.decls.completeUnlessTyping(classOf(*named));
    owner = memberClass(as<Field>(d)).first;
    // Of an unnamed structure with a member of its own, or in the class that is being defined.
    if (owner != named)
      return cx.unsupported(loc, "pointer to a member of an anonymous union");
  }
  if (d.kind == DeclKind::Function)
    u.decls.typeOf(as<Function>(d));
  else // The offset comes with the complete class.
    u.decls.completeUnlessTyping(as<Class>(*d.scope->owner));
  return u.nodes.memberConstant(cx, u.types.memberPointerTo(d.type, owner->type), &d, 0, loc);
}

// A function, or a template of functions, that needs no object.
static bool isStaticFunction(const Decl &d) {
  const DeclTree *tree = treeOf(d);
  if (tree && tree->kind == DeclTreeKind::Template)
    tree = as<TemplateTree>(tree)->pattern;
  if (!tree) {
    const auto &f = as<Function>(d);
    return d.kind == DeclKind::Function && f.is_static_member && !f.hasExplicitObject();
  }
  const auto &f = *as<FunctionTree>(tree);
  const bool allocates = f.function_kind == FunctionKind::Operator && (f.op == Tok::New || f.op == Tok::Delete);
  return f.is_static || allocates;
}

NodeId Operators::nameDecl(const Cx &cx, const Overloads &o, NodeId object, bool is_qualified, SourceLoc loc) {
  if (object == Bad)
    return Bad;
  Decl *d = nullptr;
  for (Decl *x : o.decls)
    if (!d || (isTypeLikeDecl(d) && !isTypeLikeDecl(x)))
      d = x;
  Decl *target = targetOf(d);
  if (u.references)
    u.references->choose(cx, loc, *target, /*is_guess=*/isFunctionLike(target));
  const bool has_object = object != NodeId::None;
  const bool is_member_address = cx.is_address_operand && is_qualified;
  auto with_object = [&](NodeId value) { return evaluateObject(cx, object, value, loc); };
  // The class in front of the name says which base is meant if there are more of them.
  // `may_be_static`: a static function can be chosen, so that an ambiguous base is no error yet.
  auto to_named = [&](NodeId whole, const Decl &member, bool may_be_static = false) {
    if (whole == Bad || !is_qualified || !o.naming || !ownerOf(member))
      return whole;
    const Record &from = *cx.typeOf(whole)->record, &named = *o.naming;
    auto is_ambiguous_base = [&](const Record &base) {
      SmallVector<uint32_t> path;
      return findBasePath(from, base, path) > 1;
    };
    // struct B : A { using A::f; void f(int); }; also finds functions of A.
    auto has_ambiguous_owner = [&] {
      return std::ranges::any_of(o.decls, [&](Decl *x) {
        const Decl &member = *targetOf(x);
        return ownerOf(member) && is_ambiguous_base(*namedOwnerOf(member));
      });
    };
    // The class in front of the name must be one subobject, even if the member is in a virtual base of it.
    const bool is_ambiguous =
        &named != &from && isDerivedFrom(from, named) && (has_ambiguous_owner() || is_ambiguous_base(named));
    if (!is_ambiguous || (may_be_static && is_ambiguous_base(named) && has_ambiguous_owner()))
      return whole;
    const NodeId written = whole;
    // make().B::m()
    if (!cx.node(whole).isLValue())
      whole = u.init.materialize(cx, whole, loc);
    const NodeId base = u.overloading.toBase(cx, whole, named, loc);
    // Implicit: the access to a protected member and an explicit object parameter depend on `written`.
    if (base != Bad)
      for (NodeId i = base; i != written; i = cx.node(i).a)
        cx.node(i).flags |= Node::Implicit;
    return base;
  };
  // Whether `own`, the class of *this, is or is derived from the class in front of the name: in a member of a base B of
  // D, D::x does not mean this->D::x.
  auto has_named = [&](const Record &own) {
    return !is_qualified || !o.naming || &own == o.naming || isDerivedFrom(own, *o.naming);
  };
  // Returns false after an error: &D::x, sizeof(D::x) and d.f(), where D, the class `in`, has more than one base with
  // the member.
  auto check_subobject = [&](const Decl &member, const Record *in) {
    SmallVector<uint32_t> path;
    const Record *const owner = in && d == target ? namedOwnerOf(member) : nullptr;
    if (!owner || owner == in || findBasePath(*in, *owner, path) < 2)
      return true;
    cx.fail(loc, "non-static member '" + nameOf(member) + "' found in multiple base-class subobjects of type '" +
                     u.print(owner->type) + "'");
    return false;
  };
  // [class.access.base]/5: the class in front of the name, otherwise that of the object.
  const Record *const whole = has_object ? cx.typeOf(object)->record : nullptr;
  const Record *const naming = is_qualified && (o.naming || !whole) ? o.naming : whole ? whole : namingClassOf(cx, *d);
  switch (target->kind) {
  case DeclKind::EnumConstant:
    // A using-declaration gives it an access of its own.
    if (!checkAccess(cx, *d, loc, naming))
      return Bad;
    return with_object(u.nodes.constant(cx, as<EnumConstant>(target)->value, target->type, loc));
  case DeclKind::Value:
    return u.templates.valueOf(cx, as<ValueDecl>(target)->arg, loc);
  case DeclKind::Variable:
    if (!checkAccess(cx, *target, loc, naming))
      return Bad;
    if (as<Variable>(*target).is_repeated)
      return cx.fail(loc, "ambiguous reference to placeholder '_', which is defined multiple times");
    return with_object(nameVariable(cx, as<Variable>(*target), loc));
  case DeclKind::Field: {
    const Field &f = as<Field>(*target);
    if (!u.lookup.checkPlaceholder(cx, f, loc) ||
        !checkAccess(cx, f, loc, naming,
                     whole               ? whole
                     : is_member_address ? naming
                                         : nullptr) ||
        (whole && naming != whole && isDerivedFrom(*whole, *naming) && !checkBaseAccess(cx, *whole, *naming, loc)))
      return Bad;
    // In a template that is no instance, the object has no record.
    const Record &owner = *ownerOf(f);
    const bool is_open = as<Class>(owner).is_open;
    auto access = [&](NodeId whole) {
      if (!is_open)
        return accessField(cx, to_named(whole, f), f, loc);
      return whole == Bad ? Bad : memberOf(cx, whole, f, loc);
    };
    if (has_object)
      return access(object);
    if (is_member_address && !check_subobject(f, o.naming))
      return Bad;
    if (is_member_address)
      return f.is_bit_field ? cx.fail(loc, "address of bit-field requested") : memberConstant(cx, f, loc);
    const QualType this_type = thisTypeIn(cx);
    if (is_open && this_type && this_type.element()->canonical == owner.type->canonical)
      return access(u.classes.thisObject(cx, loc));
    const Record *own = this_type && this_type.element()->isRecord() ? this_type.element()->record : nullptr;
    const Record *named = namedOwnerOf(f, own);
    if (own && (own == named || isDerivedFrom(*own, *named)) && has_named(*own))
      return is_qualified && o.naming && own != o.naming && !checkBaseAccess(cx, *own, *o.naming, loc)
                 ? Bad
                 : access(u.classes.thisObject(cx, loc));
    if (!check_subobject(f, is_qualified ? o.naming : nullptr))
      return Bad;
    if (cx.is_unevaluated) {
      // sizeof(S::x)
      const NodeId any = u.nodes.opaque(cx, u.types.pointerTo(named->type), loc);
      return access(u.nodes.dereference(cx, any, loc));
    }
    const Fn *const in = cx.function();
    auto name_of = [&](const Record &r) { return r.name ? std::string(r.name->name) : u.print(r.type); };
    for (const Record *r = in ? in->parent : nullptr; r && !r->is_lambda; r = Templates::classAround(r->scope))
      if (Templates::classAround(r->scope) == named)
        return cx.fail(loc, "use of non-static data member '" + nameOf(f) + "' of '" + name_of(*named) +
                                "' from nested type '" + name_of(*in->parent) + "'");
    const bool is_in_static = in && in->is_static_member && in->parent && !in->parent->is_lambda;
    return cx.fail(loc, is_in_static ? "invalid use of member '" + nameOf(f) + "' in static member function"
                                     : "invalid use of non-static data member '" + nameOf(f) + "'");
  }
  case DeclKind::Template: {
    auto &tmpl = as<Tmpl>(*target);
    if (tmpl.template_kind == Template::Variable || tmpl.template_kind == Template::Concept) {
      if (!o.has_args)
        return cx.fail(loc, "use of template " + quotedName(tmpl) + " requires template arguments");
      if (tmpl.template_kind == Template::Concept) {
        const bool holds = u.templates.isSatisfied(cx, tmpl, o.args, loc);
        return cx.failed() ? Bad : u.nodes.constant(cx, holds, u.types.get(TypeKind::Bool), loc);
      }
      if (!checkAccess(cx, tmpl, loc, naming))
        return Bad;
      Var *v = u.templates.variableOf(cx, tmpl, o.args, loc);
      return v ? with_object(nameVariable(cx, *v, loc)) : Bad;
    }
    if (tmpl.template_kind != Template::Function)
      break;
    [[fallthrough]];
  }
  case DeclKind::Function: {
    unsigned flags = is_qualified ? unsigned(Qualified) : 0;
    const Record *const owner = ownerOf(*target);
    const auto num_static =
        owner ? std::ranges::count_if(o.decls, [](Decl *x) { return isStaticFunction(*targetOf(x)); }) : 0;
    if (has_object) {
      // A static function does not need to know which base is meant.
      if (num_static != ptrdiff_t(o.decls.size()))
        object = to_named(object, *target, num_static);
    } else if (owner) {
      const QualType type = thisTypeIn(cx);
      const Record *own = type && type.element()->isRecord() ? type.element()->record : nullptr;
      if (num_static != ptrdiff_t(o.decls.size()) && own && (own == owner || isDerivedFrom(*own, *owner)) &&
          has_named(*own) && !is_member_address) {
        // What is called decides whether a lambda captures this.
        object = to_named(num_static && isInLambda(cx) ? u.nodes.dereference(cx, u.nodes.opaque(cx, type, loc), loc)
                                                       : u.classes.thisObject(cx, loc),
                          *target, num_static);
        flags |= ImplicitObject;
      } else if (num_static != ptrdiff_t(o.decls.size()) &&
                 !check_subobject(*target, is_qualified ? o.naming : nullptr)) {
        return Bad;
      }
    }
    if (object == Bad ||
        (object != NodeId::None && num_static != ptrdiff_t(o.decls.size()) && !check_subobject(*target, naming)))
      return Bad;
    Overloads named = o;
    if (!named.naming)
      named.naming = naming;
    return overloadSet(cx, named, object, flags, loc);
  }
  default:
    break;
  }
  return cx.follow(loc, "unexpected type name " + quotedName(*d) + ": expected expression", {quotedName(*d)});
}

NodeId Operators::noLiteral(const Cx &cx, NodeId e) {
  if (e != Bad && cx.node(e).is(NodeKind::IntConst))
    cx.node(e).flags &= ~Node::Literal;
  return e;
}

NodeId Operators::name(const Cx &cx, const NameTree &n, SourceLoc loc) {
  const std::string_view word = n.id ? n.id->name : "";
  if (word == "__builtin_operator_new" || word == "__builtin_operator_delete") {
    if (u.since(LangOptions::CXX17))
      u.builtins.alignmentType();
    NameTree global = n;
    global.id = u.lookup.special(word.ends_with("new") ? "operator new" : "operator delete");
    global.symbol = u.global.find(global.id), global.is_global = true;
    return name(cx, global, loc);
  }
  const bool may_be_builtin = n.id && n.id->builtin && word.starts_with("__") && !n.scope() && !n.scope_type();
  SmallVector<Decl *> found;
  Class *naming = nullptr;
  if (!u.lookup.find(cx, n, found, !n.isQualified() || may_be_builtin, &naming))
    return Bad;
  if (n.function_kind == FunctionKind::Constructor)
    return cx.fail(loc, "qualified reference to '" + std::string(naming && naming->name ? naming->name->name : word) +
                            "' is a constructor name rather than a type in this context");
  if (n.function_kind == FunctionKind::Conversion && n.type()) {
    const QualType self = thisTypeIn(cx), type = u.type_trees.of(cx, *n.type());
    if (!type)
      return Bad;
    const QualType object = self ? self.element() : self;
    // In a template the class is not a record.
    const Record *r = n.isQualified() && naming ? naming : object && object->isRecord() ? object->record : nullptr;
    SmallVector<Decl *> conversions;
    if (r)
      u.overloading.findConversion(cx, *r, type, conversions);
    // [over.over]: a function eliminates instances of templates.
    auto is_instance = [](const Decl *d) { return bool(as<Function>(d)->instance); };
    if (cx.is_address_operand && !std::ranges::all_of(conversions, is_instance))
      erase_if(conversions, is_instance);
    if (cx.is_address_operand && n.isQualified() && conversions.size() == 1)
      return addressOfFunction(cx, as<Function>(*targetOf(conversions[0])), AddressTaken | Qualified, loc, r);
    if (!conversions.empty() || (r && !type->is_dependent))
      found = std::move(conversions);
    if (found.empty() && object && object->is_dependent)
      return u.nodes.open(cx, loc);
    if (found.empty() && r && r->name && n.isQualified())
      return cx.follow(loc, "no member named 'operator " + u.print(type) + "' in '" + u.print(r->type) + "'",
                       {type, r->type}, /*is_lookup=*/true);
    if (found.empty())
      return cx.fail(loc, "use of undeclared 'operator " + u.print(type) + "'");
  }
  if (found.empty() && word == "__null")
    return u.nodes.literal(cx, 0, u.types.get(TypeKind::Long), loc);
  ArgList args;
  if (n.has_args && !u.templates.explicitArgs(cx, found, n.args(), args))
    return Bad;
  Overloads o;
  o.decls = u.arena.copy(std::span<Decl *const>(found));
  o.has_args = n.has_args;
  o.args = u.arena.copy(std::span<const TemplateArg>(args));
  o.naming = naming;
  // Nor do the types of arguments find more after a function that a block declares.
  const bool is_of_block =
      n.symbol && n.symbol->kind == SymbolKind::Function && n.symbol->scope && n.symbol->scope->kind == Scope::Block;
  o.name = n.isQualified() || is_of_block ? nullptr : &n;
  if (!found.empty())
    return nameDecl(cx, o, NodeId::None, n.isQualified(), loc);
  if (may_be_builtin) {
    Function *f = u.builtins.builtinFunction(n.id->builtin, n.id, loc);
    return f ? u.nodes.reference(cx, f, loc) : cx.unsupported(loc, "'" + std::string(word) + "'");
  }
  if (u.isBroken(n.id))
    return cx.follow(loc, {});
  if (n.isQualified() || n.is_member_or_missing)
    return cx.fail(loc, "use of undeclared identifier '" + std::string(word) + "'");
  // An explicit specialization of the enumeration need not have it.
  if (const Symbol *const s = n.symbol; s && s->kind == SymbolKind::Enumerator && s->scope->kind == Scope::Class)
    if (const Class *const in = u.lookup.classOfMember(cx, *s, nullptr))
      return cx.fail(loc, "enumerator '" + std::string(word) + "' does not exist in instantiation of '" +
                              u.print(in->type) + "'");
  // The types of the arguments of a call may know it.
  return overloadSet(cx, o, NodeId::None, 0, loc);
}

NodeId Operators::memberCXX(const Cx &outer, NodeId e, bool is_arrow, const NameTree &n, SourceLoc loc) {
  Cx cx = outer;
  cx.is_address_operand = false;
  e = resolveName(cx, e);
  if (is_arrow) {
    for (unsigned depth = 0; e != Bad && cx.typeOf(e)->isRecord(); ++depth) {
      if (depth == 100)
        return cx.fail(loc, "circular pointer delegation");
      if (!u.nodes.requireComplete(cx, cx.typeOf(e), loc))
        return Bad;
      SmallVector<Decl *> found;
      if (!findOperator(u, cx, *cx.typeOf(e)->record, "operator->", found, loc))
        return Bad;
      if (found.empty())
        return cx.fail(loc, "member reference type '" + u.print(cx.typeOf(e)) +
                                "' is not a pointer; did you mean to use '.'?");
      Function *f = u.overloading.resolve(cx, found, e, {}, {}, false, "operator->", loc);
      if (!f)
        return Bad;
      e = buildCall(cx, *f, e, {}, loc);
    }
    if (e != Bad)
      e = u.nodes.dereference(cx, u.nodes.rvalue(cx, e), loc);
  }
  if (e == Bad)
    return Bad;
  const QualType type = cx.typeOf(e);
  if (type->isVector() && type->is_ext && n.id && n.function_kind == FunctionKind::Plain)
    return u.nodes.vectorComponents(cx, e, n.id, loc);
  if (!type->isRecord()) {
    // p->~T() does nothing but evaluate p.
    if (n.function_kind != FunctionKind::Destructor)
      return cx.fail(loc, "member reference base type '" + u.print(type) + "' is not a structure or union");
    const QualType destroyed = n.type() ? u.type_trees.of(cx, *n.type()) : type;
    if (!destroyed)
      return Bad;
    if (type->isArray() || type->isFunction() || type->isVoid())
      return cx.fail(loc, "object expression of non-scalar type '" + u.print(type) +
                              "' cannot be used in a pseudo-destructor expression");
    if (!u.overloading.isSameUnqualified(type, destroyed))
      return cx.fail(loc, "the type of object expression ('" + u.print(type) +
                              "') does not match the type being destroyed ('" + u.print(destroyed) +
                              "') in pseudo-destructor expression");
    return u.nodes.toVoid(cx, e);
  }
  // Signatures in a class can use the members before them.
  Class &r = classOf(*type->record);
  const bool is_inside = Lookup::isIn(cx, r);
  // The members of a class are also declared in order where lamvil knows all of them.
  if (!is_inside && u.lookup.visibleOrder(cx, r) != ~0u) {
    ++u.decls.num_unfinished;
    return cx.fail(loc, "member access into incomplete type '" + u.print(type) + "'");
  }
  if (!(is_inside && (r.is_being_defined || u.decls.isTypingMember(r))) &&
      !u.nodes.requireComplete(cx, type, loc, "member access into incomplete type"))
    return Bad;
  if (n.function_kind == FunctionKind::Destructor) {
    // The class of the object has its own name.
    const NameTree *const named = n.type() && n.type()->kind == TypeTreeKind::Name ? n.type()->name : nullptr;
    bool is_own = named && !named->isQualified() && named->id == r.name;
    if (is_own && named->has_args) {
      ArgList args;
      if (!u.templates.argsOf(cx, named->args(), args))
        return Bad;
      is_own = r.instance && std::ranges::equal(args, r.instance->args);
    }
    // ~C and B::~C can name a member of the class, too.
    const bool is_member = named && !is_own && !named->isQualified() && (!n.scope() || !n.scope()->isQualified());
    const Lookup::Place place = is_member ? u.lookup.placeOf(cx, r, named->id, /*is_type=*/true, loc) : Lookup::Place();
    if (cx.failed())
      return Bad;
    Decl *const d = place.symbol && !named->has_args ? u.lookup.entityOf(cx, *place.symbol, place.owner) : nullptr;
    QualType destroyed = d ? u.type_trees.ofDecl(cx, d) : QualType();
    if (!destroyed || (named->symbol && !u.overloading.isSameUnqualified(destroyed, type)))
      destroyed = n.type() && !is_own ? u.type_trees.of(cx, *n.type()) : type;
    if (!destroyed)
      return Bad;
    if (!destroyed->isRecord() && !destroyed->is_dependent)
      return cx.fail(loc, "destructor type '" + u.print(destroyed) +
                              "' in object destruction expression does not match the type '" + u.print(type) +
                              "' of the object being destroyed");
    if (destroyed->isRecord() && destroyed->record != &r)
      e = u.overloading.toBase(cx, e, *destroyed->record, loc);
    return e == Bad ? Bad : destroyNode(cx, e, r, n.isQualified(), loc);
  }
  SmallVector<Decl *> found;
  Class *naming = &r;
  // The first name before "::" is looked up in the class first: w.W::W::n, where w is a W<int>.
  SmallVector<const NameTree *> scopes;
  for (const NameTree *s = n.scope(); s; s = s->scope())
    scopes.insert(scopes.begin(), s);
  const NameTree *scope = !scopes.empty() && !scopes[0]->isQualified() && (!scopes[0]->has_args || !scopes[0]->symbol)
                              ? scopes[0]
                              : nullptr;
  auto type_of = [&](const NameTree &s, const Lookup::Place &place) {
    Decl *const d = place.symbol ? u.lookup.entityOf(cx, *place.symbol, place.owner) : nullptr;
    if (!d || !s.has_args)
      return d ? u.type_trees.ofDecl(cx, d) : QualType();
    NameTree known = s;
    known.symbol = place.symbol, known.setIn(place.owner, u.arena);
    return u.type_trees.ofName(cx, known);
  };
  const Lookup::Place place =
      scope ? u.lookup.placeOf(cx, r, scope->id, /*is_type=*/true, loc, scope->has_args) : Lookup::Place();
  if (cx.failed())
    return Bad;
  // The type of a name in front of "::", a member of the class `of`; null after an error. The injected-class-name of a
  // private base is inaccessible, too.
  auto named_in = [&](const NameTree &s, const Lookup::Place &at, const Class &of) {
    const QualType t = type_of(s, at);
    const Decl *const d = t && at.symbol ? u.lookup.entityOf(cx, *at.symbol, at.owner) : nullptr;
    return !d || checkNamedType(cx, *d, loc, &of, at.symbol->is_injected && d->kind == DeclKind::Record) ? t
                                                                                                         : QualType();
  };
  if (scope && (place.symbol || !scope->symbol)) {
    QualType named = named_in(*scope, place, r);
    for (const NameTree *s : std::span(scopes).subspan(1)) {
      if (!named || !named->isRecord())
        break;
      scope = s;
      Class &of = classOf(*named->record);
      named = named_in(*s, u.lookup.placeOf(cx, of, s->id, /*is_type=*/true, loc, s->has_args), of);
    }
    if (cx.failed())
      return Bad;
    if (named && named->isEnum()) {
      auto &e = as<EnumDecl>(*named->enumeration);
      u.decls.complete(e);
      std::ranges::copy_if(e.slots, std::back_inserter(found), [&](const Decl *d) { return d && d->name == n.id; });
    } else if (!named || !named->isRecord()) {
      return cx.failed()
                 ? Bad
                 : cx.fail(loc, "use of undeclared identifier '" + std::string(scope->id ? scope->id->name : "") + "'");
    } else {
      naming = &classOf(*named->record);
      if (n.function_kind != FunctionKind::Conversion && !u.lookup.findMembers(cx, *naming, n.id, found, loc) &&
          cx.failed())
        return Bad;
    }
  } else if (n.isQualified() ? !u.lookup.find(cx, n, found, true, &naming)
                             : n.function_kind != FunctionKind::Conversion &&
                                   !u.lookup.findMembers(cx, r, n.id, found, loc) && cx.failed()) {
    return Bad;
  }
  if (n.function_kind == FunctionKind::Conversion && n.type() && naming) {
    const QualType to = u.type_trees.of(cx, *n.type());
    if (!to)
      return Bad;
    found.clear();
    u.overloading.findConversion(cx, *naming, to, found);
    if (found.empty())
      return cx.failed()
                 ? Bad
                 : cx.follow(loc, "no member named 'operator " + u.print(to) + "' in '" + u.print(naming->type) + "'",
                             {to, naming->type}, /*is_lookup=*/true);
  }
  auto word = [&] { return "'" + std::string(n.id ? n.id->name : "") + "'"; };
  if (found.empty() && u.isBroken(n.id))
    return cx.follow(loc, {});
  if (found.empty())
    return cx.follow(loc, "no member named " + word() + " in '" + u.print(type) + "'", {type}, /*is_lookup=*/true);
  if (n.function_kind == FunctionKind::Constructor)
    return cx.unsupported(loc, "explicit constructor call");
  // x.E::Value, where E is no member of the class.
  if (const Decl *d = n.isQualified() ? found[0] : nullptr; d && d->kind == DeclKind::EnumConstant)
    if (const Record *in = d->type->isEnum() ? ownerOf(*d->type->enumeration) : nullptr;
        !in || (in != &r && !isDerivedFrom(r, *in)))
      return cx.fail(loc, word() + " is not a member of class '" + u.print(type) + "'");
  if (naming && naming != &r && !isDerivedFrom(r, *naming))
    return cx.fail(loc, word() + " is not a member of class '" + u.print(type) + "'");
  if (!u.lookup.checkTemplateKeyword(cx, n, found))
    return Bad;
  ArgList args;
  if (n.has_args && !u.templates.explicitArgs(cx, found, n.args(), args))
    return Bad;
  Overloads o;
  o.decls = u.arena.copy(std::span<Decl *const>(found));
  o.has_args = n.has_args;
  o.args = u.arena.copy(std::span<const TemplateArg>(args));
  o.naming = naming;
  return nameDecl(cx, o, e, n.isQualified(), loc);
}

//===----------------------------------------------------------------------===//
// Operators
//===----------------------------------------------------------------------===//

NodeId Operators::unaryCXX(const Cx &cx, Tok op, NodeId e, SourceLoc loc) {
  if (e == Bad)
    return Bad;
  const Node n = cx.node(e);
  if (op == Tok::Amp) {
    if (n.is(NodeKind::OverloadSet)) {
      cx.node(e).extra |= AddressTaken;
      return e;
    }
    if (n.is(NodeKind::MemberConstant) && !(n.flags & Node::Paren))
      return e;
  } else {
    e = resolveName(cx, e);
    if (e == Bad)
      return Bad;
  }
  if (op != Tok::Real && op != Tok::Imag) {
    NodeId args[] = {e};
    if (NodeId r = u.overloading.overloadedOperator(cx, op, args, loc); r != NodeId::None)
      return r;
    e = args[0];
  }
  if (e == Bad)
    return Bad;
  if (op == Tok::Amp) {
    if (cx.typeOf(e)->isFunction())
      return u.nodes.rvalue(cx, e);
    if (!cx.node(e).isLValue() || cx.node(e).isXValue())
      return cx.fail(loc, "cannot take the address of an rvalue of type '" + u.print(cx.typeOf(e)) + "'");
    return u.init.addressOfObject(cx, e, loc);
  }
  if (op == Tok::Exclaim) {
    if (cx.typeOf(e)->isVector())
      return u.nodes.compareWithZero(cx, NodeKind::Equal, u.nodes.rvalue(cx, e), loc);
    e = u.init.contextualBool(cx, e);
    if (e == Bad || u.nodes.isOpen(cx, e))
      return e;
    if (u.nodes.isIntConst(cx, e))
      return u.nodes.constant(cx, !cx.node(e).int_value, u.types.get(TypeKind::Bool), loc);
    return u.nodes.add(cx, NodeKind::LogicalNot, u.types.get(TypeKind::Bool), loc, e);
  }
  if (cx.typeOf(e)->isEnum() && cx.typeOf(e)->enumeration->is_scoped)
    return cx.fail(loc, "invalid argument type '" + u.print(cx.typeOf(e)) + "' to unary expression");
  if (op == Tok::Plus)
    if (const NodeId value = u.nodes.rvalue(cx, e); value == Bad || cx.typeOf(value)->isPointer())
      return value;
  return noLiteral(cx, u.nodes.unary(cx, op, e, loc));
}

NodeId Operators::updateCXX(const Cx &cx, Tok op, NodeId e, SourceLoc loc, bool is_postfix) {
  if (e == Bad)
    return Bad;
  NodeId args[] = {e};
  if (NodeId r = u.overloading.overloadedOperator(cx, op, args, loc, is_postfix); r != NodeId::None)
    return r;
  e = args[0];
  if (e == Bad || !u.nodes.checkIncrement(cx, e, op, loc))
    return Bad;
  const bool may_be_bool = op == Tok::PlusPlus && !u.since(LangOptions::CXX17);
  if ((cx.typeOf(e)->isBool() && !may_be_bool) || cx.typeOf(e)->isEnum()) {
    const std::string verb = op == Tok::PlusPlus ? "increment" : "decrement";
    return cx.fail(loc, cx.typeOf(e)->isEnum()
                            ? "cannot " + verb + " expression of enum type '" + u.print(cx.typeOf(e)) + "'"
                        : op == Tok::MinusMinus ? "cannot decrement expression of type bool"
                                                : "ISO C++17 does not allow incrementing expression of type bool");
  }
  NodeId r = u.nodes.compoundAssign(cx, op == Tok::PlusPlus ? NodeKind::Add : NodeKind::Sub, e,
                                    u.nodes.constant(cx, 1, u.types.intType(), loc), loc, is_postfix);
  if (!is_postfix && r != Bad && cx.node(r).is(NodeKind::Update))
    cx.node(r).flags |= Node::LValue, cx.node(r).type = cx.typeOf(e), cx.node(r).extra = 1;
  return r;
}

// What pointers to `a` and `b` have in common if they only differ in qualifiers; null if they do not. `differs`:
// whether they have different ones here or further inside; then what is around that is const, too.
static QualType combineQualifiers(TypeTable &types, QualType a, QualType b, bool &differs) {
  const bool are_members = a->isMemberPointer() && b->isMemberPointer();
  QualType type = a.unqualified();
  bool differs_inside = false;
  if (a->canonical != b->canonical) {
    if (!(a->isPointer() && b->isPointer()) && !(are_members && a->params[0]->canonical == b->params[0]->canonical))
      return {};
    const QualType element = combineQualifiers(types, a.element(), b.element(), differs_inside);
    if (!element)
      return {};
    type = are_members ? types.memberPointerTo(element, a->params[0]) : types.pointerTo(element);
  }
  differs = differs_inside || a.quals() != b.quals();
  return types.qualified(type, a.quals() | b.quals() | (differs_inside ? unsigned(QualType::Const) : 0));
}

QualType Operators::commonPointer(QualType a, QualType b) {
  bool differs = false;
  if (a->isPointer() && b->isPointer()) {
    const QualType pa = a.element(), pb = b.element();
    QualType common;
    if (pa->isVoid() || pb->isVoid()) {
      // const int (*)[3] and void * => const void *
      const unsigned quals = elementOf(pa).quals() | elementOf(pb).quals();
      return pa->isFunction() || pb->isFunction() ? QualType()
                                                  : u.types.pointerTo(u.types.qualified(u.types.voidType(), quals));
    }
    if (pa->canonical == pb->canonical || u.overloading.isBaseOf(pa, pb))
      common = pa;
    else if (u.overloading.isBaseOf(pb, pa))
      common = pb;
    else
      common = combineQualifiers(u.types, pa, pb, differs);
    return common ? u.types.pointerTo(u.types.qualified(common, pa.quals() | pb.quals())) : QualType();
  }
  if (!a->isMemberPointer() || !b->isMemberPointer())
    return {};
  const QualType member = combineQualifiers(u.types, a.element(), b.element(), differs);
  const QualType x = a->params[0], y = b->params[0];
  if (!member || (x->canonical != y->canonical && !u.overloading.isBaseOf(x, y) && !u.overloading.isBaseOf(y, x)))
    return {};
  return u.types.memberPointerTo(member, u.overloading.isBaseOf(x, y) ? y : x);
}

bool Operators::compositePointer(const Cx &cx, NodeId &a, NodeId &b, SourceLoc loc) {
  const QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  if (ta->canonical == tb->canonical)
    return true;
  if (u.overloading.standardConversion(cx, a, tb))
    return (a = u.init.applyStandard(cx, a, tb, loc)) != Bad;
  if (u.overloading.standardConversion(cx, b, ta))
    return (b = u.init.applyStandard(cx, b, ta, loc)) != Bad;
  const QualType type = commonPointer(ta, tb);
  if (!type)
    return false;
  a = u.init.applyStandard(cx, a, type, loc), b = u.init.applyStandard(cx, b, type, loc);
  return !anyBad(a, b);
}

NodeId Operators::builtinBinary(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc) {
  if (op == NodeKind::LogicalAnd || op == NodeKind::LogicalOr)
    return u.nodes.logical(cx, op, a, b, loc);
  a = u.nodes.rvalue(cx, a);
  b = a == Bad ? Bad : u.nodes.rvalue(cx, b);
  if (b == Bad)
    return Bad;
  const QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  const bool is_comparison = op >= NodeKind::Less && op <= NodeKind::NotEqual;
  const bool is_scoped = (ta->isEnum() && ta->enumeration->is_scoped) || (tb->isEnum() && tb->enumeration->is_scoped);
  auto invalid = [&] {
    return cx.failed() ? Bad
                       : cx.fail(loc, "invalid operands to binary expression ('" + u.print(ta) + "' and '" +
                                          u.print(tb) + "')");
  };
  if (is_scoped && (!is_comparison || ta->canonical != tb->canonical))
    return invalid();
  if (ta->isVoid() || tb->isVoid())
    return invalid();
  const bool pa = ta->isPointerLike() || ta->isMemberPointer(), pb = tb->isPointerLike() || tb->isMemberPointer();
  if (is_comparison && (pa || pb)) {
    const bool is_equality = op == NodeKind::Equal || op == NodeKind::NotEqual;
    const std::string both = "('" + u.print(ta) + "' and '" + u.print(tb) + "')";
    // 0 is a null pointer only for == and !=.
    if (!pa || !pb) {
      if ((pa ? tb : ta)->isInteger() && !u.nodes.isNullConstant(cx, pa ? b : a) && !(pa ? ta : tb)->isMemberPointer())
        return cx.fail(loc, "comparison between pointer and integer " + both);
      if (!u.nodes.isNullConstant(cx, pa ? b : a))
        return invalid();
      if (!is_equality && (pa ? ta : tb)->isPointer())
        return cx.fail(loc, "ordered comparison between pointer and zero " + both);
    }
    if (!is_equality && (ta->kind == TypeKind::NullPtr || tb->kind == TypeKind::NullPtr))
      return invalid();
    if (ta->kind == TypeKind::NullPtr && tb->kind == TypeKind::NullPtr) {
      const QualType bool_type = u.types.get(TypeKind::Bool);
      return u.nodes.add(cx, NodeKind::Comma, bool_type, loc,
                         u.nodes.toVoid(cx, u.nodes.add(cx, NodeKind::Comma, tb, loc, u.nodes.toVoid(cx, a), b)),
                         u.nodes.constant(cx, op == NodeKind::Equal, bool_type, loc));
    }
    if (is_equality && !cx.rejectsExtensions() && ta->isPointer() && tb->isPointer()) {
      if (ta.element()->isVoid() && tb.element()->isFunction())
        b = u.nodes.cast(cx, b, ta);
      else if (tb.element()->isVoid() && ta.element()->isFunction())
        a = u.nodes.cast(cx, a, tb);
    }
    if (!compositePointer(cx, a, b, loc)) {
      if (!cx.failed() && ta->isPointer() && tb->isPointer())
        cx.fail(loc, "comparison of distinct pointer types " + both);
      return invalid();
    }
    if (!is_equality && !cx.typeOf(a)->isPointer())
      return invalid();
    return u.nodes.add(cx, op, u.types.get(TypeKind::Bool), loc, a, b);
  }
  if (op == NodeKind::Sub && ta->isPointer() && tb->isPointer() &&
      !u.overloading.isSameUnqualified(ta.element(), tb.element()))
    return cx.fail(loc, "'" + u.print(ta) + "' and '" + u.print(tb) + "' are not pointers to compatible types");
  return u.nodes.binary(cx, op, a, b, loc);
}

NodeId Operators::memberAccess(const Cx &cx, NodeId a, NodeId b, bool is_arrow, SourceLoc loc) {
  if (a == Bad)
    return Bad;
  b = u.nodes.rvalue(cx, b);
  if (b != Bad && cx.typeOf(b)->isRecord()) {
    std::vector<QualType> to;
    u.overloading.operandTypes(cx, b, false, to);
    for (QualType type : to)
      if (type->isMemberPointer() && b != Bad)
        b = u.init.convertCopy(cx, type, b, "converting to", loc);
  }
  if (is_arrow && b != Bad)
    a = u.nodes.dereference(cx, u.nodes.rvalue(cx, a), loc);
  if (anyBad(a, b))
    return Bad;
  const QualType type = cx.typeOf(b);
  if (!type->isMemberPointer() || !cx.typeOf(a)->isRecord())
    return cx.fail(loc, "invalid operands of a pointer to member ('" + u.print(cx.typeOf(a)) + "' and '" +
                            u.print(type) + "')");
  const bool is_lvalue = cx.node(a).isLValue(), is_rvalue = !is_lvalue || cx.node(a).isXValue();
  a = u.init.objectOf(cx, a, loc);
  const Record &owner = *type->params[0]->record;
  if (a != Bad && cx.typeOf(a)->record != &owner)
    a = checkBaseAccess(cx, *cx.typeOf(a)->record, owner, loc) ? u.overloading.toBase(cx, a, owner, loc) : Bad;
  if (a == Bad)
    return Bad;
  const QualType member_type = type.element();
  if (member_type->isFunction()) {
    if (cx.typeOf(a).quals() & ~member_type->method_quals & QualType::Mask & ~unsigned(QualType::Restrict))
      return cx.fail(loc, "the pointed-to function drops the qualifiers of the object");
    const unsigned ref = member_type->ref_qualifier;
    // An rvalue and a pointer to a function with "const &" is an extension before C++20.
    const bool takes_rvalue =
        member_type->method_quals == QualType::Const && (u.since(LangOptions::CXX20) || !cx.rejectsExtensions());
    if ((ref == 2 && !is_rvalue) || (ref == 1 && is_rvalue && !takes_rvalue))
      return cx.fail(loc, "the ref-qualifier of the pointed-to function does not fit the object");
    NodeId object =
        u.nodes.cast(cx, u.init.addressOfObject(cx, a, loc),
                     u.types.pointerTo(owner.type.with(member_type->method_quals & ~unsigned(QualType::Restrict))));
    return u.nodes.add(cx, NodeKind::MemberAccess, member_type, loc, object, b);
  }
  const unsigned quals = cx.typeOf(a).quals();
  NodeId r = u.nodes.add(cx, NodeKind::MemberAccess, u.types.qualified(member_type, quals), loc, a, b);
  cx.node(r).flags = Node::LValue | (is_lvalue ? cx.node(a).flags & Node::XValue : unsigned(Node::XValue));
  return r;
}

NodeId Operators::binaryOperator(const Cx &cx, Tok op, NodeId a, NodeId b, SourceLoc loc, bool may_rewrite) {
  if (anyBad(a, b))
    return Bad;
  if (op != Tok::DotStar && op != Tok::ArrowStar && !cx.typeOf(a)->isRecord() && !cx.typeOf(b)->isRecord()) {
    // cout << endl keeps the name as an argument.
    a = resolveName(cx, a);
    b = a == Bad ? Bad : resolveName(cx, b);
    if (b == Bad)
      return Bad;
  }
  if (op == Tok::DotStar)
    return memberAccess(cx, a, b, false, loc);
  NodeId args[] = {a, b};
  if (NodeId r = u.overloading.overloadedOperator(cx, op, args, loc, false, may_rewrite); r != NodeId::None)
    return r;
  a = args[0], b = args[1];
  if (anyBad(a, b))
    return Bad;
  if (op == Tok::ArrowStar) {
    // The pointers that the operands convert to.
    std::vector<QualType> left, right;
    for (auto [e, out] : {std::pair(&a, &left), std::pair(&b, &right)})
      if (cx.typeOf(*e)->isRecord())
        u.overloading.operandTypes(cx, *e, false, *out);
    std::erase_if(left, [](QualType t) { return !t->isPointer(); });
    std::erase_if(right, [](QualType t) { return !t->isMemberPointer(); });
    if (left.size() == 1)
      a = u.init.convertCopy(cx, left[0], a, "converting to", loc);
    if (right.size() == 1 && a != Bad)
      b = u.init.convertCopy(cx, right[0], b, "converting to", loc);
    return memberAccess(cx, a, b, true, loc);
  }
  if (op == Tok::Spaceship)
    return threeWay(cx, a, b, loc);
  return builtinBinary(cx, operatorInfo(op).kind, a, b, loc);
}

NodeId Operators::commaCXX(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  NodeId args[] = {a, b};
  if (NodeId r = u.overloading.overloadedOperator(cx, Tok::Comma, args, loc); r != NodeId::None)
    return r;
  b = resolveName(cx, b);
  a = b == Bad ? Bad : resolveName(cx, a);
  if (a == Bad)
    return Bad;
  const Node n = cx.node(b);
  const NodeId r = u.nodes.add(cx, NodeKind::Comma, n.type, loc, u.nodes.toVoid(cx, a), b);
  if (r == Bad)
    return Bad;
  cx.node(r).flags = n.flags & (Node::LValue | Node::XValue);
  return r;
}

NodeId Operators::subscriptCXX(const Cx &cx, NodeId a, SmallVector<NodeId> &index, SourceLoc loc) {
  if (a == Bad || std::ranges::find(index, Bad) != index.end())
    return Bad;
  a = resolveName(cx, a);
  if (a == Bad)
    return Bad;
  if (cx.typeOf(a)->isRecord() || (index.size() == 1 && cx.typeOf(index[0])->isRecord())) {
    if (index.size() == 1) {
      NodeId args[] = {a, index[0]};
      if (NodeId r = u.overloading.overloadedOperator(cx, Tok::LBracket, args, loc); r != NodeId::None)
        return r;
      a = args[0], index[0] = args[1];
    } else {
      SmallVector<Decl *> found;
      if (!u.nodes.requireComplete(cx, cx.typeOf(a), loc) ||
          !findOperator(u, cx, *cx.typeOf(a)->record, "operator[]", found, loc))
        return Bad;
      Function *f = u.overloading.resolve(cx, found, a, index, {}, false, "operator[]", loc);
      return f ? callMember(cx, *f, a, index, loc) : Bad;
    }
  }
  if (index.size() != 1)
    return cx.fail(loc, "expected one subscript");
  if (anyBad(a, index[0]))
    return Bad;
  // An element of a temporary array is one, too.
  NodeId &array = cx.typeOf(a)->isArray() ? a : index[0];
  const bool is_array = cx.typeOf(array)->isArray(),
             is_xvalue = is_array && (!cx.node(array).isLValue() || cx.node(array).isXValue());
  if (is_array)
    array = u.init.objectOf(cx, array, loc);
  if (array == Bad)
    return Bad;
  const NodeId r = u.nodes.subscript(cx, a, index[0], loc);
  if (is_xvalue && r != Bad)
    cx.node(r).flags |= Node::XValue;
  return r;
}

//===----------------------------------------------------------------------===//
// Assignments and ?:
//===----------------------------------------------------------------------===//

NodeId Operators::assignCXX(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  a = resolveName(cx, a);
  if (a == Bad)
    return Bad;
  const QualType type = cx.typeOf(a);
  if (type->isRecord()) {
    SmallVector<Decl *> all, found;
    if (!u.nodes.requireComplete(cx, type, loc) || !findOperator(u, cx, *type->record, "operator=", all, loc))
      return Bad;
    u.overloading.collectOverloads(all, found, /*keeps_using=*/true);
    Function *f = u.overloading.resolve(cx, found, a, {&b, 1}, {}, false, "operator=", loc);
    if (!f)
      return Bad;
    const NodeId r = buildCall(cx, *f, a, {&b, 1}, loc, cx.is_base_assignment);
    if (r != Bad)
      u.overloading.evaluateFromRight(cx, r);
    return r;
  }
  // [expr.assign]: "a = {b}" is "a = T{b}".
  if (cx.node(b).is(NodeKind::BracedList))
    b = u.init.initializeList(cx, type.unqualified(), b, InitKind::Direct, loc);
  if (b != Bad && type->isEnum() && cx.typeOf(b)->isRecord())
    b = u.init.convertCopy(cx, type.unqualified(), b, "assigning to", loc);
  if (b == Bad)
    return Bad;
  if (cx.node(a).is(NodeKind::BuiltinCall) && (cx.node(a).flags & Node::Components))
    return u.nodes.assign(cx, a, b, loc);
  if (!u.nodes.checkAssignable(cx, a, loc))
    return Bad;
  b = u.init.convertCopy(cx, type.unqualified(), b, "assigning to", loc);
  if (b == Bad)
    return Bad;
  NodeId r = u.nodes.add(cx, NodeKind::Assign, type, loc, a, b);
  cx.node(r).flags |= Node::LValue;
  return r;
}

NodeId Operators::compoundAssignCXX(const Cx &cx, Tok op, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  if (!cx.typeOf(a)->isRecord())
    b = resolveName(cx, b);
  if (b == Bad)
    return Bad;
  NodeId args[] = {a, b};
  if (NodeId r = u.overloading.overloadedOperator(cx, op, args, loc); r != NodeId::None)
    return r;
  a = args[0], b = args[1];
  if (anyBad(a, b))
    return Bad;
  const QualType type = cx.typeOf(a);
  if (type->isEnum() || (cx.typeOf(b)->isEnum() && cx.typeOf(b)->enumeration->is_scoped))
    return cx.fail(loc, "invalid operands to compound assignment ('" + u.print(type) + "' and '" +
                            u.print(cx.typeOf(b)) + "')");
  // [expr.assign]: "a += {b}" is "a += T{b}".
  if (cx.node(b).is(NodeKind::BracedList) &&
      (b = u.init.initializeList(cx, type.unqualified(), b, InitKind::Direct, loc)) == Bad)
    return Bad;
  NodeId r = u.nodes.compoundAssign(cx, assignmentOperator(op), a, b, loc);
  if (r != Bad && cx.node(r).is(NodeKind::Update))
    cx.node(r).flags |= Node::LValue, cx.node(r).type = type;
  return r;
}

NodeId Operators::conditionalOrObject(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  a = resolveName(cx, a);
  b = a == Bad ? Bad : resolveName(cx, b);
  if (b == Bad)
    return Bad;
  const bool are_objects =
      cx.node(a).isLValue() && cx.node(b).isLValue() && u.overloading.isSame(cx.typeOf(a), cx.typeOf(b));
  if (cx.typeOf(a)->isVector())
    return u.nodes.conditionalOrValue(cx, a, b, loc);
  // The value is promoted before the types are compared, as in clang.
  if (const QualType t = cx.typeOf(a); !are_objects && t->isInteger() && !(t->isEnum() && t->enumeration->is_scoped))
    a = u.nodes.cast(cx, u.nodes.rvalue(cx, a), u.nodes.promotedType(cx, a));
  if (a == Bad)
    return Bad;
  const QualType type = cx.typeOf(a);
  if (u.init.isBitField(cx, a) || type->isVoid() ||
      !(are_objects || type->isRecord() || isMethodPointer(type) || cx.typeOf(b)->isRecord())) {
    a = u.nodes.rvalue(cx, a);
    if (a == Bad || u.nodes.isIntConst(cx, a))
      return conditionalCXX(cx, a, a, b, loc);
    const NodeId value = u.nodes.opaque(cx, type, loc), r = conditionalCXX(cx, value, value, b, loc);
    if (r == Bad)
      return Bad;
    const Node n = cx.node(r);
    return u.nodes.add(cx, NodeKind::ConditionalOrValue, n.type, loc, a, n.c, n.b, value);
  }
  const bool is_lvalue = cx.node(a).isLValue() && !cx.node(a).isXValue();
  if (!cx.node(a).isLValue())
    a = u.init.materialize(cx, a, loc);
  NodeId store;
  const Var *const v = a == Bad ? nullptr : keepAddress(cx, a, store, loc);
  if (!v)
    return Bad;
  auto object = [&] {
    const NodeId o = u.nodes.dereference(cx, u.nodes.rvalue(cx, u.nodes.reference(cx, v, loc)), loc);
    cx.node(o).flags |= is_lvalue ? 0 : Node::XValue;
    return o;
  };
  const NodeId test = object(), r = conditionalCXX(cx, test, object(), b, loc);
  if (r == Bad)
    return Bad;
  const Node value = cx.node(r);
  const NodeId both = u.nodes.add(cx, NodeKind::Comma, value.type, loc, store, r);
  cx.node(both).flags = value.flags & (Node::LValue | Node::XValue);
  return both;
}

Var *Operators::keepAddress(const Cx &cx, NodeId object, NodeId &store, SourceLoc loc) {
  const NodeId address = u.init.addressOfObject(cx, object, loc);
  if (address == Bad)
    return nullptr;
  Var *v = u.init.createLocal(cx, cx.typeOf(address), u.lookup.special("{address}"), loc);
  v->function = cx.function();
  v->is_temporary = true;
  store = u.nodes.toVoid(cx, u.nodes.add(cx, NodeKind::Assign, v->type, loc, u.nodes.reference(cx, v, loc), address));
  return v;
}

NodeId Operators::conditionalCXX(const Cx &cx, NodeId c, NodeId a, NodeId b, SourceLoc loc, bool is_folded) {
  if (c == Bad || anyBad(a, b))
    return Bad;
  if (cx.typeOf(c)->isVector())
    return u.nodes.vectorConditional(cx, u.nodes.rvalue(cx, c), a, b, loc);
  c = u.init.contextualBool(cx, c);
  a = c == Bad ? Bad : resolveName(cx, a);
  b = a == Bad ? Bad : resolveName(cx, b);
  if (b == Bad)
    return Bad;
  auto finish = [&](QualType type, unsigned flags) {
    if (anyBad(a, b))
      return Bad;
    // Whether the other one names an object depends on what reads the value: Nodes::rvalue. An object of a class or an
    // array is not replaced: "return true ? x : y;" copies x, and "true ? "a" : "b"" is no string literal.
    // [expr.cond]/5: an lvalue is a bit-field if one of the operands is.
    if (u.nodes.isIntConst(cx, c) && !type->isRecord() && !type->isArray() &&
        (!flags || (cx.state->named_constants.empty() && u.init.isBitField(cx, a) == u.init.isBitField(cx, b))))
      // One that throws has no value of the type.
      if (const NodeId chosen = cx.node(c).int_value ? a : b;
          (type->isVoid() || !cx.typeOf(chosen)->isVoid()) && (!is_folded || u.nodes.isIntConst(cx, chosen))) {
        cx.node(chosen).flags |= Node::Paren;
        // "true ? 0 : 1" is no null pointer constant.
        return flags ? chosen : noLiteral(cx, u.nodes.withoutBitField(cx, chosen));
      }
    NodeId r = u.nodes.add(cx, NodeKind::Conditional, type, loc, c, a, b);
    cx.node(r).flags = flags, cx.node(r).extra = is_folded;
    return r;
  };
  QualType ta = cx.typeOf(a), tb = cx.typeOf(b);
  auto is_throw = [&](NodeId e) { return cx.node(e).is(NodeKind::Throw); };
  auto category = [&](NodeId e) { return cx.node(e).flags & (Node::LValue | Node::XValue); };
  if (ta->isVoid() || tb->isVoid()) {
    if (is_throw(a) != is_throw(b) && !(ta->isVoid() && tb->isVoid())) {
      // The other one decides.
      NodeId &value = is_throw(a) ? b : a;
      if (cx.node(value).is(NodeKind::OverloadSet))
        value = resolveName(cx, value);
      else if (cx.typeOf(value)->isArray() && !category(value))
        value = u.nodes.rvalue(cx, value);
      if (value == Bad)
        return Bad;
      const Node v = cx.node(value);
      return finish(v.type, v.flags & (Node::LValue | Node::XValue));
    }
    if (!ta->isVoid() || !tb->isVoid())
      return cx.fail(loc, "left operand to ? is '" + u.print(ta) + "', but right operand is '" + u.print(tb) + "'");
    return finish(u.types.voidType(), 0);
  }
  // [expr.cond]/4: operands whose types only differ in cv-qualifiers, or functions of which one is noexcept. Convert
  // the less qualified or noexcept one to the type of the other.
  const bool are_functions = ta->isFunction() && tb->isFunction();
  if (!u.overloading.isSame(ta, tb) && (are_functions || u.overloading.isSameUnqualified(ta, tb)) && category(a) &&
      category(a) == category(b)) {
    const bool is_b = u.overloading.isReferenceCompatible(ta, tb);
    NodeId &value = is_b ? b : a;
    if ((is_b || u.overloading.isReferenceCompatible(tb, ta)) && !u.init.isBitField(cx, value)) {
      const QualType to = is_b ? ta : tb;
      const QualType reference = u.types.referenceTo(to, cx.node(value).isXValue());
      value = u.init.referTo(cx, u.init.bindReference(cx, reference, value, loc), loc);
      if (value == Bad)
        return Bad;
      if (reference->kind == TypeKind::RValueReference)
        cx.node(value).flags |= Node::XValue;
      return finish(to, category(a));
    }
  }
  // One side may become the other one, by a conversion that a class has or by qualifiers.
  if (!u.overloading.isSame(ta, tb) && (ta->isRecord() || tb->isRecord())) {
    bool is_ambiguous = false;
    auto is_usable = [&](const Conversion &k) {
      is_ambiguous |= k && k.is_ambiguous;
      return k && !k.is_ambiguous && !(k.function && k.function->is_deleted);
    };
    auto converts = [&](NodeId from, NodeId to) -> QualType {
      const Node x = cx.node(from), y = cx.node(to);
      if (y.isLValue()) {
        const QualType reference = u.types.referenceTo(y.type, y.isXValue());
        const bool is_related = u.overloading.isReferenceRelated(y.type, x.type);
        // As in an initialization, constructors compete with the functions.
        const Conversion k = is_related || !x.type->isRecord()
                                 ? u.overloading.conversionTo(cx, from, reference)
                                 : u.overloading.userConversion(cx, from, reference, /*with_explicit=*/false);
        // [expr.cond]/4.1: the reference must bind directly.
        if (is_usable(k) &&
            (is_related ? x.isLValue()
                        : k.function && k.function->function_kind == FunctionKind::Conversion &&
                              (y.isXValue() ? k.function->type.element()->isReference()
                                            : k.function->type.element()->isLValueReference()) &&
                              u.overloading.isReferenceCompatible(y.type, k.function->type.element().element())))
          return reference;
      }
      const QualType value = y.type->isArray() || y.type->isFunction() ? cx.typeOf(u.nodes.rvalue(cx, to))
                             : y.type->isRecord()                      ? y.type
                                                                       : y.type.unqualified();
      if (x.type->isRecord() && y.type->isRecord() &&
          (x.type->record == y.type->record || u.overloading.isBaseOf(y.type, x.type) ||
           u.overloading.isBaseOf(x.type, y.type))) {
        // [expr.cond]/4.3: there is a conversion even if the copy constructor is explicit or deleted. That is an error.
        const bool is_base = u.overloading.isBaseOf(y.type, x.type);
        if ((x.type->record == y.type->record || is_base) && !(x.type.quals() & ~y.type.quals()))
          return y.type;
        return is_base ? y.type.unqualified().with(x.type.quals()) : QualType();
      }
      const Conversion k = u.overloading.conversionTo(cx, from, value);
      return is_usable(k) ? value : QualType();
    };
    const QualType ab = converts(a, b), ba = converts(b, a);
    if (cx.failed())
      return Bad;
    if (is_ambiguous)
      return cx.fail(loc, "conversion between '" + u.print(ta) + "' and '" + u.print(tb) + "' is ambiguous");
    if (ab && ba && !u.overloading.isSameUnqualified(ta, tb))
      return cx.fail(loc, "conditional expression is ambiguous; '" + u.print(ta) + "' can be converted to '" +
                              u.print(tb) + "' and vice versa");
    if (ab || ba) {
      NodeId &value = ab ? a : b;
      const QualType to = ab ? ab : ba;
      // An xvalue that is only converted to a more qualified type stays an xvalue, as in clang.
      const bool stays_xvalue = cx.node(value).isXValue() && u.overloading.isSameUnqualified(ta, tb);
      value = to->isReference() ? u.init.referTo(cx, u.init.bindReference(cx, to, value, loc), loc)
                                : u.init.convertCopy(cx, to, value, "converting to", loc);
      if (value == Bad)
        return Bad;
      if (to->kind == TypeKind::RValueReference || (to->isReference() && stays_xvalue))
        cx.node(value).flags |= Node::XValue;
      if (to->isRecord())
        cx.node(value).type = cx.typeOf(value).with(to.quals());
      ta = cx.typeOf(a), tb = cx.typeOf(b);
    }
  }
  if (u.overloading.isSame(ta, tb) && category(a) == category(b) && category(a))
    return finish(ta, category(a));
  // Bit-fields and arrays of one type.
  if (ta->isRecord() || tb->isRecord()) {
    if (!u.overloading.isSame(ta, tb)) {
      if (u.overloading.convertConditional(cx, a, b, loc))
        return conditionalCXX(cx, c, a, b, loc, is_folded);
      if (cx.failed())
        return Bad;
      return cx.fail(loc, "incompatible operand types ('" + u.print(ta) + "' and '" + u.print(tb) + "')");
    }
    const QualType type = ta.with(tb.quals());
    a = u.init.convertCopy(cx, type, a, "converting to", loc);
    if (a != Bad)
      b = u.init.convertCopy(cx, type, b, "converting to", loc);
    return finish(type, 0);
  }
  a = u.nodes.rvalue(cx, a), b = u.nodes.rvalue(cx, b);
  if (anyBad(a, b))
    return Bad;
  ta = cx.typeOf(a), tb = cx.typeOf(b);
  if (u.overloading.isSame(ta, tb))
    return finish(ta, 0);
  if (ta->isArithmetic() && tb->isArithmetic() && !(ta->isEnum() && ta->enumeration->is_scoped) &&
      !(tb->isEnum() && tb->enumeration->is_scoped)) {
    const QualType type = u.nodes.usualArithmetic(cx, a, b);
    if (!type)
      return Bad;
    // Here a real number becomes a complex one.
    a = u.nodes.cast(cx, a, type), b = u.nodes.cast(cx, b, type);
    return finish(type, 0);
  }
  if (ta->isVector() || tb->isVector()) {
    const QualType type = u.nodes.conditionalType(cx, a, b, loc);
    if (type || cx.failed())
      return type ? finish(type, 0) : Bad;
  }
  const bool pa = ta->isPointerLike() || ta->isMemberPointer(), pb = tb->isPointerLike() || tb->isMemberPointer();
  if ((pa || pb) && (pa || u.nodes.isNullConstant(cx, a)) && (pb || u.nodes.isNullConstant(cx, b)) &&
      compositePointer(cx, a, b, loc))
    return finish(cx.typeOf(a), 0);
  return cx.failed() ? Bad
                     : cx.fail(loc, "incompatible operand types ('" + u.print(ta) + "' and '" + u.print(tb) + "')");
}

//===----------------------------------------------------------------------===//
// Three-way comparisons
//===----------------------------------------------------------------------===//

QualType Operators::orderingType(const Cx &cx, std::string_view name, SourceLoc loc) {
  Decl *d = targetOf(u.lookup.inStd(name));
  if (d && d->kind == DeclKind::Record && u.decls.complete(as<Class>(*d))) {
    const auto &r = as<Record>(*d);
    if (r.fields.size() == 1 && r.fields[0]->type->isInteger() && sizeOf(r.type) == sizeOf(r.fields[0]->type) &&
        sizeOf(r.type) <= 8)
      return d->type;
    cx.fail(loc, "standard library implementation of 'std::" + std::string(name) +
                     "' is not supported; the type does not have the expected form");
    return {};
  }
  cx.fail(loc, "cannot use builtin operator '<=>' because type 'std::" + std::string(name) +
                   "' was not found; include <compare>");
  return {};
}

NodeId Operators::threeWay(const Cx &cx, NodeId a, NodeId b, SourceLoc loc) {
  if (anyBad(a, b))
    return Bad;
  const bool has_arrays = cx.typeOf(a)->isArray() && cx.typeOf(b)->isArray();
  // The width of a bit-field counts for narrowing.
  const NodeId old_a = a, old_b = b;
  a = u.nodes.rvalue(cx, a), b = u.nodes.rvalue(cx, b);
  if (anyBad(a, b))
    return Bad;
  const QualType x = cx.typeOf(a), y = cx.typeOf(b);
  auto is_object_pointer = [](QualType t) { return t->isPointer() && !t.element()->isFunction(); };
  auto fits = [&] {
    if (has_arrays || x->isBool() != y->isBool())
      return false;
    if (x->isPointer() || y->isPointer())
      return is_object_pointer(x) && is_object_pointer(y) && compositePointer(cx, a, b, loc);
    if (!x->isReal() || !y->isReal())
      return false;
    if (x->isEnum() && y->isEnum())
      return u.overloading.isSameUnqualified(x, y);
    auto is_scoped = [](QualType t) { return t->isEnum() && t->enumeration->is_scoped; };
    return !(x->isEnum() || y->isEnum()) || (x->isInteger() && y->isInteger() && !is_scoped(x) && !is_scoped(y));
  };
  if (!fits())
    return cx.failed()
               ? Bad
               : cx.fail(loc, "invalid operands to binary expression ('" + u.print(x) + "' and '" + u.print(y) + "')");
  if (!x->isPointer() && !(x->isEnum() && y->isEnum())) {
    if (!u.nodes.usualArithmetic(cx, a, b))
      return Bad;
    // Only from integers to floating-point numbers a value may change.
    if (const QualType type = cx.typeOf(a);
        type->isInteger() && !(u.init.checkNarrowing(cx, old_a, type) && u.init.checkNarrowing(cx, old_b, type)))
      return Bad;
  }
  const bool is_float = cx.typeOf(a)->isFloat();
  const QualType type = orderingType(cx, is_float ? "partial_ordering" : "strong_ordering", loc);
  if (!type)
    return Bad;
  NodeId n = u.nodes.add(cx, NodeKind::ThreeWay, type, loc, a, b);
  if (is_float) {
    // The value that stands for unordered is one of the library.
    SmallVector<Decl *> found;
    u.lookup.ownMembers(classOf(*type->record), u.lookup.special("unordered"), found);
    __int128 value = 0;
    if (found.empty() || found[0]->kind != DeclKind::Variable || !orderingValue(cx, as<Variable>(*found[0]), value))
      return cx.fail(loc, "unknown definition of std::partial_ordering");
    cx.node(n).extra = uint8_t(value);
  }
  return n;
}

bool Operators::orderingValue(const Cx &cx, Variable &v, __int128 &value) {
  u.constants.findInitializer(v);
  if (cx.failed() || v.init == NodeId::None)
    return false;
  // The class has one number, which has to fit in a byte.
  ConstantObject *o = u.constants.interpreter.constantVariable(v);
  if (!o || !o->size || o->size > 8)
    return false;
  uint64_t bits = 0;
  memcpy(&bits, o->bytes, o->size);
  const unsigned shift = 64 - 8 * o->size;
  value = int64_t(bits << shift) >> shift;
  return value == int8_t(value);
}

bool Operators::hasOperator(const Cx &cx, Tok op, NodeId a, NodeId b) {
  if (anyBad(a, b))
    return false;
  if (!cx.typeOf(a)->isRecord() && !cx.typeOf(b)->isRecord())
    return true;
  const NodeId args[] = {a, b};
  SmallVector<Decl *> members, others;
  SmallVector<Candidate> candidates;
  u.overloading.collectOperators(cx, op, a, args, false, members, others);
  u.overloading.addCandidates(cx, members, a, std::span(args).subspan(1), {}, false, candidates);
  u.overloading.addCandidates(cx, others, NodeId::None, args, {}, false, candidates);
  u.overloading.addBuiltinCandidates(cx, op, args, candidates);
  return !candidates.empty();
}
} // namespace lamvil::front
