//===- Lambdas.cpp - Lambda expressions -----------------------------------===//
#include "Front/Unit.h"
#include "Front/Walk.h"
#include "HIR/Mangle.h"

namespace lamvil::front {
// Whether the class around declares the function that has the lambda in a default argument.
static bool isInParameterOfClass(const LambdaTree &l) {
  // The variables of captures have a scope of their own.
  const Scope *s = l.own ? l.record->scope->parent : l.record->scope;
  while (s->kind == Scope::Params || s->kind == Scope::TemplateParams)
    s = s->parent;
  return s->kind == Scope::Class && !s->real() && !as<ClassTree>(s->owner)->is_lambda;
}

// Whether `s` is the scope of the parameters of a lambda, or of template parameters in it.
static bool isSignatureOfLambda(const Scope *s) {
  while (s->kind == Scope::TemplateParams)
    s = s->parent;
  if (s->kind != Scope::Params || !s->owner || s->owner->kind != DeclTreeKind::Function)
    return false;
  const DeclTree *const c = as<FunctionTree>(s->owner)->owner;
  return c && c->kind == DeclTreeKind::Class && as<ClassTree>(c)->is_lambda;
}

// The class of the lambda, without its captures.
Class *Lambdas::createClass(const Cx &cx, const LambdaTree &l, const Env *env, SourceLoc loc) {
  const Decl *const owner = cx.default_of;
  const auto *param = owner && owner->kind == DeclKind::Variable ? as<Variable>(owner) : nullptr;
  Fn *const f = owner ? nullptr : cx.function();
  DeclScope *scope = nullptr;
  if (owner) {
    const Function *of = param ? param->function : nullptr;
    scope = !of ? owner->scope : of->parent ? const_cast<DeclScope *>(&of->parent->members) : of->scope;
    if (!scope)
      scope = &u.global_names;
  } else if (!f) {
    // A closure type in the signature of another lambda is not a member of that closure type: the mangled name of the
    // operator() has the parameter types, so the names would contain each other.
    const bool in_signature = isSignatureOfLambda(l.own ? l.record->scope->parent : l.record->scope);
    for (const Env *e = env; e && !scope; e = e->outer)
      if (e->kind == Env::OfClass && !(in_signature && e->cls->is_lambda))
        scope = &e->cls->members;
    if (!scope)
      scope = cx.initialized_variable && cx.initialized_variable->scope ? cx.initialized_variable->scope
                                                                        : u.lookup.scopeOf(l.record->scope);
  }
  auto *r = as<Class>(u.decls.create(cx, *l.record, env, scope));
  if (!r)
    return nullptr;
  r->loc = loc;
  r->is_lambda = r->is_class_keyword = r->is_being_defined = true;
  r->bases_known = State::Known, r->completed = State::InProgress;
  r->pack_index = cx.pack_index;
  r->function = f;
  r->is_with_this = !f && u.operators.thisTypeIn(cx);
  if (owner) {
    // Other files name it by the parameter or the field.
    if (!cx.is_in_capture && (!param || isInParameterOfClass(l)))
      r->context = owner, r->function = param ? param->function : nullptr;
    r->linkage = hasExternalName(*r) ? Linkage::External : Linkage::Internal;
  } else if (f) {
    r->is_local = true;
    r->linkage =
        f->linkage == Linkage::External && (f->is_inline || f->is_linkonce) ? Linkage::External : Linkage::Internal;
  } else if (!r->is_local) {
    r->linkage = Linkage::Internal;
    if (const auto *v = as<Variable>(cx.initialized_variable); v && v->is_linkonce && !cx.is_in_capture)
      r->context = v, r->linkage = v->linkage;
  }
  return r;
}

void Lambdas::setNumber(Class &r) {
  const Function *f = r.function;
  const Decl *const context = r.context ? r.context : f;
  r.is_private_lambda = !r.context && (!f || (!f->is_inline && !f->is_linkonce && !f->instance));
  r.local_number =
      r.is_private_lambda ? u.num_unnamed++ : u.local_numbers[{context, u.lookup.special(hir::mangleLambda(r))}]++;
}

//===----------------------------------------------------------------------===//
// Captures
//===----------------------------------------------------------------------===//

// `own`: for what the capture declares. `inside`: in the lambda.
bool Lambdas::capture(const Cx &cx, const Cx &own, const Cx &inside, const CaptureTree &c) {
  BodyState::Lambda &l = *inside.state->lambda;
  const SourceLoc loc = cx.loc(c.extent);
  if (c.is_this) {
    const QualType type = u.operators.thisTypeIn(cx, c.is_star_this);
    if (!type)
      return cx.failTo(loc, "'this' cannot be captured in this context");
    if (!c.is_star_this)
      return u.operators.addCapture(inside, nullptr, type, loc);
    const QualType source = u.operators.thisTypeIn(cx).element();
    const Capture *const copy = u.operators.addCapture(inside, nullptr, source, loc);
    if (copy)
      as<FieldDecl>(*copy->field).is_const_copy = source.isConst() && !type.element().isConst();
    return copy;
  }
  if (c.variable) {
    VariableTree &t = *c.variable;
    SmallVector<Decl *> elements;
    auto declare_one = [&](const Cx &element) {
      QualType type = u.type_trees.of(element, *t.type);
      if (!type)
        return false;
      Var *v = u.init.createLocal(cx, type, t.name, loc);
      v->tree = &t, v->env = own.env;
      v->function = cx.function();
      const unsigned outer_temporaries = std::exchange(cx.state->num_temporaries, 0);
      Cx init = element;
      init.is_in_capture = true;
      const NodeId value = u.exprs.initializer(init, type, t.style, t.init, loc, t.type);
      cx.state->num_temporaries += outer_temporaries;
      if (value == Bad)
        return false;
      v->type = type;
      if (!u.operators.addCapture(inside, v, type, loc))
        return false;
      l.inits.back() = value;
      elements.push_back(v);
      return true;
    };
    if (!c.is_expansion) {
      if (!declare_one(cx))
        return false;
      u.stmts.setEntity(own, *t.symbol, elements[0]);
      return true;
    }
    if (t.init.empty())
      return cx.failTo(loc, "expected an initializer of the captured pack '" + std::string(t.name->name) + "'");
    if (!u.exprs.expand(cx, *t.init[0], declare_one))
      return false;
    auto *pack = u.create<PackDecl>(DeclKind::Pack, loc, t.name, {});
    pack->elements = u.arena.copy(std::span<Decl *const>(elements));
    pack->is_variable = true;
    u.stmts.setEntity(own, *t.symbol, pack);
    return true;
  }
  auto capture_one = [&](const Cx &element) {
    const std::string name = "'" + std::string(c.name->id->name) + "'";
    const Decl *d = c.name->symbol ? u.lookup.entityOf(element, *c.name->symbol) : nullptr;
    if (!d && cx.failed())
      return false;
    if (!d || d->kind != DeclKind::Variable)
      return cx.failTo(loc, name + " in capture list does not name a variable");
    const auto &v = as<Variable>(*d);
    // A structured binding has the storage duration of the variable that its declaration introduces.
    const Variable *object = &v;
    if (v.is_binding && v.alias() != NodeId::None) {
      const Node *n = &(*v.body)[v.alias()];
      while (!n->is(NodeKind::DeclRef))
        n = &(*v.body)[n->a];
      object = as<Variable>(n->decl);
    }
    if (!object->is_local && !object->is_parameter && object->alias() == NodeId::None)
      return cx.failTo(loc, name + " cannot be captured because it does not have automatic storage duration");
    QualType type = c.by_reference ? u.operators.typeInContext(v, cx) : u.operators.typeToCopy(v, cx);
    if (c.by_reference || type->isFunction())
      type = u.types.referenceTo(type, false);
    return u.operators.addCapture(inside, &v, type, loc) != nullptr;
  };
  return c.is_expansion ? u.exprs.expand(cx, *c.name, capture_one) : capture_one(cx);
}

// The object that a capture has at first, in the body around the lambda.
NodeId Lambdas::captureValue(const Cx &cx, const Capture &c, SourceLoc loc) {
  const QualType type = c.field->type;
  if (c.is_this) {
    if (type->isPointer())
      return u.classes.thisPointer(cx, loc);
    const NodeId object = u.classes.thisObject(cx, loc);
    return object == Bad ? Bad : u.classes.copyOfPart(cx, type, object, false, loc);
  }
  // An enclosing lambda captures it too, also a reference to an object with static storage duration, for which naming
  // it needs no capture. In an unevaluated operand or a discarded statement it captures nothing.
  const Variable &v = *c.variable;
  const bool is_evaluated = !cx.is_unevaluated && (!cx.is_discarded || (cx.state->lambda && cx.state->lambda->is_open));
  const bool is_from_around =
      is_evaluated && v.type->isReference() && v.function && v.function != cx.function() && Operators::isInLambda(cx);
  const NodeId e = is_from_around ? u.operators.captureVariable(cx, v, loc) : u.operators.nameVariable(cx, v, loc);
  if (e == Bad)
    return Bad;
  const SmallVector<NodeId> &named = cx.state->named_constants;
  if (!named.empty() && named.back() == e && !u.operators.captureConstant(cx, e))
    return Bad;
  if (!type->isReference())
    return u.classes.copyOfPart(cx, type, e, false, loc);
  const NodeId address = cx.typeOf(e)->isFunction() ? u.nodes.rvalue(cx, e) : u.init.addressOfObject(cx, e, loc);
  return address == Bad ? Bad : u.nodes.cast(cx, address, type);
}

// `inits`: the values of the first captures, or None.
bool Lambdas::captureValues(const Cx &cx, const Class &r, std::span<const NodeId> inits, SourceLoc loc,
                            SmallVector<NodeId> &values) {
  for (size_t i = 0; i != r.captures.size(); ++i) {
    const bool is_given = i < inits.size() && inits[i] != NodeId::None;
    values.push_back(is_given ? inits[i] : captureValue(cx, r.captures[i], loc));
    if (values.back() == Bad)
      return false;
  }
  return true;
}

NodeId Lambdas::objectOf(const Cx &cx, const Class &r, std::span<const NodeId> values, SourceLoc loc) {
  std::vector<Init> entries;
  for (size_t i = 0; i != values.size(); ++i)
    if (values[i] != NodeId::None)
      entries.push_back({r.captures[i].field->offset, values[i], nullptr});
  return u.init.initList(cx, r.type, entries, loc);
}

static bool isInside(const Symbol &s, const Scope &scope) {
  for (const Scope *p = s.scope; p; p = p->parent)
    if (p == &scope)
      return true;
  return false;
}

// Of a class, as a name without an object that needs "this".
static bool needsThis(Unit &u, std::span<Decl *const> found) {
  return std::ranges::any_of(found, [&](Decl *d) {
    d = targetOf(d);
    if (!d || !d->scope || d->scope->kind != DeclScope::Class)
      return false;
    const Function *f = isFunctionLike(d) ? u.overloading.signatureOf(*d) : nullptr;
    return d->kind == DeclKind::Field || (f && (!f->is_static_member || f->hasExplicitObject()));
  });
}

// Whether f(args) calls a static member in each instance of the lambda, although f names others, too. False if that
// needs something that the lambda declares.
bool Lambdas::callsStatic(const Cx &cx, const ExprTree &call, const LambdaTree &l, SourceLoc loc) {
  bool is_known = !(call.mask & ~(listsBelow(l.call_template->depth) | UsesFrame));
  NameWalker walker;
  walker.name = [&](const NameTree &n) { is_known &= !n.symbol || !isInside(*n.symbol, *l.record->inner); };
  walker.expression = [&](const ExprTree &e) {
    return is_known &= e.kind != ExprKind::Lambda && e.kind != ExprKind::Statement;
  };
  walker.walk(&call);
  if (!is_known)
    return false;
  Attempt attempt(cx.unevaluated());
  const NodeId callee = u.exprs.check(attempt.cx, *call.a());
  SmallVector<NodeId> args;
  if (callee == Bad || !cx.node(callee).is(NodeKind::OverloadSet) || !u.exprs.checkList(attempt.cx, call.list(), args))
    return false;
  const Overloads o = u.overloads[uint32_t(cx.node(callee).b)];
  SmallVector<Decl *> found;
  u.overloading.collectOverloads(o.decls, found);
  const Function *f = u.overloading.resolve(attempt.cx, found, cx.node(callee).a, args, o.args, o.has_args, "", loc);
  return f && f->is_static_member && !f->hasExplicitObject();
}

// What the operator of a generic lambda captures where it does not depend on its parameters: in its body, or in
// `expressions` of lambdas in it, whose bodies the check of this one leaves out. False if that is not known.
static bool checkOpen(Unit &u, const Cx &inside, const LambdaTree &l, std::span<const ExprTree *const> expressions,
                      std::vector<Capture> &captures) {
  Fn &f = *inside.function();
  const Fn before = f;
  Errors quiet(u);
  Body body;
  BodyState state{body, &f};
  BodyState::Lambda lambda = *inside.state->lambda;
  lambda.is_open = true;
  state.lambda = &lambda;
  Cx cx = u.decls.contextOf(f, state, quiet);
  cx.pack_index = inside.pack_index, cx.instance_depth = inside.instance_depth;
  cx.is_instance = inside.is_instance, cx.is_discarded = true;
  bool is_valid = true;
  if (expressions.empty())
    is_valid = u.stmts.functionBody(cx, f, *l.call) != Bad;
  for (const ExprTree *e : expressions)
    is_valid &= u.init.fullExpression(cx, u.exprs.check(cx, *e)) != Bad;
  is_valid &= !quiet.has_failed;
  f = before;
  captures = std::move(lambda.captures);
  return is_valid;
}

// What an instance of a generic lambda may need of the objects around has to be captured before there is one. `inside`:
// in the pattern of the operator.
bool Lambdas::captureNamed(const Cx &cx, const Cx &inside, const LambdaTree &l, SourceLoc loc) {
  if (!l.captures_by_copy && !l.captures_by_reference)
    return true;
  struct Named {
    // Null: this.
    const NameTree *name;
    // The token, and the last one of the full-expression.
    uint32_t at, last = 0;
    // In (e, ...), which starts with the last element.
    bool is_from_last = false;
    // Whose function it is.
    const ExprTree *call = nullptr;
    // The full-expression depends on parameters of the lambda.
    bool is_dependent = false;
    // It is in the capture list of a lambda in the body.
    bool is_captured = false;
    // In a lambda in the body: the full-expression, if it can be checked by itself.
    std::vector<const ExprTree *> alone = {};
  };
  bool is_from_last = false;
  const ExprTree *call = nullptr;
  std::vector<Named> named;
  NameWalker walker;
  walker.with_operands = false;
  // Those around, and those of this lambda and of generic ones in it.
  const DepthMask parameters = inside.function()->env->open | (~listsBelow(l.call_template->depth) & ~UsesFrame);
  // A<c>::f(x) takes the value of c, whatever x is.
  std::vector<Extent> constant_args;
  walker.name = [&](const NameTree &n) {
    const DeclTree *const pattern = n.has_args && n.symbol && n.symbol->kind == SymbolKind::Template
                                        ? as<TemplateTree>(n.symbol->tree)->pattern
                                        : nullptr;
    if (pattern && pattern->kind != DeclTreeKind::Function)
      for (const ArgTree &a : n.args())
        if (a.value && !(parameters & a.value->mask))
          constant_args.push_back(a.value->extent);
    if (std::ranges::any_of(constant_args,
                            [&](const Extent &e) { return e.first <= n.extent.at && n.extent.at <= e.last; }))
      return;
    if (!n.symbol || (!isInside(*n.symbol, *l.record->inner) && !(l.own && n.symbol->function() == l.own)))
      named.push_back({&n, n.extent.at, 0, is_from_last, call && call->a()->name == &n ? call : nullptr});
  };
  // Whether the check of an expression of a nested lambda needs nothing that this lambda declares.
  auto stands_alone = [&](const ExprTree &e) {
    bool is_known = true;
    NameWalker names;
    names.name = [&](const NameTree &n) { is_known &= !n.symbol || !isInside(*n.symbol, *l.record->inner); };
    names.expression = [&](const ExprTree &part) {
      return is_known &= part.kind != ExprKind::Lambda && part.kind != ExprKind::Statement;
    };
    names.walk(&e);
    return is_known;
  };
  unsigned nesting = 0;
  walker.full_expression = [&](std::span<const ExprTree *const> list, DepthMask mask) {
    const uint32_t first = list.front()->extent.first, last = list.back()->extent.last;
    for (size_t i = named.size(); i-- && named[i].at >= first;)
      if (!named[i].last) {
        named[i].last = last, named[i].is_dependent = mask & parameters;
        if (nesting && !named[i].is_dependent &&
            std::ranges::all_of(list, [&](const ExprTree *e) { return stands_alone(*e); }))
          named[i].alone.assign(list.begin(), list.end());
        else
          named[i].is_dependent |= nesting > 0;
      }
  };
  walker.expression = [&](const ExprTree &e) {
    switch (e.kind) {
    case ExprKind::This:
      named.push_back({nullptr, e.extent.at});
      return true;
    case ExprKind::Lambda: {
      const size_t first = named.size();
      for (const CaptureTree &c : e.lambda->captures)
        if (c.is_this)
          named.push_back({nullptr, c.extent.at});
        else if (c.name)
          walker.name(*c.name);
      // The closure has what it captures by name.
      for (size_t i = first; i != named.size(); ++i)
        named[i].last = named[i].at, named[i].is_dependent = named[i].is_captured = true;
      const size_t first_of_body = named.size();
      ++nesting;
      walker.walk(*e.lambda);
      --nesting;
      // Without a capture-default, the body can only use what the closure has.
      if (!e.lambda->captures_by_copy && !e.lambda->captures_by_reference) {
        const uint32_t behind = e.lambda->captures.empty() ? e.extent.first : e.lambda->captures.back().extent.last;
        named.erase(
            std::remove_if(named.begin() + first_of_body, named.end(), [&](const Named &n) { return n.at > behind; }),
            named.end());
      }
      // What no full-expression is around.
      for (size_t i = first_of_body; i != named.size(); ++i)
        if (!named[i].last)
          named[i].is_dependent = true;
      return false;
    }
    case ExprKind::Fold: {
      walker.walk(e.b());
      const bool outer = std::exchange(is_from_last, !e.is_left);
      walker.walk(e.a());
      is_from_last = outer;
      return false;
    }
    case ExprKind::Call:
      call = e.a()->kind == ExprKind::Name ? &e : nullptr;
      return true;
    case ExprKind::Member:
      // The member itself is no name of a variable.
      walker.walk(e.a()), walker.walk(e.name->args());
      return false;
    case ExprKind::Query:
      return !((e.op == Tok::Sizeof || e.op == Tok::Noexcept) && cx.base[e.extent.first + 1].is(Tok::LParen));
    default:
      return true;
    }
  };
  auto walk = [&] {
    for (const ParamTree *p : l.call->params)
      walker.walk(p->type), walker.walk(p->init);
    walker.walk(l.call->type->element), walker.walk(l.call->body);
  };
  walk();
  // In an expansion the lambda is for one element, but an expansion in it can be for all of them.
  std::vector<const NameTree *> of_element;
  if (cx.pack_index >= 0 &&
      std::ranges::any_of(named, [](const auto &n) { return n.name && n.name->symbol && n.name->symbol->is_pack; })) {
    walker.with_expansions = false;
    walker.name = [&](const NameTree &n) { of_element.push_back(&n); };
    walk();
  }
  std::ranges::stable_sort(named, {}, &Named::at);

  // The members are in the order of clang: "this" (null) counts where it is named, a variable behind the
  // full-expression.
  struct Use {
    uint32_t at;
    const Variable *variable;
    bool is_captured = false;
  };
  SmallVector<Use> used;
  // Reading a constant needs no object. In an expression that depends on the parameters each name counts.
  State open_body = State::Unknown;
  std::vector<Capture> in_open_body;
  auto needs_object = [&](Variable &v, std::span<const ExprTree *const> alone) {
    ConstantValue value;
    if (!u.constants.constantOf(v, value) && !(v.is_constexpr && v.type->isAggregate()))
      return true;
    auto captures_it = [&](const std::vector<Capture> &captures) {
      return std::ranges::any_of(captures, [&](const Capture &c) { return c.variable == &v; });
    };
    if (!alone.empty()) {
      std::vector<Capture> captures;
      return !checkOpen(u, inside, l, alone, captures) || captures_it(captures);
    }
    if (open_body == State::Unknown)
      open_body = checkOpen(u, inside, l, {}, in_open_body) ? State::Known : State::Failed;
    return open_body == State::Failed || captures_it(in_open_body);
  };
  auto use_variable = [&](const Decl &d, const Named &n) {
    if (d.kind != DeclKind::Variable)
      return;
    auto &v = const_cast<Variable &>(as<Variable>(d));
    if ((v.is_local || v.is_parameter || v.alias() != NodeId::None) && !u.init.containsAuto(v.type) &&
        (n.is_dependent || needs_object(v, n.alone)))
      used.push_back({std::max(n.at, n.last) * 2 + 1, &v, n.is_captured});
  };
  for (const Named &x : named) {
    const NameTree *const n = x.name;
    bool is_member = !n;
    if (n) {
      SmallVector<Decl *> found;
      if (n->function_kind == FunctionKind::Operator && !n->isQualified()) {
        // It may be that of the class.
        is_member = true;
      } else if (n->isQualified()) {
        // A::f may be a member of the object.
        Attempt attempt(cx);
        if (const Fn *f = cx.function(); f && f->parent && n->id)
          u.lookup.findMembers(attempt.cx, as<Class>(*f->parent), n->id, found, loc);
        is_member = needsThis(u, found);
      } else if (n->symbol && n->symbol->is_local) {
        const bool is_whole =
            n->symbol->is_pack && (cx.pack_index < 0 || std::ranges::find(of_element, n) == of_element.end());
        const Cx first = is_whole ? cx.withPack(0) : cx;
        if (Decl *d = u.lookup.entityOf(first, *n->symbol))
          found.push_back(d);
        if (is_whole)
          while (Decl *d = u.lookup.entityOf(cx.withPack(found.size()), *n->symbol))
            found.push_back(d);
        if (x.is_from_last)
          std::ranges::reverse(found);
      } else {
        Attempt attempt(cx);
        u.lookup.find(attempt.cx, *n, found, /*may_be_missing=*/true);
        is_member = needsThis(u, found);
      }
      if (!is_member)
        for (const Decl *d : found) {
          if (d->kind == DeclKind::Pack && as<PackDecl>(d)->is_variable) {
            for (const Decl *e : as<PackDecl>(d)->elements)
              use_variable(*e, x);
          } else if (!(d->scope && d->scope->kind == DeclScope::Class)) {
            use_variable(*d, x);
          }
        }
    }
    if (is_member && u.operators.thisTypeIn(cx) && !(x.call && callsStatic(cx, *x.call, l, loc)))
      used.push_back({x.at * 2, nullptr});
  }
  std::ranges::stable_sort(used, {}, &Use::at);
  // An instance may use the address of a constant.
  return std::ranges::all_of(used, [&](const Use &x) {
    if (!x.variable)
      return u.operators.captureThis(inside, loc) != Bad;
    if (x.is_captured)
      return u.operators.captureVariable(inside, *x.variable, loc) != Bad;
    return u.operators.nameVariable(inside, *x.variable, loc) != Bad && u.operators.captureConstants(inside);
  });
}

//===----------------------------------------------------------------------===//
// The expression
//===----------------------------------------------------------------------===//

NodeId Lambdas::check(const Cx &cx, const LambdaTree &l, SourceLoc loc) {
  // Completion asks for the type of each object.
  if (cx.is_unevaluated && !u.since(LangOptions::CXX20) && !cx.default_loc && !u.cursor)
    return cx.fail(loc, "lambda expression in an unevaluated operand");
  Cx own = cx;
  if (l.own) {
    auto *frame = u.arena.create<Frame>();
    frame->tree = l.own, frame->function = cx.function();
    frame->slots = u.arena.array<Decl *>(l.own->num_slots);
    Env &env = u.envs.emplace_back();
    env.kind = Env::OfFrame, env.frame = frame;
    env.outer = cx.env, env.open = cx.env ? cx.env->open : 0;
    own.env = &env;
  }
  // struct B : C<[] {}> {}; The parser evaluates the base for each name that it looks up in B.
  bool has_one_type = true;
  for (const Env *env = cx.default_of ? nullptr : cx.env; env; env = env->outer)
    has_one_type &= env->kind == Env::OfClass;
  const std::pair key(std::pair(cx.default_of, &l), cx.pack_index);
  const auto known = has_one_type ? u.closure_types.find(key) : u.closure_types.end();
  const bool is_known = known != u.closure_types.end();
  Class *const created = is_known ? known->second : createClass(cx, l, own.env, loc);
  if (!created)
    return Bad;
  Class &r = *created;
  auto body = std::make_unique<Body>();
  BodyState state{*body};
  BodyState::Lambda lambda{&r, cx.state, &cx, l.captures_by_copy, l.captures_by_reference};
  state.lambda = &lambda;
  Cx captures = cx;
  captures.state = &state;
  captures.initialized_object = captures.offsetof_object = NodeId::None;
  captures.uses_initialized_object = nullptr;
  for (const CaptureTree &c : l.captures)
    if (!capture(cx, own, captures, c))
      return Bad;
  SmallVector<NodeId> values;
  if (is_known)
    return captureValues(cx, r, lambda.inits, loc, values) ? objectOf(cx, r, values, loc) : Bad;

  Decl *const member = u.lookup.memberAt(r, *l.call->symbol);
  if (!member)
    return Bad;
  Tmpl *const tmpl = l.call_template ? as<Tmpl>(member) : nullptr;
  if (tmpl ? !u.decls.typed(*tmpl) : !u.decls.typed(as<Fn>(*member)))
    return cx.failed() ? Bad : cx.follow(loc, "invalid declaration of a lambda expression");
  Fn &f = as<Fn>(tmpl ? *tmpl->function : *member);
  f.is_inline = f.has_inline_keyword = f.is_defined = true;
  f.access = member->access = Access::Public;
  r.call_operator = &f, r.call_template = tmpl;
  if (tmpl) {
    // The names of the lambda and of its conversion to a pointer show the clauses.
    if (tmpl->has_requires_clause || f.has_requires_clause || (tmpl->has_constraint && cx.is_instance))
      u.encoding.encodeConstraints(f, tmpl);
  } else {
    f.linkage = r.linkage;
    f.is_linkonce = f.linkage == Linkage::External;
  }
  setNumber(r);

  state.function = &f;
  if (tmpl) {
    u.classes.createThis(f);
    Cx inside = captures;
    inside.is_unevaluated = false;
    if (!captureNamed(cx, inside, l, loc))
      return Bad;
    // Constants and bindings that an instance uses are nodes of the body around it.
    if (Fn *around = cx.function())
      around->keeps_body = true;
  } else {
    f.checked = State::InProgress;
    f.is_body_parsed = f.is_body_pending = true;
    f.body_loc = cx.loc(l.call->body->extent);
    // The body is no part of a substitution: its errors are none that overload resolution or a concept may hide.
    const bool is_hard = cx.errors->isQuiet() && l.call->is_templated && !cx.is_discarded && !cx.env->open;
    Cx inside = u.decls.contextOf(f, state, is_hard ? u.loud : *cx.errors);
    inside.order = cx.order;
    inside.pack_index = cx.pack_index;
    inside.is_instance = cx.is_instance;
    inside.instance_depth = cx.instance_depth;
    const NodeId root = u.stmts.functionBody(inside, f, *l.call);
    f.is_body_pending = false;
    f.checked = root == Bad ? State::Failed : State::Known;
    if (root == Bad) {
      if (is_hard)
        cx.errors->silence();
      return Bad;
    }
    u.setBody(f, std::move(body));
    u.checkUnused(f);
    if (l.call->type->function->noexcept_value)
      u.unchecked.push(&f);
  }

  // The class is complete now, and has its object.
  r.captures = u.arena.copy(std::span<const Capture>(lambda.captures));
  if (!captureValues(cx, r, lambda.inits, loc, values))
    return Bad;
  std::vector<Field *> fields;
  for (const Capture &c : r.captures)
    fields.push_back(c.field);
  r.has_capture = l.captures_by_copy || l.captures_by_reference || !lambda.captures.empty();
  if (!u.classes.completeOwnRecord(cx, r, fields, loc)) {
    r.completed = State::Failed;
    return Bad;
  }
  r.completed = State::Known;
  if (!tmpl && !u.decls.checkDefaultArguments(cx, f))
    return Bad;
  if (has_one_type)
    u.closure_types[key] = &r;
  return objectOf(cx, r, values, loc);
}

//===----------------------------------------------------------------------===//
// Conversion to a pointer
//===----------------------------------------------------------------------===//

// Classes::createLambdaConversion for an instance of the operator of a generic lambda.
static Fn &createConversion(Unit &u, Class &c, Function &op) {
  auto create = [&](FunctionKind kind, std::string_view name, QualType type) {
    Fn *f = u.create<Fn>(DeclKind::Function, op.loc, u.lookup.special(name), type);
    f->scope = &c.members, f->parent = &c, f->env = c.inner;
    f->typed = State::Known;
    f->function_kind = kind;
    f->linkage = c.linkage;
    f->is_linkonce = f->linkage == Linkage::External;
    f->is_implicit = f->is_defaulted = f->is_defined = f->is_inline = f->has_inline_keyword = f->is_constexpr = true;
    f->access = Access::Public;
    return f;
  };
  const QualType type = u.types.method(op.type, 0, 0, u.decls.typeOf(op).isNoexcept());
  Fn *invoke = create(FunctionKind::Plain, "__invoke", type);
  u.decls.makeParameters(as<Fn>(op));
  std::vector<Variable *> params;
  for (const Variable *p : op.params) {
    Var *v = u.create<Var>(DeclKind::Variable, p->loc, u.lookup.special("{argument}"), p->type);
    v->is_parameter = v->is_local = true;
    v->typed = v->initialized = State::Known;
    v->function = invoke;
    params.push_back(v);
  }
  invoke->params = u.arena.copy(std::span<Variable *const>(params));
  invoke->num_required = params.size();
  invoke->is_static_member = true;
  const QualType pointer = u.types.function(u.types.pointerTo(type), {}, true, false);
  Fn *conversion = create(FunctionKind::Conversion, "operator type", u.types.method(pointer, QualType::Const, 0, true));
  u.lambdas.link(op, *conversion, *invoke);
  return *conversion;
}

void Lambdas::link(Function &op, Function &conversion, Function &invoke) {
  op.ownRare(u.arena).lambda_link = &conversion;
  conversion.ownRare(u.arena).lambda_link = &invoke;
  invoke.ownRare(u.arena).lambda_link = &op;
}

Function *Lambdas::conversionOf(const Cx &cx, Class &r, QualType to) {
  if (!r.call_template || r.has_capture || !to->isPointer() || !to.element()->isFunction())
    return nullptr;
  const QualType type = to.element(), own = r.call_operator->type;
  const QualType wanted = u.types.method(type, own->method_quals, 0, false);
  Fn *op = u.deduction.fromType(cx, as<Tmpl>(*r.call_template), {}, wanted);
  if (!op)
    return nullptr;
  return op->lambda_link() ? op->lambda_link() : &createConversion(u, r, *op);
}

void Lambdas::synthesize(const Cx &cx, Fn &f, SmallVector<NodeId> &statements) {
  auto add = [&](NodeId s) {
    if (s != Bad)
      statements.push_back(s);
  };
  if (f.function_kind == FunctionKind::Conversion) {
    const NodeId pointer = u.operators.addressOfFunction(cx, *f.lambda_link(), 0, f.loc);
    return add(pointer == Bad ? Bad : u.classes.statement(cx, NodeKind::Return, f.loc, pointer));
  }
  Function &op = *f.lambda_link();
  SmallVector<NodeId> args;
  for (Variable *p : f.params) {
    args.push_back(u.classes.forwardParameter(cx, *p, f.loc));
    if (args.back() == Bad)
      return;
  }
  NodeId object = NodeId::None;
  if (!op.is_static_member) {
    const NodeId value = u.init.initList(cx, f.parent->type, {}, f.loc);
    object = value == Bad ? Bad : u.init.materialize(cx, value, f.loc);
    if (object == Bad)
      return;
  }
  const NodeId value = u.operators.buildCall(cx, op, object, args, f.loc);
  if (value != Bad)
    add(f.type.element()->isVoid() ? value : u.stmts.returnValue(cx, value, f.loc));
}
} // namespace lamvil::front
