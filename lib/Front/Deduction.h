//===- Deduction.h - Parameters of a template from arguments ----*- C++ -*-===//
#pragma once

#include "Front/Unit.h"
#include <functional>

namespace lamvil::front {
// What is known of the parameters of one template. A copy is for something that may not fit. The functions return
// false if the arguments fit no parameters.
class Deducer {
public:
  struct Slot {
    TemplateArg arg;
    // Of a parameter that is a pack.
    std::vector<TemplateArg> pack = {};
    // Of the arguments that are written.
    size_t num_explicit = 0;
    bool is_pack_known = false;
    // A type that only bounds gave: any other type counts more.
    bool is_from_bound = false;
  };
  TemplateParams params;
  SmallVector<Slot, 4> slots;
  // For the guide of an aggregate: packs at the end can have more elements than are left, if other values have them.
  //   template <class... T> struct S : A<T...>, T... {}; S s = {A<X, Y>(), X()};
  bool is_aggregate = false;
  // The element of the packs in the expansion that is matched, or -1.
  int64_t element = -1;
  // Of the class in front of those of its constructor.
  uint32_t num_class_params = 0;
  // Two templates are compared; the type is that of a conversion function; or of a specialization.
  bool is_ordering = false, is_conversion = false, is_specialization = false;
  // A value may have another type than the parameter.
  bool converts_values = false;
  // t<T> took X<A, B>, where B has a default argument, or a value the address of an object: whether it is that one is
  // still to be checked.
  bool has_dropped_args = false;
  // The same, but only for default arguments that P<T> leaves out.
  bool has_dropped_defaults = false;

  Deducer(Unit &u, const Cx &cx, TemplateParams params) : params(params), slots(params.size()), u(&u), cx(&cx) {}

  bool addExplicitArgs(std::span<const TemplateArg> args);
  // `of`: the template that they are arguments of, or null.
  bool matchList(std::span<const TemplateArg> pattern, std::span<const TemplateArg> args, const Template *of = nullptr);
  bool matchTypes(std::span<const QualType> p, std::span<const QualType> a);
  // `is_exact`: false where the argument may be converted by adding qualifiers.
  bool match(QualType p, QualType a, bool is_exact = true);
  // Calls `fn` for `count` elements of the expansion of `pattern`. `has_open_end`: the last one is an expansion itself,
  // of a pack of the other template in the ordering.
  bool matchExpansion(const TemplateArg &pattern, size_t count, const std::function<bool(size_t)> &fn,
                      bool has_open_end = false);
  // The parameters of the function and the arguments of a call.
  bool matchOperand(QualType p, NodeId e);
  bool matchCall(const Function &f, std::span<const NodeId> args);
  // Returns the number of elements that the packs in the pattern of an expansion have so far, or that are written.
  size_t knownLength(QualType pattern, bool is_explicit = false) const;
  // Each element of the pack is known.
  bool isComplete(size_t param) const;
  // Whether something can be deduced from the type that was not given.
  bool hasDeducible(QualType t, bool is_in_expansion = false) const;
  // The arguments that were found; None where there is none.
  ArgList found(size_t first, size_t count) const;

private:
  Unit *u;
  const Cx *cx;
  bool matches_auto = false;

  bool set(unsigned index, const TemplateArg &a);
  bool hasTypeOfParam(unsigned index, const TemplateArg &a) const;
  bool matchTypeOfValue(unsigned index, const TemplateArg &a);
  bool matchArg(const TemplateArg &p, const TemplateArg &a);
  bool matchBound(const TemplateArg &p, const TemplateArg &a);
  bool matchBases(QualType p, const Record &r);
};

// The function with what was deduced and the default arguments, or null.
// `args`: of a call, if they have to fit the parameters that depend on nothing after the constraints are checked.
Fn *finish(Unit &u, const Cx &cx, const Deducer &d, Tmpl &t, std::span<const NodeId> args = {});
} // namespace lamvil::front
