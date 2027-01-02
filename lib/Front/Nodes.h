//===- Nodes.h - Nodes of HIR, builtin functions, constants -----*- C++ -*-===//
#pragma once

#include "Front/Unit.h"

namespace lamvil::front {
// What an operator of C between two expressions does; precedence 0: it is none. Larger ones bind stronger.
BinaryOperator operatorInfo(Tok k);
// Of += and the like the operation, else Null.
NodeKind assignmentOperator(Tok k);

// Whether one of them has an error.
template <std::same_as<NodeId>... T> bool anyBad(T... e) { return ((e == Bad) || ...); }

// Nodes.cpp: nodes, conversions and operators of C. A function with an operand that is Bad returns Bad.
struct Nodes : Part {
  using Part::Part;
  bool isCXX() const;
  // Bad if an operand is.
  NodeId add(const Cx &cx, NodeKind kind, QualType type, SourceLoc loc, NodeId a = NodeId::None,
             NodeId b = NodeId::None, NodeId c = NodeId::None, NodeId d = NodeId::None);
  NodeId constant(const Cx &cx, unsigned __int128 v, QualType type, SourceLoc loc);
  // As if it was written: 0 can become a null pointer.
  NodeId literal(const Cx &cx, unsigned __int128 v, QualType type, SourceLoc loc);
  NodeId floatConstant(const Cx &cx, unsigned __int128 bits, QualType type, SourceLoc loc);
  NodeId reference(const Cx &cx, const Decl *d, SourceLoc loc);
  // A null pointer without a member.
  NodeId memberConstant(const Cx &cx, QualType type, const Decl *d, int32_t adjustment, SourceLoc loc);
  NodeId stringNode(const Cx &cx, std::span<const uint8_t> bytes, QualType char_type, SourceLoc loc);
  // Stands for an expression with an error that was reported: as if it depended on parameters.
  NodeId open(const Cx &cx, SourceLoc loc);
  static bool isOpen(const Cx &cx, NodeId e) { return cx.typeOf(e)->kind == TypeKind::Dependent; }
  // Behind an error in `e` the rest of the statement can have others: something open instead of Bad.
  NodeId orOpen(const Cx &cx, NodeId e, SourceLoc loc);
  NodeId opaque(const Cx &cx, QualType type, SourceLoc loc);
  bool isIntConst(const Cx &cx, NodeId n) { return n != Bad && cx.node(n).is(NodeKind::IntConst); }
  bool isNullConstant(const Cx &cx, NodeId n);
  bool isZero(const Cx &cx, NodeId n);
  // The type of characters with the encoding.
  TypeKind characterType(lamvil::Encoding e, bool is_c23) const;

  // The value of an expression: loads objects, turns arrays and functions into pointers.
  NodeId rvalue(const Cx &cx, NodeId e);
  // Returns the operand that gives the value of `n`, a conditional of C++ with a constant condition, or None.
  NodeId constantChoice(const Cx &cx, const Node &n);
  // Returns the pointer to the first element.
  NodeId decay(const Cx &cx, NodeId array);
  uint32_t bitWidthOf(const Cx &cx, NodeId e);
  NodeId withoutBitField(const Cx &cx, NodeId e);
  NodeId promote(const Cx &cx, NodeId e);
  // The type of an integer after promotion.
  QualType promotedType(const Cx &cx, NodeId e);
  // Null if one operand is Bad.
  QualType usualArithmetic(const Cx &cx, NodeId &a, NodeId &b);
  NodeId cast(const Cx &cx, NodeId e, QualType type, bool is_implicit = true);
  NodeId explicitCast(const Cx &cx, NodeId e, QualType type, SourceLoc loc);
  // As by assignment. `what`: for messages.
  NodeId convert(const Cx &cx, NodeId e, QualType type, const char *what);
  NodeId condition(const Cx &cx, NodeId e);
  NodeId toVoid(const Cx &cx, NodeId e);

  NodeId binary(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc);
  NodeId arithmetic(const Cx &cx, NodeKind op, NodeId a, NodeId b, QualType type, SourceLoc loc);
  // Whether << of negative numbers, or that shifts bits out, is no constant expression.
  bool hasOldShifts() const;
  // None if the value is not known.
  NodeId foldInteger(const Cx &cx, NodeKind op, NodeId a, NodeId b, QualType type, SourceLoc loc);
  NodeId vectorBinary(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc);
  bool isElementOf(const Cx &cx, NodeId scalar, QualType vector);
  bool matchVectors(const Cx &cx, NodeId &a, NodeId &b, SourceLoc loc, bool is_compound = false);
  NodeId splat(const Cx &cx, NodeId scalar, QualType vector, SourceLoc loc);
  NodeId compareWithZero(const Cx &cx, NodeKind op, NodeId e, SourceLoc loc);
  NodeId vectorConditional(const Cx &cx, NodeId c, NodeId a, NodeId b, SourceLoc loc);
  NodeId elementsOf(const Cx &cx, NodeId v, std::span<const uint64_t> chosen, SourceLoc loc);
  NodeId assignComponents(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc);
  NodeId vectorComponents(const Cx &cx, NodeId v, const Identifier *name, SourceLoc loc);
  NodeId comparison(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc);
  bool checkPointerArithmetic(const Cx &cx, QualType pointee, SourceLoc loc);
  NodeId pointerAdd(const Cx &cx, NodeId pointer, NodeId index, bool is_negative, SourceLoc loc,
                    bool is_index_first = false);
  NodeId pointerDifference(const Cx &cx, NodeId a, NodeId b, SourceLoc loc);
  NodeId logical(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc);
  NodeId unary(const Cx &cx, Tok op, NodeId e, SourceLoc loc);
  NodeId addressOf(const Cx &cx, NodeId e, SourceLoc loc);
  NodeId dereference(const Cx &cx, NodeId e, SourceLoc loc);
  NodeId subscript(const Cx &cx, NodeId a, NodeId b, SourceLoc loc);
  // Of C.
  NodeId member(const Cx &cx, NodeId e, Identifier *name, bool is_arrow, SourceLoc loc);
  NodeId member(const Cx &cx, NodeId base, const Field *f, SourceLoc loc);
  bool findField(const Record &r, const Identifier *name, SmallVectorImpl<const Field *> &path);

  NodeId assign(const Cx &cx, NodeId a, NodeId b, SourceLoc loc);
  NodeId compoundAssign(const Cx &cx, NodeKind op, NodeId a, NodeId b, SourceLoc loc, bool is_postfix = false);
  NodeId conditional(const Cx &cx, NodeId c, NodeId a, NodeId b, SourceLoc loc);
  NodeId conditionalOrValue(const Cx &cx, NodeId a, NodeId b, SourceLoc loc);
  // Converts both to one type and returns that; null if there is none.
  QualType conditionalType(const Cx &cx, NodeId &a, NodeId &b, SourceLoc loc);
  // Of C, and of builtin functions: Builtins::builtinCall is tried first.
  NodeId call(const Cx &cx, NodeId callee, SmallVector<NodeId> &args, SourceLoc loc);
  NodeId callNode(const Cx &cx, NodeId callee, QualType result, std::span<const NodeId> args, SourceLoc loc);
  // Of an array with a bound.
  NodeId countOf(const Cx &cx, QualType array, SourceLoc loc);
  NodeId sizeOfNode(const Cx &cx, QualType type, SourceLoc loc);
  bool checkIncrement(const Cx &cx, NodeId e, Tok op, SourceLoc loc);
  bool checkAssignable(const Cx &cx, NodeId e, SourceLoc loc);
  std::string whyConst(const Cx &cx, NodeId e) const;

  // The name of a class template without arguments, which only a declaration or a value can say.
  static bool isTemplateName(QualType type);
  // Whether the type is complete, or can be completed now. Errors in the class itself go to Unit::loud.
  bool tryComplete(QualType type);
  // Whether `element`, which is incomplete, is a specialization of a template without a definition.
  static bool isUndefinedTemplate(QualType element);
  // `problem`: what the message says in front of the type.
  bool requireComplete(const Cx &cx, QualType type, SourceLoc loc, const char *problem = "incomplete type");
  bool requireCompleteResult(const Cx &cx, NodeId callee, QualType result, SourceLoc loc);
  // `what`: that something has the type.
  void failIncomplete(const Cx &cx, QualType type, SourceLoc loc, const char *what);
};

// BuiltinCalls.cpp
struct Builtins : Part {
  using Part::Part;
  // The declarations that a file begins with, for Unit::run: __int128_t, __builtin_va_list.
  void addPredefined();
  void declareOperatorsNew();
  void declareAllocation(Tok op, bool is_array, std::span<const QualType> params);
  // std::align_val_t. Declares it and the operators with it if the file has not; null if that cannot be.
  QualType alignmentType();
  void declareAlignedAllocations(QualType alignment);
  bool has_aligned_allocations = false;
  // Gives a namespace a symbol for something that no tree declares.
  void declare(SymbolKind kind, Decl &d, Scope &scope);

  QualType typeOfSignature(const char *&s);
  QualType builtinType(const BuiltinInfo &info);
  // Whether a declaration with this type is of the library function.
  bool isCompatibleBuiltin(QualType type, uint16_t id);
  // The function that __builtin_name or an undeclared name stands for.
  Function *builtinFunction(uint16_t id, Identifier *name, SourceLoc loc);
  // Whether a call can become something else. A function that has a name for its symbol is called; only strlen of a
  // literal is still a constant.
  bool isKnown(const Cx &cx, const Function &f);
  // None if it is an ordinary call.
  NodeId builtinCall(const Cx &cx, uint16_t id, SmallVector<NodeId> &args, SourceLoc loc);
  NodeId invoke(const Cx &cx, std::span<const NodeId> args, SourceLoc loc);
  NodeId builtinNode(const Cx &cx, Builtin id, QualType type, std::span<const NodeId> args, SourceLoc loc);
  // None if the value is not known.
  NodeId foldBuiltin(const Cx &cx, Builtin id, std::span<const NodeId> args, QualType type, SourceLoc loc);
  // `unread` gets the arguments that the result does not evaluate.
  NodeId atomicBuiltin(const Cx &cx, Builtin id, SmallVector<NodeId> &args, SmallVector<NodeId> &unread, SourceLoc loc);
  NodeId overflowBuiltin(const Cx &cx, Builtin id, SmallVector<NodeId> &args, SourceLoc loc);
  // Replaces `a` by its value, which has to be a constant from 0 to `max`, or any constant if `max` is 0. Returns false
  // after an error.
  bool readImmediate(const Cx &cx, NodeId &a, std::string_view name, int64_t max, SourceLoc loc);
  // None if it is another one.
  NodeId classifyBuiltin(const Cx &cx, Builtin id, SmallVector<NodeId> &args, SourceLoc loc);
  // For the parameters with pass_object_size of `f`, whose first argument is args[begin]: adds what they pass.
  bool addObjectSizes(const Cx &cx, const Fn &f, SmallVector<NodeId> &args, size_t begin, SourceLoc loc);
  // Returns what a parameter with pass_object_size(mode) passes for the argument `pointer`, without evaluating it
  // again.
  NodeId passedObjectSize(const Cx &cx, NodeId pointer, unsigned mode, bool is_dynamic, SourceLoc loc);
  // Returns the size behind `pointer` that the front end knows, from counted_by if `is_dynamic` or from the layout of
  // the object, or None.
  NodeId knownObjectSize(const Cx &cx, NodeId pointer, unsigned mode, bool is_dynamic, SourceLoc loc);
  // Returns what __builtin_dynamic_object_size(pointer, mode) gets from the attribute counted_by, as in clang, or None
  // if it says nothing about `pointer`, which has no side effects. `ignores_object` is set if `pointer` is computed
  // from a member with the attribute: then the layout of the object does not give the size, even without a count.
  NodeId countedSize(const Cx &cx, NodeId pointer, unsigned mode, bool &ignores_object, SourceLoc loc);
  // The parameter of the function around that has __builtin_object_size of its parameter `pointer`, or null.
  Variable *sizeParameter(const Cx &cx, NodeId pointer, unsigned mode);
  // Neon.cpp: `args` have the types of the parameters.
  NodeId neon(const Cx &cx, Builtin id, std::span<const NodeId> args, QualType result, SourceLoc loc);
  NodeId shuffleVector(const Cx &cx, SmallVector<NodeId> &args, SourceLoc loc);
  NodeId placeText(const Cx &cx, Builtin id, SourceLoc loc);
  NodeId sourceLocation(const Cx &cx, SourceLoc loc);
  NodeId constantCFString(const Cx &cx, NodeId literal, SourceLoc loc);
  // The address of a va_list as a value, or None if it is none. Bad after an error.
  NodeId vaListAddress(const Cx &cx, NodeId list, SourceLoc loc);
  // PrettyFunction.cpp: the values of __PRETTY_FUNCTION__ and __func__.
  std::string prettyFunction(const Function &f);
  std::string plainName(const Function &f);
};

// Constants.cpp: values that the compiler has to know, and the nodes for them
struct Constants final : Part, InterpreterHost {
  Interpreter interpreter;
  // An overflow is no constant.
  const bool checks_overflow;
  explicit Constants(Unit &u);

  // InterpreterHost
  const Body *bodyOf(const Function &f) override;
  bool readInitializer(const Variable &v) override;
  const Variable *capturedVariable(const Field &f) override;

  // Reads the initializer of a variable that has one, if that was not done.
  void findInitializer(Variable &v);
  // Whether the last evaluation gave a value of the type that stays: not if it is a pointer to a data member of a class
  // that has no layout yet.
  bool hasOffset(QualType type) const { return !interpreter.lacks_layout || !type->isMemberPointer(); }
  // Says what the object of an address is without the interpreter. Returns false if it does not live long enough.
  bool settle(Body &b, ConstantValue &value);
  bool evaluate(const Cx &cx, const Body &b, NodeId n, ConstantValue &value);
  // C: clang takes const variables in constant expressions as an extension.
  bool foldConst(const Cx &cx, NodeId n, ConstantValue &v);
  bool foldInteger(const Cx &cx, NodeId n, ConstantValue &v) {
    return foldConst(cx, n, v) && v.kind == ConstantValue::Int && !v.isBase();
  }
  // C: what the initializer of a static variable reads from const variables and strings becomes its value.
  bool foldStatic(const Cx &cx, NodeId &id);
  bool constantInteger(const Cx &cx, NodeId e, __int128 &value);
  // Whether std::is_constant_evaluated() was called for the last value of constantInteger().
  bool hasAskedIfConstant() const { return interpreter.has_asked_if_constant; }
  // As constantInteger, also folding reads of const objects in C++ as clang does with a warning.
  bool foldedInteger(const Cx &cx, NodeId e, __int128 &value);
  // Why the last evaluation failed, for messages.
  std::string evaluationNote() const;
  // If the last evaluation failed in a function: where, and the calls that led there.
  Notes callNotes() const;
  bool isUnknown() const;
  // Reports that it did, unless it met something with an error that was reported.
  bool failTo(const Cx &cx, SourceLoc loc, std::string message) const;
  NodeId evaluateImmediate(const Cx &cx, NodeId e, SourceLoc loc);
  NodeId constantNode(const Cx &cx, const ConstantValue &value, QualType type, SourceLoc loc);
  bool collectParts(const Cx &cx, ConstantObject &o, QualType type, uint64_t at, std::vector<Init> &out, SourceLoc loc,
                    bool is_base = false);
  // None if it has parts that the object file cannot have.
  NodeId objectNode(const Cx &cx, ConstantObject &o, QualType type, SourceLoc loc);
  bool isUsableInConstants(Variable &v);
  bool constantOf(Variable &v, ConstantValue &value);
  bool foldInitializer(Variable &v);
  // foldInitializer(), but also for what is no constant expression, like the value of a const double.
  bool foldsInitializer(Variable &v);
  bool checkConstexprType(const Cx &cx, QualType type, SourceLoc loc);
  bool checkConstant(const Cx &cx, Variable &v);
  // `v`: a const static data member with an initializer in its class.
  bool checkInClass(const Cx &cx, Variable &v);
  bool needsDynamicInitialization(Variable &v);
  // Whether `v` has constant destruction. The initialization of `v` must be constant.
  bool hasConstantDestruction(const Variable &v);
  bool isConstantInitializer(const Body &b, NodeId id);
};
} // namespace lamvil::front
