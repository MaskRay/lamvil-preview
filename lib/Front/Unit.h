//===- Unit.h - Entities, contexts and the parts of the analysis -*- C++ -*-===//
#pragma once

#include "Front/Conversions.h"
#include "Front/Tree.h"
#include "Front/Waiting.h"
#include "HIR/Builtins.h"
#include "HIR/Client.h"
#include "HIR/Interpreter.h"
#include "HIR/Layout.h"
#include "HIR/VTable.h"
#include "Lex/Diagnostics.h"
#include "Lex/Lexer.h"
#include "Lex/Literal.h"
#include "Lex/PreprocessingRecord.h"
#include "Support/Containers.h"
#include "Support/DenseMap.h"
#include <deque>
#include <memory>
#include <optional>
#include <ranges>
#include <tuple>
#include <unordered_map>
#include <unordered_set>

namespace lamvil::front {
using namespace hir;
using hir::DeclKind;
using hir::Field;

// Template arguments under construction. Few templates have more than 4.
using ArgList = SmallVector<TemplateArg, 4>;

class Parser;
class References;
class Unit;
struct Fn;
struct Frame;
struct Tmpl;

// An expression or statement with an error, which Cx::errors has recorded. A function that gets Bad as an operand
// returns Bad.
constexpr NodeId Bad = NodeId(~1u);

// How far a property of a declaration has been computed. A request while it is InProgress is part of a cycle.
enum class State : uint8_t { Unknown, InProgress, Known, Failed };

// Assigns `value` to `variable` until the end of the scope.
template <class T> class Restore {
  T &variable;
  const T old;

public:
  explicit Restore(T &variable) : variable(variable), old(variable) {}
  Restore(T &variable, T value) : variable(variable), old(std::exchange(variable, value)) {}
  Restore(const Restore &) = delete;
  ~Restore() { variable = old; }
  const T &value() const { return old; }
};

//===----------------------------------------------------------------------===//
// Environments
//===----------------------------------------------------------------------===//

// What the names in a tree stand for: a linked list from the innermost scope outwards. The same tree with another Env
// is another instance. A template parameter is "open" if it has no argument and stands for itself, as in the pattern of
// a template.
struct Env {
  enum Kind : uint8_t { Args, OfClass, OfFrame } kind;
  // Args: the parameters are open.
  bool is_open = false;
  // Args: the depth of the template parameter list.
  uint16_t depth = 0;
  // The template parameter lists, here and in `outer`, that are open or have a dependent argument.
  DepthMask open = 0;
  const Env *outer = nullptr;
  union {
    std::span<const TemplateArg> args = {};
    Class *cls;
    Frame *frame;
  };
  explicit Env(Kind kind = Args) : kind(kind) {}
};

// The parameters and local declarations of one instance of a function, indexed by Symbol::slot. A pack is a PackDecl.
// Each element of an expansion statement has a Frame of its own for the declarations in the statement, whose slots
// begin with `first_slot`.
struct Frame {
  const FunctionTree *tree;
  Fn *function;
  std::span<Decl *> slots;
  uint32_t first_slot = 0;
  bool is_element = false;
  // is_outline: for the parser while it is in the function. Declarations::outlined() creates a declaration when a name
  // needs it. is_hidden: the declarations are not available, as a lambda that captures by copy can make them const.
  bool is_outline = false, is_hidden = false;
  bool has(const Symbol &s) const { return s.slot - first_slot < slots.size(); }
  Decl *&operator[](const Symbol &s) { return slots[s.slot - first_slot]; }
};

//===----------------------------------------------------------------------===//
// Entities: the declarations of HIR with their tree and Env
//===----------------------------------------------------------------------===//

// What asked for an instance, for the notes of errors in it.
struct Request {
  // 0 if it is not known.
  SourceLoc loc = 0;
  // The instance is being analyzed, or has been.
  bool is_final = false;
  // The entity that was being analyzed then, or null.
  const Decl *by = nullptr;
};

struct Class : Record {
  ClassTree *tree = nullptr;
  Request request;
  const Env *env = nullptr;
  // The Env of the members: OfClass for this class, then `env`.
  const Env *inner = nullptr;
  State bases_known = State::Unknown, completed = State::Unknown;
  // The members, indexed by Symbol::slot. Each is created on the first request and null before that.
  std::span<Decl *> slots;
  // How many of ClassTree::specializations are declared.
  uint32_t num_specializations = 0;
  // The template that this class is an instance or the pattern of, or null.
  Tmpl *tmpl = nullptr;
  // Set for a copy of a class that only class template argument deduction or the mangled name of a lambda looks at, and
  // whose errors are not reported: the class that the deduction guide makes, or the copy itself. Otherwise null.
  Class *made_by_guide = nullptr;
  // The pattern of a template: the parameters are open, and `type` is a TemplateId or DependentName.
  bool is_open = false;
  // Templates::chooseDefinition() is choosing a partial specialization. If that needs a member of the class, the
  // recursion would not end.
  bool is_choosing = false;
  // Some class has this one as a direct or indirect non-public base, so its public members can be inaccessible.
  bool is_hidden_base = false;
  // Has been added to Unit::instances, or need not be, as only class template argument deduction considers the class.
  bool is_named_in = false;
  // Members without a symbol: implicit ones, and inherited constructors.
  ArenaList<Function *> implicit;
  // Inherited constructor templates, which have no symbol either.
  ArenaList<Tmpl *> inherited_templates;
  bool inherits_default_constructor = false;
  // A using-declaration names constructors of a base, also if all of them are copy or move constructors, which the
  // class does not get.
  bool inherits_constructors = false;
  // Sets of SpecialMember, without the destructor. plain_members: implicit and not deleted, and the same is true for
  // all bases and members, so that nothing needs to look at those. waiting_members: not in `implicit` yet, see
  // Classes::declareWaiting().
  uint8_t plain_members = 0, waiting_members = 0;
  // Functions and function templates that friend declarations in the class name. Argument-dependent lookup finds them.
  ArenaList<Decl *> friend_functions;
  // For the closure type of a lambda outside of functions: whether "this" is known there, as in the initializer of a
  // non-static member. Set by Lambdas::createClass.
  bool is_with_this = false;
  // For the closure type of a lambda in a pack expansion: the index of the element, see Cx::pack_index. Otherwise -1.
  int32_t pack_index = -1;
};

// [temp.arg.type]: GNU variable length arrays and types made from them are no template arguments.
inline bool canBeTypeArgument(QualType t) { return !isVariablyModified(t->isReference() ? t.element() : t); }

inline bool isInOpenClass(const Function *f) { return f && f->parent && as<Class>(f->parent)->is_open; }

struct Fn : Function {
  // The first declaration; what a definition elsewhere says is in tree->definition.
  FunctionTree *tree = nullptr;
  const Env *env = nullptr;
  Request request;
  State typed = State::Unknown, checked = State::Unknown, exception_known = State::Unknown;
  // An explicit specialization or instantiation: names in the declaration are not checked for access.
  bool ignores_access = false;
  // `params` is empty until Declarations::makeParameters, as most functions are only declared.
  bool has_no_variables = false;
  // Has been added to Unit::unchecked, because code that may never be used names it.
  bool is_noted = false;
  // A declaration in a block, whose default arguments are not visible in other scopes. entity() returns the function
  // that it declares.
  bool is_in_block = false;
  // Set by Templates::flatFunction: a type that makes no sense with the known arguments fails without a message.
  bool is_typed_quietly = false;
  Frame *frame = nullptr;
  Tmpl *tmpl = nullptr;
  // The last redeclaration that has been merged into this function.
  const FunctionTree *merged = nullptr;
  // The return type as written when it contains a placeholder, before deduction replaces it.
  QualType declared_result;

  const Fn *primary() const { return as<Fn>(rare->primary); }
  // Returns the number of implicit parameters at the end that have the sizes of objects, see ParamTree::sized.
  unsigned numSizes() const { return tree && tree->type->function ? tree->type->function->num_sizes : 0; }
  const Fn &entity() const {
    const Fn *f = this;
    while (f->is_in_block)
      f = f->primary();
    return *f;
  }
};

struct Var : Variable {
  VariableTree *tree = nullptr;
  const Env *env = nullptr;
  Request request;
  State typed = State::Unknown, initialized = State::Unknown;
  bool ignores_access = false, is_noted = false;
  // Has been added to Emission::named_variables.
  bool is_named = false;
  Tmpl *tmpl = nullptr;
  const VariableTree *merged = nullptr;
};

struct FieldDecl : Field {
  // The state of the default member initializer.
  bool is_evaluating = false, is_checked = false, has_error = false;
  VariableTree *tree = nullptr;
  // For a member of a closure type: the captured variable.
  const Variable *captured = nullptr;
  // The member for [*this] is const only because *this is const in the lambda around it. In the body, *this is not
  // const for that reason.
  bool is_const_copy = false;
};

struct EnumDecl : Enum {
  EnumTree *tree = nullptr;
  const Env *env = nullptr;
  State completed = State::Unknown;
  std::span<Decl *> slots;
};

struct Alias : Decl {
  static bool isKind(DeclKind k) { return k == DeclKind::Typedef; }
  TypedefTree *tree = nullptr;
  const Env *env = nullptr;
  State typed = State::Unknown;
};

// A using-declaration in an instance.
struct Import : UsingDecl {
  UsingTree *tree = nullptr;
  std::span<Decl *const> found;
  // If `found` has several functions: for each, a declaration that only names it.
  std::span<Decl *const> each;
};

struct Space : NamespaceDecl {
  Scope *names = nullptr;
};

struct ArgsKey {
  std::span<const TemplateArg> args;
  bool operator==(const ArgsKey &o) const { return std::equal(args.begin(), args.end(), o.args.begin(), o.args.end()); }
};
struct ArgsHash {
  size_t operator()(const ArgsKey &k) const { return hashOf(k.args); }
};

struct Tmpl : Template {
  TemplateTree *tree = nullptr;
  // The Env around the template parameter list.
  const Env *env = nullptr;
  // The Env in which the parameters are open, in addition to those that are open in `env`.
  const Env *own = nullptr;
  // For a member function template that is specialized for an instance of its class: the one of the class template, if
  // that has default arguments. Set by Templates::specializeMember.
  Tmpl *with_defaults = nullptr;
  State typed = State::Unknown;
  // The number of elements of TemplateTree::partials that are in `partials`.
  uint32_t num_partials = 0;
  // The instances by template arguments. Null if the arguments do not fit.
  std::unordered_map<ArgsKey, Decl *, ArgsHash> instances;
  // Alias, concept: the types or values by template arguments.
  std::unordered_map<ArgsKey, TemplateArg, ArgsHash> values;
  ArenaList<Tmpl *> partials;
  // The class with open parameters, for members of it that something names. Null until Templates::openClass() creates
  // it.
  front::Class *open_class = nullptr;
};

// Appended to "use of 'A'".
constexpr const char *wrong_tag = " with tag type that does not match previous declaration";
constexpr const char *more_lax = "exception specification of overriding function is more lax than base version";
// Returns the first declaration in the source, or null for an implicit entity.
const DeclTree *treeOf(const Decl &d);

//===----------------------------------------------------------------------===//
// Contexts
//===----------------------------------------------------------------------===//

// A name or a type that a diagnostic is about. If there was an error in it before, the diagnostic may only be a
// consequence, see Errors::follow().
struct Subject {
  std::string_view name;
  QualType type;
  Subject(const Identifier *name) : name(name ? name->name : "") {}
  Subject(std::string_view name) : name(name) {}
  Subject(const std::string &name) : name(name) {}
  Subject(QualType type) : type(type) {}
};
using Subjects = std::initializer_list<Subject>;

// The destination of errors. A quiet Errors only records that there was one, for analysis that may fail: SFINAE,
// overload resolution, type traits.
class Errors {
  Unit *const u;
  const bool is_quiet = true;
  // Set while a default argument or default member initializer is analyzed: where it is used, and where it is written.
  SourceLoc used_at = 0, written_at = 0;

public:
  // An error was reported, also to a quiet Errors. Reset by goOn().
  bool has_failed = false;
  // An error was not printed, because it may be a consequence of an earlier one.
  bool is_silent = false;

  // Returns `loc`, or if a default initializer is analyzed for a use at `loc`, where the initializer is written.
  SourceLoc written(SourceLoc loc) const { return loc && loc == used_at ? written_at : loc; }

  explicit Errors(Unit *u) : u(u), is_quiet(false) {}
  // Creates a quiet Errors.
  explicit Errors(Unit &u) : u(&u) {}
  explicit Errors(const Errors *outer) : u(outer->u) {}
  Errors(const Errors &) = delete;
  bool isQuiet() const { return is_quiet; }
  bool isQuietInCXX() const;
  void report(SourceLoc loc, std::string message);
  // Reports an error after which the analysis can continue as if there was none.
  void note(SourceLoc loc, std::string message);
  void unsupported(SourceLoc loc, std::string feature);
  // Fails without a message, because the reason for the failure was reported before.
  void silence();
  // Reports an error, but only if there was no earlier one, of which this one would be a consequence.
  void follow(SourceLoc loc, std::string message);
  // Reports an error, but only if no name in `about` had an earlier one, of which this one may be a consequence.
  // `is_lookup`: the error is that a class has no member of some name. Errors in other members of the class do not
  // matter then.
  void follow(SourceLoc loc, std::string message, Subjects about, bool is_lookup = false);
  // Called after a declaration or statement with an error. Returns whether to look for more errors.
  bool goOn();
  // The lifetime of the analysis of a default argument or default member initializer, whose errors are reported where
  // it is written.
  class Default {
    Errors &errors;
    const SourceLoc used_at, written_at;

  public:
    Default(Errors &errors, SourceLoc used, SourceLoc written)
        : errors(errors), used_at(errors.used_at), written_at(errors.written_at) {
      errors.used_at = used, errors.written_at = written;
    }
    Default(const Default &) = delete;
    ~Default() { errors.used_at = used_at, errors.written_at = written_at; }
  };
};

// const, & and the like behind the parameters of a function. `ref_qualifier`: 1 is &, 2 is &&.
std::string qualifiersOf(unsigned quals, unsigned ref_qualifier);
std::string_view spellingOf(const Token &t);
// `base`: the token that the extent counts from.
std::string textOf(const Token *base, const Extent &e);

// The state of the function body or variable initializer whose nodes are being created. Only its statements and
// expressions change the state, in source order.
struct BodyState {
  Body &body;
  Fn *function = nullptr;
  // The body has the initializers of other variables, too.
  bool is_shared = false;
  // An instance has a discarded statement of "if constexpr".
  bool has_discarded = false;
  // The last expression of a statement expression, behind labels: its value is used.
  const ExprTree *last_value = nullptr;
  // See Body::scopes.
  uint32_t scope = 0;
  unsigned num_loops = 0;
  struct Switch {
    QualType type, condition_type;
    NodeId last_case, first_case;
    bool has_default;
    uint32_t region;
    // The last token.
    const Token *end;
    // How many nodes the body had in front of its statement.
    uint32_t first_node;
  };
  OwnedVec<Switch> switches = {};
  // The local variables of the scopes around, in the order of their declarations.
  OwnedVec<Var *> open_variables = {};
  // The innermost expansion statement around: the sizes of `switches` and `local_labels` in front of it.
  struct Expansion {
    size_t num_switches, num_labels;
  };
  const Expansion *expansion = nullptr;
  std::vector<std::pair<Identifier *, Label *>> labels = {}, local_labels = {};
  struct Region {
    uint32_t outer;
    // Something happens when it is left: a destructor or cleanup function runs, or a try block ends.
    bool has_exit;
  };
  OwnedVec<Region> regions = {};
  uint32_t region = 0;
  struct Jump {
    // Null: a computed goto, to every label whose address is taken.
    const Label *label;
    uint32_t region;
    SourceLoc loc;
    bool is_asm = false;
  };
  OwnedVec<Jump> jumps = {};
  uint32_t num_labels = 0;
  // Temporaries in the expression that have to be destroyed.
  unsigned num_temporaries = 0;
  // A temporary with a destructor lives as long as the variable that the expression initializes.
  bool extends_destroyed = false;
  struct Returned {
    NodeId statement;
    uint32_t scope;
    const Variable *variable;
  };
  OwnedVec<Returned> returned = {};
  // The first scope in the innermost try block around the current code. A throw expression implicitly moves only
  // variables that are declared in the block.
  uint32_t try_scope = 0;
  bool is_function_tried = false;
  bool is_in_handler = false;
  // A return statement in a coroutine was reported.
  bool has_wrong_return = false;
  // The declared return type with its placeholder, e.g. "auto *".
  QualType result_pattern = {};
  // Assignments to the sizes of variable arrays that the next declaration or expression needs.
  SmallVector<NodeId> pending_sizes = {};
  // Where the sizes, labels and jumps of an operand start.
  struct Mark {
    size_t num_sizes, num_labels, num_jumps;
  };
  Mark mark() const { return {pending_sizes.size(), labels.size(), jumps.size()}; }
  // C: arrays that a declaration in a block gives a bound, with the type to restore at the end of the block.
  std::vector<std::pair<Var *, QualType>> outside_bounds = {};
  // In an instance: the type of a variable has an error, so the rest of the block is not analyzed.
  bool is_cut = false;
  uint64_t flexible_end = 0;
  // If this is the body of a lambda: the captures, and the body around the lambda.
  struct Lambda {
    Class *record;
    BodyState *outer;
    const struct Cx *outer_cx;
    bool captures_by_copy = false, captures_by_reference = false;
    // The body is only analyzed to find the captures. The parameters of a generic lambda are open.
    bool is_open = false;
    std::vector<Capture> captures = {};
    // The values of the captures, which are nodes of the body around the lambda.
    SmallVector<NodeId> inits = {};
  } *lambda = nullptr;
  // References in the expression to constants of an enclosing function. Reading the value removes a reference. The
  // constants of those that remain are captured, see Operators::captureConstants().
  SmallVector<NodeId> named_constants = {};
};

// C: which bounds of arrays have to be constant. Folded: also those that only the compiler can evaluate.
enum class Bounds : uint8_t { Plain, Folded, OfParameter, Constant };

// The context of the analysis of a tree. It is passed down as a const reference; a function that needs another context
// changes a copy.
struct Cx {
  // A Cx is copied often. To avoid padding, pointers are first, then members of 4 bytes.
  const Env *env = nullptr;
  BodyState *state = nullptr;
  Errors *errors = nullptr;
  // The token that extents are relative to, see DeclTree::base.
  const Token *base = nullptr;
  // The class and function whose access rights apply: the innermost ones around the code.
  const Record *access_class = nullptr;
  const Function *access_function = nullptr;
  // The class that uses an alias template. Its access rights apply in the template, too.
  const Record *alias_class = nullptr;
  // The type of "this" in a declaration, where there is no function.
  QualType this_type = {};
  // The operand of decltype.
  const ExprTree *decltype_operand = nullptr;
  // The parameter or field whose default argument or initializer is read.
  const Decl *default_of = nullptr;
  // Points to a flag that is set if `initialized_object` is used.
  bool *uses_initialized_object = nullptr;
  // The class of the base that is being initialized; it may be abstract.
  const Record *initialized_base = nullptr;
  // The variable whose initializer is analyzed.
  const Decl *initialized_variable = nullptr;
  // The class that a constructor copies an object of. If the argument of the constructor needs such a copy first, the
  // recursion would not end.
  const Record *copied_class = nullptr;
  // The name of the operator to look up as the parser has seen it, or null to look only in the namespaces around the
  // function.
  const NameTree *operators = nullptr;
  // The index of the element that the name of a pack stands for, or -1 outside of expansions.
  int32_t pack_index = -1;
  // Where the default argument or default member initializer that is analyzed is used. Otherwise 0.
  SourceLoc default_loc = 0;
  // The object whose members get their default initializers: Opaque, or None.
  NodeId initialized_object = NodeId::None;
  // The node that Object stands for in the operand of offsetof.
  NodeId offsetof_object = NodeId::None;
  // The nesting depth of template instantiations.
  uint32_t instance_depth = 0;
  // Declarations with a larger Symbol::order are not visible, unless an instance is made.
  uint32_t order = ~0u;
  // In a defaulted comparison: `order` where it is used. Argument-dependent lookup sees declarations up to it.
  uint32_t order_of_use = 0;
  Bounds bounds = Bounds::Plain;
  // In an unevaluated operand, e.g. of sizeof or decltype.
  bool is_unevaluated = false;
  // The expression has the same value as `decltype_operand`, so a call may return an incomplete class.
  bool is_decltype_operand = false;
  // In a discarded statement of "if constexpr", or in code that is only checked for errors.
  bool is_discarded = false;
  // In an immediate function context: the first statement of "if consteval", or a consteval function.
  bool is_immediate = false;
  // The operand of &, which names a member instead of using it.
  bool is_address_operand = false;
  // A user-defined conversion is in progress: the arguments of the constructor take no other one.
  bool is_nested_conversion = false;
  // The argument of a constructor that copies it in a direct initialization: explicit conversion functions count, too.
  bool is_copied_directly = false;
  // Set while overload resolution asks whether a list can initialize an aggregate: destructors are not checked.
  bool is_ranking_list = false;
  // The code is not in the immediate context of a substitution: a function body, a default argument, or an expression
  // that does not depend on template parameters.
  bool accepts_extensions = false;
  // In a C-style cast, which can convert to an inaccessible base.
  bool ignores_base_access = false;
  // An implicit assignment copies a base: only its own part, and no virtual call.
  bool is_base_assignment = false;
  // In an instance of a template: names see everything that was declared so far.
  bool is_instance = false;
  // Access is not checked. The parser sets this when it asks what a name is, as the enclosing declaration checks the
  // access later. Code with the attribute unavailable may use everything.
  bool ignores_access = false;
  // `default_loc` is that of a default argument.
  bool is_default_argument = false;
  // In the initializer of a capture. Outside of functions, a lambda in it has no name that other files can refer to.
  bool is_in_capture = false;
  // A type is only encoded for debug information, an index or a comparison. Lookup must not complete classes for that.
  bool is_encoded = false;

  Body &body() const { return state->body; }
  Fn *function() const { return state->function; }
  Node &node(NodeId n) const { return state->body[n]; }
  QualType typeOf(NodeId n) const { return state->body[n].type; }
  SourceLoc locOf(NodeId n) const { return state->body[n].loc; }
  SourceLoc loc(const Extent &e) const { return base ? base[e.at].loc : 0; }
  // Returns the location of the type at the beginning of the declaration `t`, after qualifiers.
  SourceLoc locOfType(const TypeTree &t) const;
  bool failed() const { return errors->has_failed; }
  // Whether an extension that is accepted elsewhere is an error, because the code is in a constraint or in SFINAE.
  // Overload resolution finds the function as if the extension was valid.
  bool rejectsExtensions() const { return errors->isQuietInCXX() && !is_ranking_list && !accepts_extensions; }
  NodeId fail(SourceLoc loc, std::string message) const {
    errors->report(loc, std::move(message));
    return Bad;
  }
  NodeId follow(SourceLoc loc, std::string message) const { return errors->follow(loc, std::move(message)), Bad; }
  bool failTo(SourceLoc loc, std::string message) const { return errors->report(loc, std::move(message)), false; }
  bool followTo(SourceLoc loc, std::string message) const { return errors->follow(loc, std::move(message)), false; }
  NodeId follow(SourceLoc loc, std::string message, Subjects about, bool is_lookup = false) const {
    return errors->follow(loc, std::move(message), about, is_lookup), Bad;
  }
  bool followTo(SourceLoc loc, std::string message, Subjects about, bool is_lookup = false) const {
    return errors->follow(loc, std::move(message), about, is_lookup), false;
  }
  NodeId unsupported(SourceLoc loc, std::string feature) const {
    errors->unsupported(loc, std::move(feature));
    return Bad;
  }
  Cx unevaluated() const {
    Cx c = *this;
    c.is_unevaluated = true;
    return c;
  }
  Cx withPack(int32_t index) const {
    Cx c = *this;
    c.pack_index = index;
    return c;
  }
  Cx withOperators(const NameTree *n) const {
    Cx c = *this;
    c.operators = n;
    return c;
  }
};

// An analysis that may fail without a message. The destructor removes the nodes that it created unless keep()
// succeeded.
class Attempt {
  BodyState *const state;
  uint32_t num_nodes = 0, num_lists = 0, num_inits = 0;
  unsigned num_temporaries = 0;
  bool is_kept = false;

public:
  Errors errors;
  Cx cx;
  explicit Attempt(const Cx &outer);
  Attempt(const Attempt &) = delete;
  ~Attempt();
  bool failed() const { return errors.has_failed; }
  // Returns whether nothing failed; then the nodes stay.
  bool keep() { return is_kept = !failed(); }
};

// A temporary Body for nodes of which only the type or value is needed.
struct Scratch {
  Body body;
  BodyState state{body};
};

// The declarations that a name finds, the newest first. An expression of the kind OverloadSet stands for them until a
// call or a target type chooses one: Node::b is the index in Unit::overloads, Node::a the object or None, extra:
// OverloadFlags.
struct Overloads {
  std::span<Decl *const> decls;
  bool has_args = false;
  std::span<const TemplateArg> args;
  // The class in which the name was looked up, for access.
  const Record *naming = nullptr;
  // The name for argument-dependent lookup, or null if it is qualified.
  const NameTree *name = nullptr;
};

//===----------------------------------------------------------------------===//
// Parts
//===----------------------------------------------------------------------===//

// The parts have no state; Unit has the tables.
struct Part {
  Unit &u;
  explicit Part(Unit &u) : u(u) {}
};

// Lookup.cpp: from symbols to entities, and names that only an instance can look up
struct Lookup : Part {
  using Part::Part;
  using Found = SmallVector<Decl *>;
  // Returns the Env that has the slot of the symbol: OfClass, OfFrame or Args. Null if the symbol is neither templated
  // nor local.
  const Env *envOf(const Env *env, const Symbol &s);
  // Returns the entity of the symbol in the Env, which is created on the first request. Of a pack, `cx` selects the
  // element. `in`: the class that has the symbol, if it is none of the Env. Null after an error.
  Decl *entityOf(const Cx &cx, Symbol &s, Class *in = nullptr);
  Decl *memberAt(Class &c, Symbol &s);
  void completeNamed(Class &c);
  void completeWithoutMember(Class &c);
  // Appends the declarations that `out` does not have.
  static void addNew(Found &out, std::span<Decl *const> decls);
  // Appends all declarations of a name from `newest` on, without hidden ones unless `with_hidden`: functions, function
  // templates and what using-declarations name; or one other entity.
  void add(const Cx &cx, Symbol *newest, Class *in, Found &out, bool with_hidden = false);
  bool isType(const Cx &cx, const NameTree &n);
  // Returns the class for NameTree::local_class if it, or a base, has the name. Otherwise null.
  Class *localClass(const Cx &cx, const NameTree &n);
  // Finds the members of a name in the class and its bases, including implicit ones. False after an error; to find none
  // is not an error.
  bool findMembers(const Cx &cx, Class &c, const Identifier *id, Found &out, SourceLoc loc, Class **owner = nullptr);
  // Finds the members of a name in the class itself, not in its bases.
  void ownMembers(Class &c, const Identifier *id, Found &out);
  // Reports the use of a member "_" if its class has several, also in anonymous unions. Returns false then.
  bool checkPlaceholder(const Cx &cx, const Field &f, SourceLoc loc);
  bool hasImplicit(const Class &c, const Identifier *id) const;
  void constructorsOf(Class &c, Found &out);
  // Returns why nothing can be found in `scope`: it is not defined, or no class or enumeration. Otherwise empty.
  std::string scopeError(QualType scope);
  bool checkScope(const Cx &cx, const NameTree &name, QualType scope);
  // Finds the declarations of a name. False after an error; to find none is an error unless `may_be_missing`.
  bool find(const Cx &cx, const NameTree &name, Found &out, bool may_be_missing = false, Class **naming = nullptr);
  // Checks that `found`, which `name` names, has a template if `name` is written with the keyword "template".
  bool checkTemplateKeyword(const Cx &cx, const NameTree &name, std::span<Decl *const> found);
  void byArguments(const Cx &cx, const NameTree &name, std::span<const NodeId> args, Found &out);
  void byArguments(const Cx &cx, const Identifier *id, std::span<const NodeId> args, Found &out);
  void byArguments(const Cx &cx, const Identifier *id, std::span<const NodeId> args, uint32_t order, Found &out);
  // Finds a declaration in the namespace std, or in an inline namespace in it. Null if there is none.
  Decl *inStd(std::string_view name);
  Identifier *special(std::string_view name);
  Identifier *const id_ctor = special("{ctor}"), *const id_assign = special("operator="),
                    *const id_conversion = special("operator type");

  // For Types::ofName
  // Whether the symbol of the name has an entity in the Env or is the same everywhere.
  bool isBound(const Cx &cx, const NameTree &n);
  // Sets `type` to the type before the last "::", or to null for a namespace. False after an error.
  bool scopeType(const Cx &cx, const NameTree &n, QualType &type);
  // Returns the open class around the code that the dependent type `type` names (the current instantiation), or null.
  Class *openClassIn(const Cx &cx, QualType type);
  static bool hasOpenBase(const Class &c);
  // Returns the class that `tree` declares. For a template or partial specialization, it is the open class.
  Class *classOfTree(const Cx &cx, const ClassTree &tree);
  // Returns the DeclScope of the namespace around `s`.
  DeclScope *scopeOf(const Scope *s);
  // Returns the type, or the class or alias template, that the name stands for. Null if there is none or after an
  // error.
  // `scope`: what scopeType() returns for `n`, or null if the caller has not asked for it.
  // `only_types`: other members do not hide types, as before "::".
  Decl *findType(const Cx &cx, const NameTree &n, QualType scope = {}, bool only_types = true);
  // Returns the class that `s` is a member of.
  Class *classOfMember(const Cx &cx, const Symbol &s, Class *in);
  // The class that has a member of some name, and the symbol of the member, which is null for an implicit one.
  struct Place {
    Class *owner = nullptr;
    Symbol *symbol = nullptr;
    // The last virtual base on the path to `owner`, or null.
    const Class *virtual_base = nullptr;
  };
  // Whether `base` is a virtual base of `c`, also an indirect one.
  static bool hasVirtualBase(const Record &c, const Record &base);
  // Returns the largest Symbol::order that a lookup in `c` finds. While the type of a member or the value of an
  // enumerator is computed, it and the members behind it are not declared yet, except for the bodies of member
  // functions:
  //   template <class T> struct S { using A = decltype(has_value<S>(0)); static const int value = 1; };
  uint32_t visibleOrder(const Cx &cx, const Class &c);
  // Whether the code is in the class `c`, also in a member class or in the body of a function.
  static bool isIn(const Cx &cx, const Class &c);
  // Finds the class that has a member of the name. The result has no owner if there is none or after an error.
  // `has_args`: template arguments follow the name, so instances of one template in several bases are not ambiguous but
  // name the template.
  // `skips_others`: set to true if `is_type` ignores a member.
  Place placeOf(const Cx &cx, Class &c, const Identifier *id, bool is_type, SourceLoc loc, bool has_args = false,
                bool *skips_others = nullptr);

private:
  bool selectConversions(const Cx &cx, const NameTree &n, Found &found);
  Decl *create(const Cx &cx, Symbol &s, const Env *env, DeclScope *scope);
  void search(Class &c, const Identifier *id, bool is_type, SmallVector<Place> &found,
              const Class *virtual_base = nullptr, bool *skips_others = nullptr, uint32_t order = ~0u);
  void addImport(const Cx &cx, Symbol &s, Class *in, Found &out);
};

// Types.cpp: from trees to types
uint32_t parseMacOSVersion(std::string_view text);

struct Types : Part {
  using Part::Part;
  // Returns the type of a tree, or null after an error. "auto" is not deduced.
  QualType of(const Cx &cx, const TypeTree &t);
  QualType ofName(const Cx &cx, const NameTree &n, bool only_types = true);
  const char *kindOf(const DeclTree *d) const;
  std::string tagError(const DeclTree *d, Tok key, bool has_args) const;
  // Returns the type that a declaration names, or null if it names none.
  QualType ofDecl(const Cx &cx, Decl *d);
  // Returns the class of a class type, or the open class of the template for a dependent TemplateId. Otherwise null.
  Class *classOf(QualType t);
  QualType adjustParameter(QualType t);
  // WrittenTypes.cpp: tells TranslationUnit::written how `d` writes its type, or that of a function.
  void noteWritten(const Cx &cx, const Decl &d, const TypeTree &t, QualType type);
  const WrittenType *written(const Cx &cx, const TypeTree &t, QualType type);
  // Whether `only`, the only parameter and without a name, is that of f(V), where V stands for void.
  static bool meansNoParameters(const ParamTree &only, QualType type);
  // Returns the type changed by the attributes that apply to the type itself: mode, vector_size, aligned.
  QualType withAttributes(const Cx &cx, QualType t, AttributeTrees attributes, Attributes &a);
  void attributesOf(const Cx &cx, AttributeTrees attributes, Attributes &a);
  // `place`: a set of AttributePlaces.
  bool checkPlaces(const Cx &cx, AttributeTrees attributes, uint32_t place);
  // Only those that say something of the name of a class or template, whose parameters are not known here.
  void tagsOf(const Cx &cx, AttributeTrees attributes, Attributes &a);
  QualType applyAttributes(const Cx &cx, QualType type, Attributes &a, SourceLoc loc);
  // C: "_Alignas" can not ask for less than the type has.
  bool checkAlignas(const Cx &cx, const Attributes &a, QualType type);
  bool checkAlignas(const Cx &cx, const VariableTree &t, QualType type);
  bool checkLocalVLA(const Cx &cx, QualType type, SourceLoc loc);
  QualType failDeduced(const Cx &cx, QualType type, SourceLoc loc, const char *place);
  // Returns the type of a function, and puts the parameters into `frame`. `is_declaration`: `t` is the type of the
  // function of the frame. `params` then stays empty if Declarations::makeParameters() can create them later.
  QualType ofFunction(const Cx &cx, const TypeTree &t, Frame &frame, bool is_declaration,
                      std::vector<Variable *> &params, std::vector<PackDecl *> &packs);

  Var *parameter(const Cx &cx, const ParamTree &p, QualType type, uint32_t index);

private:
  QualType make(const Cx &cx, const TypeTree &t);
  QualType arrayOf(const Cx &cx, const TypeTree &t, bool is_parameter = false);
  bool checkElement(const Cx &cx, QualType element, SourceLoc loc);
  bool parameters(const Cx &cx, const FunctionTypeTree &f, Frame &frame, bool may_wait, std::vector<Variable *> &params,
                  std::vector<PackDecl *> &packs, SmallVectorImpl<QualType> &types);
  void alignmentOf(const Cx &cx, const AttributeTree &t, Attributes &a);
  void attributeOf(const Cx &cx, const AttributeTree &t, Attributes &a);
  void enableIf(const Cx &cx, const AttributeTree &t, Attributes &a);
};

// The type that is deduced for "auto" in the first declarator of a declaration.
struct DeducedAuto {
  QualType type;
  const Identifier *name = nullptr;
};

// Declarations.cpp: entities, and the queries for what is known of them
struct Declarations : Part {
  using Part::Part;
  std::string underlyingError(QualType given, QualType old);
  // Creates the entity of a declaration in an Env. It is not typed yet. `scope`: the scope that it is a member of.
  Decl *create(const Cx &cx, DeclTree &t, const Env *env, DeclScope *scope);
  // Called after the parser has read a declaration at namespace scope.
  void declare(DeclTree &t);
  bool completeBases(Class &c);
  // Creates the variables of the parameters. Bodies, default arguments and mangled names need them, the type does not.
  void makeParameters(Fn &f);
  // Lets `cx` see the variables around the parser in `t`. False if a local class is in the way.
  bool enterOutline(Cx &cx, const FunctionTree &t);
  // Sets `slot` to a local variable or typedef with its type, and a value if it is constant. `slot` stays null for a
  // variable whose address a type can name and for a declaration of a class, as the analysis of the body creates
  // different ones.
  void outlined(const Cx &cx, Symbol &s, Decl *&slot);
  // Completes the class if it is not complete. Returns whether it is complete now.
  bool complete(Class &c);
  // Completes the classes among `args` that wait in a header for somebody to need them. That can be a specialization
  // with such an argument that the class itself needs, which is then completed while it is completed:
  //   template <class T> struct Ref : Result<T> {};   // Result<T> looks for T::result_type.
  //   class Op { List<Ref<Op>> children; };           // List<T> needs sizeof(T).
  void completeArguments(std::span<const TemplateArg> args);
  // Completes the arguments of the specialization `c` of a primary template with `definition` that a member alias of it
  // looks into. Such an argument goes first, as it can have members that need all of `c`:
  //   template <class J> struct Iter { using value = typename J::value; static_assert(sizeof(value), "");
  //                                    using later = int; };
  //   template <class T> struct Json { using value = T; void set(typename Iter<Json>::later); };
  void completeLookedInto(const Class &c, const ClassTree &definition);
  // How many classes are being completed, or their bases.
  uint32_t num_completing = 0;
  // The member aliases and functions whose types are being computed.
  uint32_t num_typing_members = 0;
  // How often something needed a class or a deduced return type that is not complete yet, or a member that is not
  // declared yet. What failed for that reason can succeed later.
  uint32_t num_unfinished = 0;
  // Whether the type of a member is being computed before something has completed the class. The class is incomplete
  // then, as the members behind that one may need the type.
  bool isTypingMember(const Class &c);
  // Completes the class unless the type of a member is being computed, as the rest of the class may need that type.
  void completeUnlessTyping(Class &c);
  // Completes an instance of a template before the definition of a member class, a default argument or an exception
  // specification in it is instantiated. What that names can need the instance, which can need the same: a partial
  // specialization that is being chosen. `c` can be null. Does nothing while a class is being completed.
  void completeInstance(Class *c);
  // `block`: the context of the statement that defines a local enumeration, which knows the lambdas around it, or null.
  bool complete(EnumDecl &e, const Cx *block = nullptr);
  // C23.
  bool isSameTag(QualType a, QualType b, bool is_anonymous);
  // Computes the type and the parameters. A deduced return type needs result().
  bool typed(Fn &f);
  // `is_quiet`: the use of a specialization of a variable template that needs the type reports no errors.
  bool typed(Var &v, bool is_quiet = true);
  // `type`: the written type if it is known. In a block, only the statement knows the lambdas around it, and another
  // evaluation would create another closure type.
  bool typed(Alias &a, QualType type = {});
  bool typed(Tmpl &t);
  // Creates the body, also of an implicit function. False if there is no definition or it has an error. `is_pattern`:
  // only looks for errors; the parameters of the templates around the function are open.
  bool checkBody(Fn &f, bool is_pattern = false);
  // Before `f` is emitted: checks it, also again if checkUnused() freed its body. False if it has none.
  bool needBody(Fn &f);
  // Looks for errors in the body or the initializer of an entity in Unit::unchecked. Called at the end of the file.
  void checkUnused(Decl &d);
  // Looks for errors in a definition in a template that occur with any template arguments.
  void checkPattern(FunctionTree &t);
  void checkPattern(ClassTree &t);
  // Deduces the return type from the body if it has a placeholder. False after an error.
  bool result(Fn &f, const Cx &cx, SourceLoc loc);
  // For the parser: false if the symbols name types that are different with any template arguments.
  bool nameSameType(Symbol &a, Symbol &b);
  // Whether the typedef agrees with others of the name in its scope.
  bool checkTypedef(const Cx &cx, Alias &a);
  bool isNoexcept(const Function &f);
  // Returns the type of a function. Since C++17, it includes the value of noexcept(...).
  QualType typeOf(const Function &f);
  // Analyzes the initializer.
  bool initialize(Var &v);
  NodeId defaultArgument(const Cx &cx, Fn &f, size_t param, SourceLoc loc);
  // Checks the default arguments of a function declared in a block that name local declarations. They can have errors
  // even if no call needs them.
  bool checkDefaultArguments(const Cx &cx, Fn &f);
  // Checks the access to enumerators that a using-declaration outside a class names.
  bool checkUsing(const Cx &cx, const UsingTree &t);
  NodeId fieldInitializer(const Cx &cx, FieldDecl &f, SourceLoc loc);
  // Returns the context for the body or a declaration of `f`.
  Cx contextOf(const Fn &f, BodyState &s, Errors &errors);
  Cx contextOf(const Class &c, BodyState &s, Errors &errors);
  bool isSame(Tmpl &a, Tmpl &b);
  // Whether the functions have the same trailing requires-clause.
  bool isSameClause(Fn &a, Fn &b);
  bool isSameFunction(const FunctionTree &a, const Env *a_env, const FunctionTree &b, const Env *b_env,
                      bool skips_a = false, bool skips_b = false);
  // Checks that a later declaration of `f` has the same exception specification: `t`, or the tree of `later`.
  bool checkExceptions(const Cx &cx, const Fn &f, const FunctionTree &t);
  bool checkExceptions(const Fn &f, const Fn &later, Errors &errors);
  // Checks that `f` has the calling convention of attribute preserve_none if a later declaration has it.
  bool checkConvention(const Cx &cx, const Function &f, CallConv convention, SourceLoc loc, bool is_explicit = false);
  bool hasSameResult(const Decl &old, const Decl &d);
  // For the parser: returns the symbol in the scope that `later`, a function or function template, redeclares, or null.
  Symbol *previous(const Scope &in, DeclTree &later);
  // Merges the redeclarations that have been parsed since the last call. False after an error.
  bool update(Fn &f);
  bool update(Var &v);
  void emit(Fn &f);
  void emit(Var &v);
  // Declares the explicit specializations in the class.
  void declareSpecializations(Class &c);
  void readInstantiation(Entity &e, const DeclTree *tree);
  // Reports a declaration of `v` that does not agree with the previous ones about thread_local.
  bool checkThread(const Cx &cx, const Variable &v, bool is_thread, SourceLoc loc);
  // Sets the attributes of the explicit specialization `to`, whose declaration has the attributes `trees`. `own` is an
  // entity for that declaration alone.
  bool specializeAttributes(const Cx &cx, Entity &to, const Entity &own, AttributeTrees trees, SourceLoc loc);

private:
  // The type of "auto" in the declaration whose variables initialize() has analyzed last.
  DeducedAuto deduced;
  std::pair<const Specifiers *, const Env *> deduced_in;

  Cx contextOf(const Fn &f, const FunctionTree *tree, const Env *env, Frame *frame, BodyState &s, Errors &errors);
  Decl *createExternal(const Cx &cx, DeclTree &t);
  Decl *findUnseen(Decl &e);
  bool mayWait(const DeclTree &t) const;
  bool merge(Fn &f, const FunctionTree &t, const Env *env, Errors &errors);
  bool merge(Var &v, const VariableTree &t, Errors &errors);
  bool addDefinition(Fn &f, const FunctionTree &t, const Env *env);
  bool isSame(Fn &a, Fn &b);
  bool addFriend(const Cx &cx, Class &c, const FriendTree &t, SmallVector<const Decl *> &friends);
  Frame *frameFor(Fn &f, const FunctionTree &t);
  void nameParameters(Fn &f, const FunctionTree &t);
  void define(Fn &f, const FunctionTree &t);
  void noteInline(Fn &f);
  void define(Var &v, const VariableTree &t);
  void specialize(const Cx &cx, TemplateTree &tree, DeclScope *scope);
  // C: merges the type of a redeclaration into that of the entity.
  bool mergeType(Fn &f, const FunctionTree &t, const Env *env, Errors &errors);
  bool mergeType(Var &v, const VariableTree &t, const Env *env, Errors &errors);
  QualType typeInC(const Cx &cx, const FunctionTree &t, Frame &frame, std::vector<Variable *> &params);
  // Puts the parameters of the definition into the frame.
  bool parametersInC(const Cx &cx, Fn &f, const FunctionTree &t, Frame &frame);
  // C: returns the function or variable at file scope that a declaration with linkage in a block refers to.
  Decl *createExternalC(const Cx &cx, DeclTree &t);
  // C: a name for the assembler has to come before the first use and agree with others.
  void checkAsmName(const Cx &cx, const Entity &e, const Attributes &a, SourceLoc loc);
  bool completeC(const Cx &cx, EnumDecl &e, const EnumTree &t, const Attributes &attrs);
  void noteUnavailable(const Cx &cx, const EnumConstant &c, const EnumDecl &e, const EnumeratorTree &t);
  // C23. The types of members have to be the same, not only compatible.
  bool isSameInC(QualType a, QualType b);
  bool checkRepeated(const Cx &cx, const Decl &d, Symbol *first);
  void defineC(Fn &f);
  void defineC(Var &v, const VariableTree &t);
  void declareAnonymousUnion(const Cx &cx, VariableTree &t, DeclScope *scope);

  // DeclarationChecks.cpp
  bool checkFunction(const Cx &cx, const Fn &f);
  // Checks an instance of a function template for errors that depend on the template arguments.
  bool checkInstance(const Cx &cx, const Fn &f);
  bool checkUsedNames(const Cx &cx, const UsingTree &t, QualType type);
  bool checkUsing(const Cx &cx, Class &c, const UsingTree &t, QualType type);
  bool checkUsingInInstance(const Cx &cx, Class &c, const UsingTree &t);
  bool checkFriendParams(const Cx &cx, const FriendTree &t);
  static bool hasSameObject(const Class &c, const Fn &f, const Fn &g);
  bool checkRefQualifiers(const Cx &cx, const Fn &f, const Fn &g);
  bool checkOverload(const Cx &cx, Class &c, Fn &f, const Symbol &s);
  bool checkOverload(const Cx &cx, Class &c, Tmpl &t, const Symbol &s);
  bool checkDefaulted(const Cx &cx, Fn &f);
  bool checkStaticMember(const Cx &cx, const Var &v);
  bool checkConstexpr(const Cx &cx, const Fn &f, const FunctionTree &t);
  bool checkSameResult(const Cx &cx, const Decl &old, const Decl &d);

public:
  static bool sameParams(QualType a, QualType b, bool skips_a = false, bool skips_b = false);
  // Looks for errors in the instance `c` and in those of its members that nothing names.
  bool checkInstance(Class &c);
};

// Templates.cpp: arguments and instances
struct Templates : Part {
  using Part::Part;
  Tmpl &templateOf(const Decl &d) { return const_cast<Tmpl &>(as<Tmpl>(d)); }
  const Env *bind(const Env *outer, uint32_t depth, std::span<const TemplateArg> args);
  const Env *open(const Env *outer, uint32_t depth);
  // Creates the template of a declaration in an Env. It is not typed yet.
  Tmpl &templateFor(const Cx &cx, TemplateTree &tree, const Env *env, DeclScope *scope);
  // Computes the parameters, the arguments of a partial specialization and the signature of a function. Called by
  // Declarations::typed().
  bool typed(Tmpl &t);
  // __make_integer_seq and its like.
  void addBuiltinTemplates();
  // Returns the depth of the template parameter list.
  static uint32_t depthOf(const Tmpl &t) { return t.tree ? t.tree->depth : 0; }
  // Sets `out` to the context for trees of the template with the arguments in `env`. False if instantiations are nested
  // too deeply.
  bool enter(const Cx &cx, const Tmpl &t, const Env *env, Cx &out);
  // Like enter(), but the template parameters are open. The function parameters are available, as constraints can name
  // them.
  bool enterPattern(const Tmpl &t, BodyState &state, Errors &errors, Cx &out);
  // Returns the declaration of the template that is a definition, or null.
  TemplateTree *definitionOf(const Tmpl &t);
  static Class *classAround(const DeclScope *s);
  // Returns the instantiation depth of the instance that `s` is in.
  static uint32_t depthIn(const DeclScope *s);
  // Returns the template parameters as arguments. A pack becomes an expansion.
  ArgList ownArgs(const Tmpl &t);
  // Returns the function of a template. Appends the template parameters to `params`, and numbers them accordingly. Null
  // after an error.
  Fn *flatFunction(const Cx &cx, Tmpl &t, std::vector<TemplateParam> &params, std::span<const TemplateArg> known = {});
  // Returns the parameter `param` in the declaration of the template that has its default argument, or null.
  static const TemplateParamTree *defaultOf(const Tmpl &t, size_t param);
  bool hasDefault(const Tmpl &t, size_t param);

  // The elements of the packs in a pattern. is_open: some pack is open, so the number of elements is unknown.
  struct PackShape {
    bool is_open = false, has_known = false;
    // For each element, whether it is itself an expansion.
    std::vector<bool> expansions = {};
  };
  // Sets `s` for the packs in a pattern. False after an error: there is no pack, or packs have different lengths.
  bool shapeOf(const Cx &cx, const ArgTree &pattern, PackShape &s, SourceLoc loc);
  // Sets `a` to the argument for a template parameter, for a pack to the element that `cx` selects. False if there is
  // none.
  bool argOfParam(const Cx &cx, const Symbol &s, TemplateArg &a);
  // Returns a template parameter as a dependent argument. `level`: the number of open lists around its list.
  TemplateArg dependentArg(const TemplateParam &p, unsigned level, unsigned index);
  // Returns the open parameters that `args` are the arguments for. `outer`: the Env around their list.
  std::span<const TemplateArg> openArgs(std::span<const TemplateArg> args, const Env *outer);
  // Returns `env` with the instances around it replaced by their open classes, so that C<N> and C<M> stay different in
  // A<0, 0>.
  const Env *inPattern(const Env *env);
  // Returns the template for a dependent name, T::template U.
  Tmpl &dependentTemplate(QualType name);
  TemplateArg packOf(std::span<const TemplateArg> elements);
  Decl *declarationOf(Identifier *name, const TemplateArg &a);

  // Sets `a` to an argument with the value of an expression.
  bool valueArg(const Cx &cx, NodeId e, const TemplateParam *p, TemplateArg &a, SourceLoc loc);
  // Appends the arguments as they are written, with packs expanded. `t`: the template that they are for, or null if it
  // is unknown.
  bool argsOf(const Cx &cx, std::span<const ArgTree> args, ArgList &out, Tmpl *t = nullptr);
  // Adds the default arguments of a template template parameter. If `t` is a parameter, converts the arguments to the
  // types of its parameters, and makes those for its pack one.
  bool completeForParam(const Cx &cx, const Symbol &param, const Tmpl &t, ArgList &args);
  bool convertArgument(const Cx &cx, const TemplateParam &p, QualType type, TemplateArg &a);
  bool isStructural(QualType type);
  // Checks that a template parameter can have the type.
  bool checkValueParam(const Cx &cx, QualType type, SourceLoc loc);
  // Converts the arguments to the types of the parameters and adds default arguments. A pack becomes one argument.
  // `num` stops behind the first parameters, as computing a default argument of a later one can be an error.
  bool complete(const Cx &cx, Tmpl &t, std::span<const TemplateArg> given, ArgList &out, SourceLoc loc,
                size_t num = SIZE_MAX);
  // Returns a class, the type that an alias template gives, or a dependent type. Null after an error.
  QualType typeOf(const Cx &cx, Tmpl &t, std::span<const TemplateArg> given, SourceLoc loc);
  Class *classOf(const Cx &outer, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc);
  Class &openClass(Tmpl &t);
  Fn *functionOf(const Cx &cx, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc);
  // Makes the instance for the arguments of `env`. Null if the declaration makes no sense with them.
  Fn *makeFunction(const Cx &cx, Tmpl &t, const Env *env);
  // Returns the function for arguments that can depend on the parameters of another template, to compare the two
  // templates. It is not added to Tmpl::instances. Null if there is none.
  Fn *patternWith(Tmpl &t, std::span<const TemplateArg> args);
  Var *variableOf(const Cx &cx, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc);
  bool isSatisfied(const Cx &cx, Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc);
  NodeId valueOf(const Cx &cx, const TemplateArg &a, SourceLoc loc);
  bool checkOuterParams(const Cx &cx, TemplateParamTrees params);
  // Sets `a` to the value of `e`, which has the type or is converted to it. False if it cannot be a template argument.
  bool argumentOf(const Cx &cx, NodeId e, QualType type, TemplateArg &a);
  // The maximum nesting depth of instantiations.
  static constexpr uint32_t max_depth = 1024;
  bool failDepth(Errors &errors, SourceLoc loc);
  // Called before the type of a member of an instance is computed, as it can need the same member of another instance.
  bool checkDepth(const Cx &cx, SourceLoc loc);
  // Returns the primary template or the partial specialization that an instance uses, and sets its arguments. Null
  // after an error.
  Tmpl *choosePattern(Tmpl &t, std::span<const TemplateArg> args, uint32_t depth,
                      ArgList &pattern_args, SourceLoc loc, const Record *self = nullptr);
  // Sets the tree and Env of an instance to those of the chosen definition, unless that has been done. False after an
  // error.
  bool chooseDefinition(Class &c);
  // Creates a class from the primary template with the arguments in `env`, even if there is a specialization for them.
  // Used for the constructors in class template argument deduction.
  Class &patternClass(Tmpl &t, const Env *env, QualType type);
  QualType initializerListOf(const Cx &cx, QualType element, SourceLoc loc);

  // For a declaration with a qualified name in a class: sets `env` and `scope` to those of the class. False after an
  // error.
  bool enterOwner(const Cx &cx, const FunctionTree &f, const Env *&env, DeclScope *&scope);
  bool explicitArgs(const Cx &cx, std::span<Decl *const> found, std::span<const ArgTree> trees,
                    ArgList &out);
  bool expandArgs(const Cx &cx, Tmpl &t, std::span<const TemplateArg> &args, ArgList &own);
  Decl *declareSpecialization(const Cx &cx, TemplateTree &tree, DeclScope *scope);
  // Declares an explicit specialization of a member template of an instance.
  void specializeMember(const Cx &cx, TemplateTree &tree);
  // Returns the visibility that an attribute of the declaration gives, or 0.
  uint8_t visibilityIn(const Cx &cx, const DeclTree &d);
  // `is_explicit`: the attributes are those of an explicit instantiation or specialization.
  void setVisibility(Class &c, const Attributes &attrs, bool is_explicit);
  bool instantiate(const Cx &cx, InstantiationTree &tree);
  bool checkAgain(const Cx &cx, const Instance *i, const std::string &name, bool is_extern, SourceLoc loc);
  // The declaration of a function that has the body, or null, and the Env of the declaration.
  struct Definition {
    FunctionTree *tree = nullptr;
    const Env *env = nullptr;
  };
  Definition definitionOf(const Fn &f);
  // `visibility`: that of its attribute, or 0.
  void noteExplicitInstantiation(Entity &e, bool is_extern, uint8_t visibility = 0);
  static bool defines(const VariableTree &t, const Var &v);
  bool checkInstantiated();
  // Marks the function or variable as defined in another file if "extern template" names a class around it.
  void noteOtherFile(Entity &e);
  bool instantiateMembers(Class &c);
  // Creates the constructor template that `c` inherits from a base with a using-declaration.
  Tmpl &inheritTemplate(Class &c, Tmpl &from);
  void setTree(Class &c, ClassTree &tree, const Env *env);
  void addPartials(Tmpl &t);
  void addPartial(Tmpl &t, TemplateTree &tree);
  // Replaces the tree of a template that only friend declarations have declared so far by `tree`.
  void replaceTree(Tmpl &t, TemplateTree &tree);
  // For the parser: the partial specialization of the class template with these parameters and arguments, its
  // definition if there is one, or null.
  TemplateTree *findPartial(Symbol &primary, Class *in, TemplateParamTrees params, ExprTree *requires_clause,
                            std::span<const ArgTree> args);

  // Constraints.cpp
  // Returns the value of a constraint, or null after an error.
  std::optional<bool> holds(const Cx &cx, const ExprTree &e);
  // `self`: the class that a partial specialization is for.
  bool satisfiesParams(const Cx &cx, Tmpl &t, std::span<const TemplateArg> args, const Record *self = nullptr);
  // Calls `check` again, whose result was false, and returns notes that say why.
  template <class F> Notes whyUnsatisfied(F check);
  // Unit::reject() for a function whose constraints are not satisfied, as `check` has found.
  template <class F> void rejectUnsatisfied(bool is_ignored, F check);
  // The same for a static assertion: of its condition, only the concepts are looked at.
  void explainCondition(const Cx &cx, const ExprTree &e);
  // Whether the arguments satisfy the type-constraints of the parameters. `names_params`: checks those of "auto"
  // parameters that name function parameters, otherwise all others.
  bool satisfiesEach(const Cx &inner, const Tmpl &t, std::span<const TemplateArg> args, bool names_params);
  NodeId requires_(const Cx &cx, const RequiresTree &tree, SourceLoc loc);
  // `c` sees the parameters of a requires-expression. False after an error.
  bool enterRequires(const Cx &cx, const RequiresTree &tree, SourceLoc loc, Cx &c, std::vector<const Var *> &params);
  // Returns the type-constraint of a parameter, also for "C auto N", or null.
  static const NameTree *constraintOf(const TemplateParamTree &p);
  // Returns the trailing requires-clause of a function, or null.
  static const ExprTree *clauseOf(const Function &f);
  // Returns the concept that a type-constraint names, and appends its arguments to `args`. `allows_invalid`: an
  // argument with an error becomes TemplateArg::Invalid.
  Tmpl *conceptOf(const Cx &cx, const NameTree &name, ArgList &args, bool allows_invalid = false);
  Tmpl *conceptOf(const Cx &cx, const NameTree &name);
  // Whether two constraints are equivalent. Null stands for no constraint.
  bool isSameConstraint(const Cx &a_cx, const ExprTree *a, const Cx &b_cx, const ExprTree *b);
  static bool haveSameClauses(const Unit &u, const FunctionTree &a, const FunctionTree &b);
  bool isSameNoexcept(const Cx &a_cx, const FunctionTree &a, const Cx &b_cx, const FunctionTree &b);
  static bool isSameParam(const TemplateParam &a, const TemplateParam &b);
  // void_t<T> => void. typeOf() keeps such an alias because its arguments have to exist. Null for null.
  static QualType targetOfAlias(QualType t);
  // Like isSameParam, but the type-constraints may differ, also those in a template template parameter.
  static bool isEquivalentParam(const TemplateParam &a, const TemplateParam &b);
  bool isSameParams(Tmpl &a, Tmpl &b);
  static DepthMask maskOfConstraints(const TemplateTree *tt, const FunctionTree &f);
  // Returns the message for lists that differ in the number or the kinds of parameters, or an empty string. `at`: the
  // first token of `later`; is set to the token that the message is about.
  std::string differenceOf(TemplateParamTrees old, TemplateParamTrees later, const Token *&at, bool is_inner = false);
  // Returns the message for the first difference between `later` and the template `s`, whose parameters have the same
  // kinds, or an empty string. `at`: is set to the token that the message is about. `env`: the Env of `later` if it is
  // a friend.
  std::string differenceOf(Symbol &s, TemplateTree &later, const Token *&at, const Env *env = nullptr);
  static bool hasConstraints(const TemplateTree &t);
  // Checks the declaration of a member template of an instance, which the arguments of the instance can make invalid.
  bool checkMember(Tmpl &t);

  QualType typeOfValueParam(const Cx &cx, const Tmpl &t, size_t param, std::span<const TemplateArg> args,
                            int32_t element = -1, bool is_empty = false);
  // Whether a template with a parameter pack is the argument for a template template parameter without one, e.g.
  // template <class...> class for template <class> class. As in clang, a match that needs this is worse.
  static bool usesPackForOne(std::span<const TemplateParam> params, std::span<const TemplateArg> args);
  // Returns a class template with the parameters of `p`, a template template parameter of `t`.
  Tmpl &templateLike(const TemplateParam &p, const Tmpl &t);
  // Whether the template `a` can be the argument for the parameter `p` of `t`.
  bool checkTemplateArgument(const Cx &cx, const Tmpl &t, const TemplateParam &p, Tmpl &a, SourceLoc loc);

private:
  bool addParams(const Cx &cx, TemplateParamTrees trees, Env &own, unsigned level, unsigned first,
                 std::vector<TemplateParam> &out);
  Tmpl &paramTemplate(uint64_t index, Identifier *name);
  bool argOf(const Cx &cx, const ArgTree &tree, const TemplateParam *p, TemplateArg &a);
  bool valueArg(const Cx &cx, const ExprTree &tree, const TemplateParam *p, TemplateArg &a);
  bool objectArgument(const Cx &cx, NodeId e, TemplateArg &a);
  bool defaultArg(const Cx &cx, const Tmpl &t, size_t param, QualType type, std::span<const TemplateArg> before,
                  TemplateArg &a);
  QualType typeOfBuiltinTemplate(const Cx &cx, const Tmpl &t, std::span<const TemplateArg> args, SourceLoc loc);
  // Returns the type that std::common_type has for the types, or null. `base`: std::common_type_t, for which there are
  // specializations.
  QualType commonType(const Cx &cx, Tmpl &base, std::span<const TemplateArg> types, SourceLoc loc);
  Instance *createInstance(const Cx &cx, const Tmpl *from, std::span<const TemplateArg> args);
  // `outer`: the context that needs the instance.
  Fn *declareInstance(const Cx &cx, Tmpl &t, const Env *env, const Cx &outer);
  Fn *findSpecialized(const Cx &cx, const NameTree *name, Symbol *primary, Fn &wanted, SourceLoc loc);
};

// Deduction.cpp
struct Deductions : Part {
  using Part::Part;
  // CWG1391: an argument that does not fit a parameter without template parameters comes before errors in the others.
  // `needs_class`: set instead of trying the conversions of classes.
  bool fitsPlainParams(const Cx &cx, const Function &f, std::span<const NodeId> args, bool *needs_class = nullptr);
  Fn *call(const Cx &cx, Tmpl &t, std::span<const TemplateArg> explicit_args, NodeId object,
           std::span<const NodeId> args);
  Fn *fromType(const Cx &cx, Tmpl &t, std::span<const TemplateArg> explicit_args, QualType type,
               bool is_declaration = false);
  Fn *conversion(const Cx &cx, Tmpl &t, NodeId object, QualType type);
  Fn *specialize(const Cx &cx, Tmpl &t, std::span<const TemplateArg> explicit_args);
  // `depth`: that of the instance. `self`: the class, which can be a friend of one in its arguments.
  bool pattern(Tmpl &partial, std::span<const TemplateArg> args, ArgList &out, uint32_t depth = 0,
               const Record *self = nullptr);
  // Returns the parameter types of `f` that partial ordering compares with those of `g`. `num_args`: the number of
  // arguments of the call, including the object.
  // `is_address`: without a call, an explicit object parameter counts also in the comparison with a static function.
  std::vector<QualType> comparedParams(const Function &f, const Function &g, size_t num_args = ~size_t(0),
                                       bool is_address = false);
  bool isMoreSpecialized(Tmpl &a, Tmpl &b, bool is_reversed = false, size_t num_args = ~size_t(0));
  bool isMoreSpecializedPattern(Tmpl &a, Tmpl &b);
  bool isMoreSpecializedThanPrimary(Tmpl &primary, Tmpl &partial);
  bool checkValues(Tmpl &primary, Tmpl &partial);
  bool checkPartial(Tmpl &primary, Tmpl &partial);
  // Return 1 if `a` is more constrained than `b`, -1 if `b` is more constrained than `a`, otherwise 0. `class_a`,
  // `class_b`: templates whose constraints count as well, or null.
  int compareConstraints(const Function &a, const Function &b, Template *class_a = nullptr,
                         Template *class_b = nullptr);
  int compareTemplateConstraints(Tmpl &a, Tmpl &b);
  // Whether the template template parameter is at least as constrained as its argument `given`. `own`: the Env of the
  // parameter's own list.
  bool isAtLeastAsConstrained(const TemplateParamTree &parameter, const Env *own, Tmpl &given);
  bool satisfiesConstraints(const Function &f);
  QualType deduceClass(const Cx &cx, Tmpl &t, std::span<const NodeId> args, bool is_list, InitKind kind, SourceLoc loc);
  // Structured bindings: how many elements std::tuple_size gives the type, or -1 if it is no tuple. Null after an
  // error.
  std::optional<int64_t> tupleSize(const Cx &cx, QualType type, SourceLoc loc);
  // Returns the value that get<index> gives, and sets `element` to its type. Bad after an error.
  NodeId tupleElement(const Cx &cx, const Var &object, uint64_t index, QualType &element, SourceLoc loc);

private:
  void addGuides(const Cx &cx, Tmpl &t);
};

// Encoding.cpp: expressions that depend on parameters, in types and names
struct Encoding : Part {
  using Part::Part;
  // Returns a dependent argument for an expression. Equivalent expressions give the same argument.
  TemplateArg of(const Cx &cx, const ExprTree &e);
  // decltype(e), __remove_cv(T) and the like.
  QualType typeOf(const Cx &cx, const TypeTree &t);
  // Returns an argument for an expression that has no encoding. It is different for each place in the source and each
  // set of template arguments.
  TemplateArg unknown(const Cx &cx, const Extent &extent, DepthMask mask);
  void constraintsOf(const Entity &e);
  void encodeConstraints(Fn &f, Tmpl *t);
  // The declaration of a function in which the parameters of all templates around it are open.
  struct OpenFunction {
    // Null after an error.
    Fn *function = nullptr;
    // The template that the function is the pattern of, or null.
    Tmpl *tmpl = nullptr;
    // The class that the function is a member or a friend of, or null.
    Class *around = nullptr;
    bool is_friend = false;
  };
  // `t`: the template that `f` is the function of, or null.
  OpenFunction openOf(Fn &f, Tmpl *t);

private:
  // Returns the class for `c` in which the parameters of all templates around it are open. Null if there are none.
  Class *openOf(Class &c);
  Class *openClosure(const Class &c);
  const Env *openOf(const Env *env);
};

// Expressions.cpp, Primary.cpp: from trees to nodes
struct Expressions : Part {
  using Part::Part;
  // Whether the value or type depends on parameters that the Env leaves open.
  static bool isDependent(const Cx &cx, DepthMask mask) { return ((cx.env ? cx.env->open : 0) | HasError) & mask; }
  // Returns the node for an expression, or Bad after an error. The name of a function gives an OverloadSet, a list in
  // braces a BracedList.
  NodeId check(const Cx &cx, const ExprTree &e);
  // Checks those operands of a dependent expression that are not dependent. False after an error.
  bool checkOperands(const Cx &cx, const ExprTree &e);
  // Checks each expression of a list and appends it to `out`. An expansion gives one node for each element.
  bool checkList(const Cx &cx, std::span<ExprTree *const> list, SmallVector<NodeId> &out);
  // Calls `fn` with a Cx for each element of the packs in the tree, until it returns false. False after an error.
  template <class Tree, class F> bool expand(const Cx &cx, const Tree &t, F fn, bool from_last = false);
  // Evaluates an integer constant expression. False after an error.
  bool constant(const Cx &cx, const ExprTree &e, __int128 &value, const char *what, bool may_fold = false);
  std::optional<bool> condition(const Cx &cx, const ExprTree &e, const char *what, bool is_converted = false);
  std::optional<bool> noexceptValue(const Cx &cx, const ExprTree &e);
  std::optional<bool> explicitValue(const Cx &cx, const ExprTree &e);
  // Whether `e` can be a converted constant of type bool.
  bool checkConvertedBool(const Cx &cx, NodeId e, SourceLoc loc, const char *what);
  // Changes `cx` to the context for the element pack...[index]. False after an error.
  bool enterElement(Cx &cx, const NameTree &pack, const ExprTree &index, SourceLoc loc);
  // Returns the type of an expression, or null after an error.
  QualType typeOf(const Cx &cx, const ExprTree &e, bool as_decltype);
  // Returns the value of an object of the type from its initializer, or None if it stays uninitialized. Completes
  // `type` if it has "auto", a class template without arguments, or an array without a bound. `declared`: as for
  // Initialization::deduceAuto().
  NodeId initializer(const Cx &cx, QualType &type, InitStyle style, std::span<ExprTree *const> init, SourceLoc loc,
                     const TypeTree *declared = nullptr);

  // CExpressions.cpp
  // Returns `e` preceded by the assignments to the array sizes that its types need: BodyState::pending_sizes from the
  // index `first` on, which are removed.
  NodeId withSizes(const Cx &cx, NodeId e, size_t first);

  // Primary.cpp
  // Returns the suffix of a number that a literal operator can have.
  static std::string_view suffixOf(std::string_view number);
  // Sets `out` to the characters of a string literal.
  bool text(const Cx &cx, const ExprTree &e, std::string &out);

private:
  static ArgTree patternOf(const ExprTree &e) { return {.value = const_cast<ExprTree *>(&e)}; }
  static ArgTree patternOf(const TypeTree &t) { return {.type = const_cast<TypeTree *>(&t)}; }
  static ArgTree patternOf(const NameTree &n) { return {.tmpl = const_cast<NameTree *>(&n)}; }
  NodeId combine(const Cx &cx, Tok op, NodeId a, NodeId b, SourceLoc loc);
  NodeId binary(const Cx &cx, const ExprTree &e);
  NodeId fold(const Cx &cx, const ExprTree &e, SourceLoc loc);
  NodeId query(const Cx &cx, const ExprTree &e, SourceLoc loc);
  // The type of the operand `e` of sizeof or typeof, which gave `n` and is variable. If the operand does something, it
  // is checked again and evaluated with the sizes that are pending. Null after an error.
  QualType evaluateOperand(const Cx &cx, const ExprTree &e, NodeId n, const BodyState::Mark &start);
  NodeId allocation(const Cx &cx, const Allocation &a, SourceLoc loc);
  NodeId trait(const Cx &cx, const ExprTree &e, SourceLoc loc);
  NodeId generic(const Cx &cx, const ExprTree &e, SourceLoc loc);

  // CExpressions.cpp
  NodeId checkInC(const Cx &cx, const ExprTree &e, SourceLoc loc);
  NodeId nameInC(const Cx &cx, NameTree &n, SourceLoc loc, bool is_callee);
  NodeId increment(const Cx &cx, Tok op, NodeId e, SourceLoc loc, bool is_postfix);
  NodeId combineInC(const Cx &cx, Tok op, NodeId a, NodeId b, SourceLoc loc);
  NodeId offsetInC(const Cx &cx, const ExprTree &e, QualType &type, SourceLoc loc);
  // Returns the value of an initializer, and gives an array type without a bound its size. `is_exact`: the initializer
  // is that of a constexpr variable.
  NodeId initializerInC(const Cx &cx, QualType &type, const ExprTree &e, SourceLoc loc, bool is_exact);
  NodeId compoundLiteral(const Cx &cx, const ExprTree &e, SourceLoc loc);

  // Primary.cpp
  NodeId number(const Cx &cx, const ExprTree &e, SourceLoc loc);
  NodeId character(const Cx &cx, const ExprTree &e, SourceLoc loc);
  bool decode(const Cx &cx, const ExprTree &e, TextLiteral &literal);
  NodeId string(const Cx &cx, const ExprTree &e, SourceLoc loc);
  // The operators for the suffix, which ExprTree::name names. False after an error.
  bool literalOperators(const Cx &cx, const ExprTree &e, SmallVector<Decl *> &found);
  NodeId literalOperator(const Cx &cx, const ExprTree &e, std::string_view suffix, std::span<const NodeId> args,
                         SourceLoc loc);
  NodeId literalOperatorOfNumber(const Cx &cx, const ExprTree &e, const std::string &source, SourceLoc loc);
  NodeId functionName(const Cx &cx, const ExprTree &e, SourceLoc loc);
  NodeId offsetOf(const Cx &cx, const ExprTree &e, SourceLoc loc);
  bool offsetIn(const Cx &cx, NodeId object, int64_t &offset);
  NodeId argumentOfVAList(const Cx &cx, const ExprTree &e, SourceLoc loc);
  NodeId builtinCast(const Cx &cx, const ExprTree &e, SourceLoc loc);
};

// Statements.cpp
struct Statements : Part {
  using Part::Part;
  NodeId check(const Cx &cx, const StmtTree &s);
  // Returns the node for everything that the function does, which is also Body::root. `cx`: the context of the
  // definition, with an empty body.
  NodeId functionBody(const Cx &cx, Fn &f, const FunctionTree &tree);
  // A type in throw(X), and its location.
  struct Thrown {
    QualType type;
    SourceLoc loc;
  };
  bool addThrown(const Cx &cx, const FunctionTypeTree &type, std::vector<Thrown> &out);
  // Lets only the exceptions of throw(X) leave the body.
  bool limitExceptions(const Cx &cx, const FunctionTypeTree &type);
  // Returns the node for "return e;". `e`: None without a value.
  NodeId returnValue(const Cx &cx, NodeId e, SourceLoc loc);
  // ({ ... })
  NodeId statementExpression(const Cx &cx, const StmtTree &block, SourceLoc loc);
  bool staticAssert(const Cx &cx, const StaticAssertTree &t);
  void loopHints(const Cx &cx, const StmtTree &s);
  // &&name
  NodeId labelAddress(const Cx &cx, Identifier *name, SourceLoc loc);
  // The value of a condition that declares structured bindings, which is that of the bound object.
  struct Decision {
    const StmtTree &statement;
    bool is_switch;
    NodeId value = NodeId::None;
  };
  // auto [a, b] = x; `value`: what is bound, or None for the initializer of the tree. `out`: the statements of the
  // block, or null for one of the namespace `scope`.
  bool bind(const Cx &cx, const BindingTree &t, NodeId value, SmallVector<NodeId> *out, DeclScope *scope = nullptr,
            Decision *decision = nullptr);
  // The parts of a type that structured bindings name.
  struct BoundParts {
    uint64_t count = 0;
    bool is_tuple = false;
    // For a class that is no tuple: the fields, and the class or base that has them.
    const Record *owner = nullptr;
    std::vector<const Field *> fields = {};
  };
  // Returns the parts of a type, or null after an error.
  std::optional<BoundParts> partsOf(const Cx &cx, QualType type, SourceLoc loc);
  // Whether the fields have names and are accessible; otherwise an error.
  bool mayBind(const Cx &cx, QualType type, const BoundParts &parts, SourceLoc loc);
  bool bindObject(const Cx &cx, const BindingTree &t, NodeId value, SmallVector<NodeId> *out, DeclScope *scope,
                  Decision *decision);
  // A variable of a structured binding declaration and its initializer.
  struct Step {
    Var *variable;
    NodeId init;
  };
  bool decide(const Cx &cx, const Var &object, Decision &d, SmallVector<NodeId> &out,
              SmallVector<Step> *steps = nullptr);
  // Sets the entity of a symbol, in the Frame of the current function or, if that does not have the symbol, in the
  // symbol itself.
  void setEntity(const Cx &cx, Symbol &s, Decl *d);
  Decl *declareLocal(const Cx &cx, DeclTree &t);

  NodeId declareNode(const Cx &cx, Variable *v, NodeId init, SourceLoc loc);
  // `constant_name`: it is static constexpr, and has this name in the object file.
  Var *declareHidden(const Cx &cx, QualType type, NodeId value, SourceLoc loc, SmallVector<NodeId> &out,
                     const char *constant_name = nullptr);

private:
  // Makes the names of the parameters stand for `params`.
  void nameParameters(const Cx &cx, const Fn &f, const FunctionTree &tree, std::span<Variable *const> params);
  void protect(BodyState &s, bool has_exit = false);
  bool checkJumps(const Cx &cx, bool has_error);
  // The attribute musttail: `n` returns what `s` has as the value, which was `e` before its conversion.
  NodeId tailCall(const Cx &cx, const StmtTree &s, NodeId e, NodeId n, SourceLoc loc);
  bool checkTailCall(const Cx &cx, const Node &call, SourceLoc loc);
  // Checks the labels of a function and the jumps to them. Called after the body has been analyzed.
  bool checkLabels(const Cx &cx, const StmtTree &body, bool has_error);
  void flushSizes(const Cx &cx, SmallVector<NodeId> &out);
  Label *labelNamed(const Cx &cx, Identifier *name, SourceLoc loc, bool is_use = true);
  void addJump(const Cx &cx, Label &label, SourceLoc loc, bool is_asm = false);
  NodeId labelled(const Cx &cx, NodeId s, uint32_t first_label);
  NodeId lastValue(const Cx &cx, const ExprTree &tree);
  NodeId blockItems(const Cx &cx, const StmtTree &b, uint32_t scope, NodeId *value);
  // Adds the statement, or what it declares.
  bool item(const Cx &cx, const StmtTree &s, SmallVector<NodeId> &out);
  // Analyzes a statement that is the body of another one.
  NodeId controlled(const Cx &cx, const StmtTree &s);
  template <class F> NodeId scoped(const Cx &cx, SourceLoc loc, F fn);
  bool initStatement(const Cx &cx, const StmtTree *s, SmallVector<NodeId> &out);
  NodeId condition(const Cx &cx, const StmtTree &s, bool is_switch, SmallVector<NodeId> &out);
  NodeId conditionOf(const Cx &cx, NodeId e, bool is_switch);
  NodeId loopCondition(const Cx &cx, const ExprTree &tree);
  NodeId ifStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);
  bool discarded(const Cx &cx, const StmtTree &s);
  template <class F> bool unused(const Cx &cx, SourceLoc loc, F read);
  NodeId switchStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);
  bool checkCases(const Cx &cx);
  NodeId caseValue(const Cx &cx, const ExprTree &e);
  NodeId caseStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);
  NodeId labelledPart(const Cx &cx, const StmtTree &s, SourceLoc loc);
  NodeId loopBody(const Cx &cx, SmallVector<NodeId> &declarations, NodeId c, NodeId step, const StmtTree &body,
                  uint32_t scope, SourceLoc loc);
  NodeId whileStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);
  NodeId forStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);
  NodeId rangeFor(const Cx &cx, const StmtTree &s, SourceLoc loc);
  bool openLoop(const Cx &cx, const StmtTree &s);
  bool loopVariable(const Cx &cx, DeclTree &d, NodeId value, SmallVector<NodeId> &out);
  // Whether the class has members with these names.
  bool hasMembers(const Cx &cx, QualType type, std::string_view first, std::string_view second, SourceLoc loc);
  // Returns the begin and end expressions of a range. One of them is Bad after an error.
  std::pair<NodeId, NodeId> rangeEnds(const Cx &cx, const Var &range, SourceLoc loc);
  bool isIterable(const Cx &cx, NodeId range, SourceLoc loc);
  // Sets `size` to the number of steps from begin to end, which has to be a constant. False after an error.
  bool rangeSize(const Cx &cx, const Var &range, size_t &size, SourceLoc loc);
  // The elements for each of which an expansion statement has a copy of its body: `values`, `parts`, or begin + i.
  struct Elements {
    size_t size = 0;
    bool is_open = false;
    // The declaration of the loop variable with its initializer, and Cx::pack_index for that.
    std::vector<std::pair<DeclTree *, int32_t>> values = {};
    std::span<Decl *const> parts = {};
    // Whether the range is an lvalue, so that the parts are, too.
    bool is_lvalue = false;
    const Var *begin = nullptr;
    // The loop variable is constexpr, so the object that its value is taken from has to be constexpr, too.
    bool is_constexpr = false;
  };
  bool listElements(const Cx &cx, const StmtTree &s, Elements &elements);
  bool rangeElements(const Cx &cx, const StmtTree &s, Elements &elements, SmallVector<NodeId> &out);
  NodeId elementValue(const Cx &cx, const Elements &elements, size_t i, SourceLoc loc, SmallVector<NodeId> &out);
  NodeId expansion(const Cx &cx, const StmtTree &s, SourceLoc loc);
  NodeId rangeEnd(const Cx &cx, const Var &range, std::string_view name, bool is_member, SourceLoc loc);
  NodeId tryStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);
  NodeId handlers(const Cx &cx, const StmtTree &s, NodeId tried, bool is_structor, SourceLoc loc);
  NodeId asmStatement(const Cx &cx, const AsmStmtTree &a, SourceLoc loc);
  bool asmOperands(const Cx &cx, std::span<const AsmOperandTree> trees, bool is_output, std::vector<AsmOperand> &out);
  NodeId gotoStatement(const Cx &cx, const StmtTree &s, SourceLoc loc);

  bool declarations(const Cx &cx, std::span<DeclTree *const> decls, SmallVector<NodeId> &out);
  Var *declareVariable(const Cx &cx, VariableTree &t);
  Var *createInBlock(const Cx &cx, const Specifiers &spec, QualType type, Identifier *name, SourceLoc loc);
  // `value`: that of an element of a range, or None for the initializer of the tree.
  bool initializeVariable(const Cx &cx, Var &v, const VariableTree &t, NodeId value, SmallVector<NodeId> &out);
  void setOpen(const Cx &cx, std::span<Symbol *const> names, SourceLoc loc);
  bool anonymousUnion(const Cx &cx, VariableTree &t, SmallVector<NodeId> &out);
  Var *createBinding(const Cx &cx, const BindingTree &t, QualType type, Identifier *name, SourceLoc loc, bool is_block,
                     DeclScope *scope);
  bool initializeBinding(const Cx &cx, const BindingTree &t, Var &v, NodeId value, SmallVector<NodeId> *out);
  // Declares a pack, whose elements are still to be set.
  std::span<Decl *> createPack(const Cx &cx, Symbol &s, size_t count, SourceLoc loc);
  // Declares local variables in this order. The temporaries of all initializers live until the last one is done
  // (CWG2867).
  bool declareTogether(const Cx &cx, std::span<const Step> steps, SmallVector<NodeId> &out);
  // `steps`: gets the variables of a tuple-like class for declareTogether(), or null to declare each by itself.
  bool bindParts(const Cx &cx, const BindingTree &t, Var &object, SmallVector<NodeId> *out, DeclScope *scope,
                 SmallVector<Step> *steps = nullptr);
};

// Coroutines.cpp: Body::coroutine is set in the body of a coroutine. Its promise is null if that depends on parameters
// of a template, or after an error: then co_await and co_yield are open.
struct Coroutines : Part {
  using Part::Part;
  // At the beginning of the body: copies the parameters and makes the promise. `loc`: the first co_await. False after
  // an error.
  bool begin(const Cx &cx, Fn &f, SourceLoc loc, std::vector<Variable *> &copies);
  // The statement with the body and what the promise does around it.
  NodeId finish(const Cx &cx, const Fn &f, NodeId body);
  // co_await and co_yield
  NodeId await(const Cx &cx, const ExprTree &tree, SourceLoc loc);
  NodeId coReturn(const Cx &cx, const ExprTree *value, SourceLoc loc);

private:
  bool checkContext(const Cx &cx, Tok word, SourceLoc loc);
  Var *createPromise(const Cx &cx, QualType type, SourceLoc loc);
  bool beginOutline(const Cx &cx, SourceLoc loc);
  NodeId suspendAround(const Cx &cx, NodeId call, SourceLoc loc);
  bool hasMember(const Cx &cx, QualType type, std::string_view name, SourceLoc loc);
  NodeId callPromise(const Cx &cx, std::string_view name, std::span<const NodeId> args, SourceLoc loc);
  NodeId handle(const Cx &cx, SourceLoc loc);
  NodeId suspend(const Cx &cx, QualType awaiter, NodeId object, SourceLoc loc);
  NodeId awaitObject(const Cx &cx, NodeId e, const NameTree *operators, SourceLoc loc);
  NodeId returnToPromise(const Cx &cx, NodeId e, SourceLoc loc);
  QualType promiseType(const Cx &cx, const Fn &f, std::span<const QualType> params, SourceLoc loc);
  bool nameParams(const Cx &cx, const Fn &f, std::span<Variable *const> params, SmallVector<NodeId> &out,
                  SourceLoc loc);
  bool allocation(const Cx &cx, const Fn &f, SourceLoc loc);
  bool returnObject(const Cx &cx, const Fn &f, SourceLoc loc);
  bool canThrow(const Cx &cx, NodeId e);
};

// Lambdas.cpp
struct Lambdas : Part {
  using Part::Part;
  NodeId check(const Cx &cx, const LambdaTree &l, SourceLoc loc);
  // Creates the body of the conversion to a function pointer, or of the static invoker that the pointer points to.
  void synthesize(const Cx &cx, Fn &f, SmallVector<NodeId> &statements);
  // Returns the conversion of a generic lambda without captures to the function pointer type `to`, or null.
  Function *conversionOf(const Cx &cx, Class &r, QualType to);
  // Sets lambda_link of the operator(), the conversion to a function pointer and the static invoker.
  void link(Function &op, Function &conversion, Function &invoke);

private:
  Class *createClass(const Cx &cx, const LambdaTree &l, const Env *env, SourceLoc loc);
  bool capture(const Cx &cx, const Cx &own, const Cx &inside, const CaptureTree &c);
  bool captureNamed(const Cx &cx, const Cx &inside, const LambdaTree &l, SourceLoc loc);
  bool callsStatic(const Cx &cx, const ExprTree &call, const LambdaTree &l, SourceLoc loc);
  NodeId captureValue(const Cx &cx, const Capture &c, SourceLoc loc);
  bool captureValues(const Cx &cx, const Class &r, std::span<const NodeId> inits, SourceLoc loc,
                     SmallVector<NodeId> &values);
  NodeId objectOf(const Cx &cx, const Class &r, std::span<const NodeId> values, SourceLoc loc);
  void setNumber(Class &r);
};
} // namespace lamvil::front

// The parts of the unit.
#include "Front/Classes.h"
#include "Front/Initialization.h"
#include "Front/Nodes.h"
#include "Front/Operators.h"

namespace lamvil::front {
//===----------------------------------------------------------------------===//
// The unit
//===----------------------------------------------------------------------===//

class Unit {
public:
  const ParserOptions &options;
  Diagnostics &diags;
  Arena &arena;
  IdentifierTable &identifiers;
  Client &client;
  const OwnedVec<Token> &tokens;
  TypeTable types;
  TranslationUnit &unit;
  // The Errors that prints messages, unlike a quiet one.
  Errors loud;
  // Null unless the client wants references.
  std::unique_ptr<References> references;
  // The identifier of ParserOptions::cursor, or null.
  const Token *cursor = nullptr;
  bool has_completed = false;
  bool hasCursor(const Token *first, const Token *end) const { return cursor && cursor >= first && cursor < end; }
  // The record of the preprocessor that `references` reports from, or null if there is none.
  const PreprocessingRecord *preprocessing = nullptr;

  // The memory of trees, scopes and symbols. A trial parse that fails frees what it has allocated, but nothing before
  // `kept`: keepTrees() is called after something was read that has to stay.
  Arena trees;
  Arena::Mark kept = {};
  uint32_t num_kept = 0;
  void keepTrees() { kept = trees.mark(), ++num_kept; }
  // The number of trees read so far that entities can refer to after their declaration or body has been checked: trees
  // of classes, functions, static variables and lambdas. BodyReader keeps the trees of a body that has any.
  uint32_t num_lasting = 0;

  Scope global;
  DeclScope global_names;
  std::deque<Env> envs;
  // Completion: see Declarations::outlined().
  std::deque<Scratch> outline_bodies;
  std::deque<Overloads> overloads;
  // Templates, which cannot be in `arena` as they have destructors.
  std::deque<Tmpl> owned;
  std::unordered_multimap<const Decl *, const Record *> friend_owners;
  // Constructors that a class inherits through one more of its bases.
  std::unordered_multimap<const Function *, Function *> also_inherited;
  std::unordered_multimap<const Template *, Tmpl *> also_inherited_templates;
  // The copies that Classes::passingOn made of inherited constructors.
  std::unordered_multimap<const Function *, Function *> variadic_copies;
  // Maps a function or template to the friend declaration in an instance that defines it and has an Env of its own, if
  // another declaration was first.
  std::unordered_map<const Decl *, const Decl *> friend_definitions;
  // The templates that stand for template template parameters in signatures, by Template::index.
  std::unordered_map<uint64_t, Tmpl *> param_templates;
  DenseMap<std::pair<const Type *, const Identifier *>, Variable *> argument_objects;
  // The conditions of the attribute enable_if, as functions with the same parameters.
  std::unordered_map<const Function *, Fn *> enable_conditions;
  // For each function in `enable_conditions`, the declaration with the attribute, which has the parameters.
  std::unordered_map<const Function *, const FunctionTree *> condition_trees;
  DenseMap<std::pair<const Decl *, const Identifier *>, uint32_t> local_numbers;
  // The closure types of lambda-expressions by Cx::default_of and Cx::pack_index. All uses of a default argument have
  // the same, and so have all evaluations outside of templates and functions, for which `default_of` is null.
  DenseMap<std::pair<std::pair<const Decl *, const LambdaTree *>, int32_t>, Class *> closure_types;
  // Functions and variables of the file that only blocks declare, and builtin functions that a call has declared.
  std::unordered_map<const Identifier *, Entity *> block_externals;
  // Definitions of extern "C" functions: a declaration in another namespace is the same function.
  std::unordered_multimap<const Identifier *, Symbol *> c_definitions;
  // Members of namespaces that only declarations in blocks, or friend declarations in instances, have declared so far.
  std::unordered_multimap<const Identifier *, Decl *> unseen;
  // C: arrays with the last bounds that blocks gave them, which are not visible outside.
  std::unordered_map<const Var *, QualType> inner_types;
  // C23: pairs of structures that are being compared, to end the recursion for structures that refer to themselves.
  struct ComparedTags {
    const Class *a, *b;
    bool operator==(const ComparedTags &) const = default;
  };
  OwnedVec<ComparedTags> compared_tags;
  // Members whose types or values are being computed, and using-declarations that are being created. Detects a cycle,
  // and hides the members behind them, see Lookup::visibleOrder().
  struct MemberInProgress {
    const Class *parent;
    const Symbol *symbol;
    bool operator==(const MemberInProgress &) const = default;
  };
  OwnedVec<MemberInProgress> members_in_progress;
  // Declarations of headers that wait until a lookup finds the symbol.
  std::unordered_map<const Symbol *, std::vector<DeclTree *>> waiting;
  uint32_t num_unnamed = 0;
  QualType va_list_type;
  Function *operator_new[2] = {}, *operator_delete[2] = {};
  uint32_t num_orders = 0;
  // The order (see Symbol::order) of the function body, initializer or default argument that is being analyzed, which
  // can be long after it was parsed. at_reader: use num_orders, as the parser is reading a waiting declaration.
  // sees_all: all declarations count, as in instances.
  static constexpr uint32_t sees_all = ~0u, at_reader = ~0u - 1;
  uint32_t seen_order = sees_all;
  // Returns `seen_order` and Cx::order for an initializer or default argument of the declaration `t`, or sees_all if
  // the place of `t` is unknown. `sees_class`: the classes around `t` are complete there.
  uint32_t placeOf(const DeclTree &t, bool sees_class) const;
  // Whether `type`, a class or an array of a class, is still incomplete at seen_order, although the class has been
  // completed since. `has_bases`: compare with the opening brace, from which on the bases are known. Do not report an
  // error for this result: classes are sometimes completed earlier than in clang.
  bool endsLater(QualType type, bool has_bases = false) const {
    if (seen_order == sees_all)
      return false;
    while (type->isArray())
      type = type.element();
    if (!type->isRecord())
      return false;
    const auto &c = as<Class>(*type->record);
    const ClassTree *const t = c.tree ? c.tree->definition : nullptr;
    return t && !c.is_local &&
           (has_bases ? t->begin_order : t->end_order) > (seen_order == at_reader ? num_orders : seen_order);
  }
  // Names of member templates. In "x.name <", only these names can begin a list of template arguments.
  std::unordered_set<const Identifier *> member_templates;
  // The number of access checks for members that are not public. Types::of() does not cache a type that needed one, as
  // the result depends on the context.
  uint64_t num_access_checks = 0;
  // Names of class templates. A class derived from an instance has the name as a member, too: x.A<int>::f.
  std::unordered_set<const Identifier *> class_templates;
  // Names of functions that have to be emitted because of an attribute. A redeclaration of one does not wait.
  std::unordered_set<const Identifier *> emitted_names;
  // C: names of "extern inline" gnu_inline definitions that wait. A use before such a definition, in code that waited
  // too, does not cause it to be read, so finishC() does that.
  OwnedVec<Identifier *> inline_only_names;
  std::deque<Waiting> waiting_names;
  size_t num_read = 0;
  // Calls `fn` with a parser that sees what is declared up to `order`.
  template <class F> void withReader(uint32_t order, F fn);
  // The parsers for nested calls of withReader(), which are reused.
  std::vector<std::unique_ptr<Parser>> readers;
  // Bodies with an error. They are kept, as members of local classes are checked later and can name their variables.
  std::vector<std::unique_ptr<hir::Body>> failed_bodies;
  // Functions that got a body. The destructor of Unit frees the bodies that have not been freed before.
  OwnedVec<Function *> with_bodies;
  void setBody(Function &f, std::unique_ptr<hir::Body> body) {
    f.body = body.release();
    with_bodies.push(&f);
  }
  size_t num_readers = 0;
  // Maps a delegating constructor to its target constructor.
  std::unordered_map<const Function *, const Function *> delegates;
  // Maps an instance with explicit specializations of member enumerations to a scope with the enumerators that only the
  // specializations have.
  std::unordered_map<const Class *, Scope *> special_enums;
  Symbol *findEnumerator(const Class &c, const Identifier *id) const {
    const auto it = special_enums.empty() ? special_enums.end() : special_enums.find(&c);
    return it == special_enums.end() ? nullptr : it->second->find(id);
  }
  unsigned num_init_functions = 0, num_thread_initializers = 0;

  Lookup lookup{*this};
  Types type_trees{*this};
  Declarations decls{*this};
  Templates templates{*this};
  Deductions deduction{*this};
  Encoding encoding{*this};
  Expressions exprs{*this};
  Statements stmts{*this};
  Lambdas lambdas{*this};
  Coroutines coroutines{*this};
  Nodes nodes{*this};
  Builtins builtins{*this};
  Constants constants{*this};
  Overloading overloading{*this};
  Initialization init{*this};
  Operators operators{*this};
  Traits traits{*this};
  Classes classes{*this};
  Emission emission{*this};

  Unit(const ParserOptions &options, Diagnostics &diags, Arena &arena, IdentifierTable &identifiers,
       const OwnedVec<Token> &tokens, Client &client, TranslationUnit &unit);
  ~Unit();
  void run();
  // Whether an unused function, which can be one of a header, names a variable of a template with an initializer to
  // run. Then every compilation has to check the header: another one may not use the variable otherwise.
  bool initializes_for_unused = false;
  bool waitsAt(SourceLoc loc) const;
  // Parses a waiting declaration as if the parser was at its place in the source.
  void read(Waiting &w, uint32_t number);
  // The part of `trees` that the trees of a function body are in.
  struct BodyTrees {
    const FunctionTree *function = nullptr;
    Arena::Mark start = {}, end = {}, kept = {};
    uint32_t num_kept = 0, num_lasting = 0;
  };
  // Creates the symbol of a parameter that has none yet.
  void createSymbol(ParamTree &p);
  BodyTrees startBody(const FunctionTree &f) const { return {&f, trees.mark(), {}, kept, num_kept, num_lasting}; }
  // The trees of the last body that was read.
  BodyTrees last_body;
  // Reads a body that is needed before it is checked.
  void readBody(FunctionTree &f);
  // Reads a body for a check, and frees its trees after the check. The body of a template stays for the instances,
  // unless `is_pattern`: only the template itself is checked.
  class BodyReader {
    Unit &u;
    FunctionTree &f;
    const bool stays;
    // The body was skipped in the first reading and is read now.
    bool is_skipped = false;
    BodyTrees own;

  public:
    BodyReader(Unit &u, FunctionTree &f, bool is_pattern);
    ~BodyReader();
  };
  // Reads all members of a class, in order.
  void readMembers(ClassTree &c);
  // Adds the members that were read late to ClassTree::members.
  void joinMembers(ClassTree &c);
  // Reads the waiting definitions and specializations that may belong to `t`, and returns whether there were any. Must
  // not be called if only the name or the type is needed, as the definitions may need a class that is in progress.
  bool readDefinitions(const DeclTree *t);
  // Reports an error, unless the message contains the type of an expression with an earlier error.
  void error(SourceLoc loc, std::string message);
  // The class, function or variable whose definition is being analyzed.
  const Decl *analyzed = nullptr;
  // Notes that the code at `loc` needs an instance.
  void setRequest(Request &r, SourceLoc loc) {
    if (!r.is_final)
      r.loc = loc, r.by = analyzed;
  }
  // The lifetime of the analysis of a definition. A Request does not change after it began, so that following
  // Request::by ends.
  class Analysis {
    Unit &u;
    const Decl *const outer;

  public:
    Analysis(Unit &u, const Decl &d, Request &r) : u(u), outer(std::exchange(u.analyzed, &d)) {
      if (!std::exchange(r.is_final, true) && !r.loc)
        r.by = outer;
    }
    Analysis(const Analysis &) = delete;
    ~Analysis() { u.analyzed = outer; }
  };
  // How many notes of a kind an error has at most, as with clang.
  static constexpr size_t max_notes = 10;
  // Returns a note for each instance that `analyzed` is in, the innermost first.
  Notes instantiationNotes();
  // Why a function cannot be called. Only recorded while Overloading::explain() looks at it again after an error.
  struct Rejection {
    bool is_wanted = false;
    // Deduction has found no function, so that there is none which could be viable.
    bool is_ignored = false;
    bool has_wrong_count = false;
    // Templates::functionOf() may try once more what has failed before, as it does not remember why.
    bool may_retry = false;
    // How many candidates and conversions are being looked at, each for the one before. Only the outermost matters.
    unsigned depth = 0;
    std::string reason = {};
    // The notes behind the reason.
    Notes details = {};
    // The last error that was reported to a quiet Errors, if `keeps_error`.
    bool keeps_error = false;
    std::string error = {};
  };
  class Nesting {
    unsigned &depth;

  public:
    explicit Nesting(Unit &u) : depth(u.rejection.depth) { ++depth; }
    Nesting(const Nesting &) = delete;
    ~Nesting() { --depth; }
  };
  Rejection rejection;
  // Null, or where Templates::holds() writes why a constraint is not satisfied, see Templates::whyUnsatisfied().
  Notes *because = nullptr;
  void addBecause(SourceLoc loc, const std::string &reason) {
    if (because)
      because->push_back({loc, "because " + reason});
  }
  // The same for code that makes no sense, which the last error is about.
  void addInvalid(SourceLoc loc, const Token *base, const Extent &e) {
    if (because)
      addBecause(loc, "'" + textOf(base, e) + "' would be invalid" +
                          (rejection.error.empty() ? "" : ": " + rejection.error));
  }
  // Adds notes to the error that was just reported, unless that was left out as the consequence of another one.
  void addNotes(const Notes &notes) { diags.addNotes(notes); }
  // Records the first reason. `reason` is only called if it is wanted.
  template <class F> void reject(bool is_ignored, F reason) {
    if (rejection.is_wanted && rejection.depth == 1 && rejection.reason.empty())
      rejection.reason = reason(), rejection.is_ignored = is_ignored;
  }
  void unsupported(SourceLoc loc, std::string feature);
  // Names of entities that are not declared because of an error, and of functions and classes that are declared but
  // have an error.
  std::unordered_set<std::string_view> broken, broken_classes;
  void setBroken(const Identifier *name) {
    if (name)
      broken.insert(name->name);
  }
  bool isBroken(const Identifier *name) const { return name && broken.contains(name->name); }
  // See Errors::follow.
  bool isAnyBroken(Subjects about, bool is_lookup) const;
  // C: functions that are given to the client only if something uses them, in the order of the source.
  OwnedVec<Fn *> deferred;
  // C: `num_orders` where a definition was read, which sorts `deferred` and `unit.definitions` in the order of the
  // source. `is_reordered` says that one was appended behind one with a later place, as a header's declaration that was
  // read late is.
  DenseMap<const Entity *, uint32_t> definition_orders;
  uint32_t last_order = 0;
  bool is_reordered = false;
  void noteOrder() {
    is_reordered |= num_orders < last_order;
    last_order = std::max(last_order, num_orders);
  }
  // Appends `e` to `unit.definitions`.
  void addDefinition(Entity &e) {
    if (!options.lang.isCXX()) {
      definition_orders.try_emplace(&e, num_orders);
      noteOrder();
    }
    unit.definitions.push_back(&e);
  }
  // The lists that #pragma clang attribute made. The first one is empty.
  OwnedVec<AttributeTrees> pushed_attributes;
  // Names in #pragma weak. In C++, the pragma applies to later extern "C" declarations.
  OwnedVec<Identifier *> weak_names;
  // #pragma redefine_extname: names in the source, and the names of their symbols in the object file.
  struct NewName {
    Identifier *name;
    std::string_view asm_name;
  };
  OwnedVec<NewName> new_names;
  void redefineName(Entity &e);
  // Key functions that are defined "inline". They are emitted in source order, not in the order in which they were
  // read.
  OwnedVec<Fn *> key_functions;
  // Functions and variables with a body or an initializer that may be unused, and those that only these use. They are
  // checked at the end of the file.
  OwnedVec<Decl *> unchecked;
  // Functions that override another one where an operand of noexcept decides whether they may.
  struct Overrider {
    const Fn *function, *overridden;
  };
  OwnedVec<Overrider> overriders;
  // Declarations to check for errors at the end of the file even if nothing names them: waiting declarations, and
  // templates whose errors checkPattern() does not find. Declarations of system headers are not included.
  OwnedVec<DeclTree *> unnamed;
  // Definitions of functions in templates.
  OwnedVec<FunctionTree *> patterns;
  // Definitions of classes in templates.
  OwnedVec<ClassTree *> class_patterns;
  // Functions and variables with an explicit instantiation, which need a definition in the end.
  struct Instantiated {
    const Entity *entity;
    SourceLoc loc;
  };
  OwnedVec<Instantiated> instantiated;
  // Instances of templates that are not in system headers. If the program only names a member of an instance, the
  // instance is completed after the outermost declaration to find its errors, but not while a waiting declaration is
  // read.
  OwnedVec<Class *> instances;
  void completeInstances();
  // In C with debug information: the classes outside of functions that got a type, which finishC() completes.
  OwnedVec<Class *> described;
  // Lets the client look for more errors in a body, which may be unused.
  void checkUnused(Fn &f) {
    if (!hasErrors())
      client.check(f, *f.body);
  }
  // Whether instances that need each other have used most of the stack.
  const char *stack_begin = nullptr;
  size_t stack_size = 0;
  bool isStackLow() const {
    return size_t(stack_begin - static_cast<const char *>(__builtin_frame_address(0))) > stack_size;
  }
  // Whether there was an error, so that no code is generated.
  bool hasErrors() const { return diags.has_failed || diags.num_earlier || loud.is_silent; }
  // Passes the used functions and variables, and the functions that initialize variables, to the client. Called after
  // the whole file has been parsed.
  void finish();
  void finishC();
  // Checks that a used function or variable is defined if no other file can define it. False after an error that ends
  // the analysis.
  bool checkDefined(const Entity &e);
  // Uses the definition of an extern "C" function in another namespace.
  void useCDefinition(const Fn &f);
  bool since(LangOptions::Standard s) const { return options.lang.standard >= s; }
  std::string print(QualType t) const { return hir::print(t, options.lang.isCXX()); }
  template <class T> T *create(DeclKind kind, SourceLoc loc, Identifier *name, QualType type) {
    T *d;
    if constexpr (std::is_trivially_destructible_v<T>)
      d = arena.create<T>();
    else
      d = &owned.emplace_back();
    d->kind = kind, d->loc = loc, d->name = name, d->type = type;
    return d;
  }
};

template <class Tree, class F> bool Expressions::expand(const Cx &cx, const Tree &t, F fn, bool from_last) {
  Templates::PackShape shape;
  if (!u.templates.shapeOf(cx, patternOf(t), shape, cx.loc(t.extent)))
    return false;
  // A pack that stands for itself is like one element.
  if (shape.is_open)
    return fn(cx);
  const size_t count = shape.expansions.size();
  for (size_t i = 0; i != count; ++i)
    if (!fn(cx.withPack(int32_t(from_last ? count - 1 - i : i))))
      return false;
  return true;
}

template <class F> Notes Templates::whyUnsatisfied(F check) {
  Notes notes;
  Notes *const outer = std::exchange(u.because, &notes);
  const bool kept_error = std::exchange(u.rejection.keeps_error, true);
  check();
  u.because = outer, u.rejection.keeps_error = kept_error;
  return notes;
}

template <class F> void Templates::rejectUnsatisfied(bool is_ignored, F check) {
  u.reject(is_ignored, [&] {
    u.rejection.details = whyUnsatisfied(check);
    return "constraints not satisfied";
  });
}
} // namespace lamvil::front
