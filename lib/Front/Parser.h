//===- Parser.h - From tokens to trees --------------------------*- C++ -*-===//
#pragma once

#include "Front/References.h"
#include "Front/Unit.h"
#include "Front/Walk.h"

namespace lamvil::front {
constexpr const char *no_list = "template specialization requires 'template<>'";
constexpr const char *no_forward_enum = "ISO C++ forbids forward references to 'enum' types";
inline std::string quoted(const Identifier *name) { return "'" + std::string(name ? name->name : "") + "'"; }

struct TemplateList {
  TemplateParamTrees params = {};
  Scope *scope = nullptr;
  ExprTree *requires_clause = nullptr;
  const Token *first = nullptr, *keyword = nullptr;
  // In a parameter.
  bool has_error = false;
  // Of a template template parameter.
  bool is_inner = false;
};

// What the parser changes for a part of the tokens and sets back behind it. There are copies, like of Cx.
struct ParserState : ParserPlace {
  uint32_t num_param_lists = 0;
  Access access = Access::Public;
  // ">" ends the arguments of a template.
  bool is_greater_end = false;
  // In the operand of sizeof, decltype, ... or in a requires-expression.
  bool is_unevaluated = false;
  // #pragma STDC FENV_ACCESS ON: until the end of the block.
  bool is_strict_fp = false;
  // "auto" in parameters: where the parameters of the template that it makes go.
  std::vector<TemplateParamTree *> *invented = nullptr;
  OwnedVec<Delayed> *delayed = nullptr;
  // Those in front of the declaration whose specifiers are read: a class in them is what they are for.
  const std::vector<TemplateList> *pending_lists = nullptr;
};

// What can be at a cursor: fields behind a '.' in a list, local variables in a capture, tags behind "struct" and
// "enum", namespaces behind "using namespace".
enum class Wanted : uint8_t { All, Fields, Locals, Tags, Namespaces };

// Reads the tokens once and binds each name to the declarations that it sees. It asks the analysis only for what a
// class that depends on nothing has as members, and whether two declarations are of one function.
class Parser : ParserState {
public:
  explicit Parser(Unit &u);
  void run();
  // For a cursor in a directive.
  void completeMacros();
  // An error was the last one to look for.
  bool hasStopped() const { return is_failed; }
  void read(const Waiting &w, uint32_t number);
  void readMember(Waiting &w, uint32_t number);
  void readBody(FunctionTree &f);
  // What it has read is freed, and the same tokens may get trees at the same addresses.
  void forgetNames() {
    for (ReadName &r : read_names)
      r.first = nullptr;
    found_word.word = nullptr;
  }

private:
  // What a name in front of "::" is.
  struct ScopeRef {
    enum Kind : uint8_t { None, Dependent, Namespace, Tree, Instance, Enum } kind = None;
    Scope *space = nullptr;
    // Of Dependent: the template, if only what a function declares is missing. Its instance decides.
    ClassTree *tree = nullptr;
    // Of Enum: the instance that the enumeration is a member of, or null.
    Class *cls = nullptr;
    EnumTree *enumeration = nullptr;
  };
  // Which declarations a lookup sees.
  enum class Want : uint8_t { Any, Scope, Type, Namespace };
  // What a lookup finds.
  struct Found {
    Symbol *symbol = nullptr;
    // The class that has it, if that is an instance or no template.
    Class *in = nullptr;
    // Of a name without a scope: a class around that is no template, but has a base with a local class as argument,
    // where the name can be.
    ClassTree *local_class = nullptr;
    // Nothing was found in front of a base that depends on parameters, which can have the name.
    bool may_be_in_base = false;
    // There are different things, and whether they are in bases of one class.
    bool is_ambiguous = false, in_two_bases = false;
    operator Symbol *() const { return symbol; }
    // `s` comes from a later base.
    void add(const Found &s);
  };
  enum class NameUse : uint8_t {
    Expression,
    Type,
    // Only types count.
    Base,
    // Behind "using namespace" and in an alias: namespaces hide everything else.
    Namespace,
    Declarator
  };
  // Whether a dependent name is a type without "typename": not in blocks and in some parameters, where it is an error.
  enum class Typename { ByScope, Implied, Needed };
  struct Declarator {
    Declarator() = default;
    // For `d = {}`. There are no copies: `id` can point to `plain_id`.
    Declarator &operator=(Declarator &&) = default;
    // It points to `plain_id` unless a tree may keep it: it has a scope or arguments.
    NameTree *id = nullptr;
    NameTree plain_id;
    // The last list of template parameters is of what it declares, not of a class around that.
    bool has_own_list = false;
    Identifier *name = nullptr;
    const Token *at = nullptr;
    TypeTree *type = nullptr;
    // The parameters directly behind the name.
    FunctionTree *function = nullptr;
    std::vector<AttributeTree> attributes = {};
    bool is_pack = false;
    // It has no name: "override" may follow.
    bool is_type_only = false;
    std::string_view asm_name = {};
    // The scope of a qualified name was entered.
    bool has_scope = false;
    // Of a parameter, and what the parameters around it need.
    bool is_param = false;
    // In the parentheses of a declarator, where no trailing return type is allowed.
    bool is_nested = false;
    Typename rule = Typename::ByScope;
    // The last reference in it, and the token of one to that.
    TypeTree *reference = nullptr;
    const Token *second_reference = nullptr;
  };

  Unit &u;
  Arena &arena;
  const OwnedVec<Token> &tokens;
  const LangOptions &lang;
  const Token *t;
  uint32_t base = 0;
  // The function whose body this is; `function` can be one that is being declared in it.
  const FunctionTree *body = nullptr;
  // Constructor whose function-try handler is being parsed.
  FunctionTree *ctor_catch = nullptr;
  bool is_failed = false;
  // The token with the error. Null: the declaration around it declares nothing.
  const Token *failed_at = nullptr;
  // Where to go on behind it, if that is not the end of the declaration.
  const Token *resume_at = nullptr;
  // A class without its closing brace ends here.
  const Token *cut_at = nullptr;
  unsigned trial_depth = 0;
  // The first half of the >> at t was read.
  bool is_half_read = false;
  bool is_extern_c = false, is_single_linkage = false;
  // In the initializer of a field.
  bool has_object = false;
  // A block of the function has using-directives or names operators.
  bool has_local_operators = false;
  // Classes with members that wait, in the outermost one, and what is delayed of those that something needs before its
  // end: a trial may go back in the other list.
  OwnedVec<Waiting *> open_classes;
  OwnedVec<Delayed> late;
  // Where the specifiers are that are read next, if they define no type in C++: "a condition". In an empty place "{" is
  // not part of the type.
  const char *place_of_type = nullptr;
  // The lists of the declaration being read, and whether t is in the name of what it declares: there A<T> is the
  // template A, not one of its instances.
  const std::vector<TemplateList> *own_lists = nullptr;
  bool is_own_name = false;
  std::vector<std::pair<std::string_view, uint32_t>> pack_stack;
  uint32_t pack = 0;
  // #pragma GCC visibility push, or a namespace with the attribute, where `pragma` is null. The first one stands for
  // the file. None is removed: a trial goes back to the one that was open.
  struct OpenVisibility {
    uint32_t outer;
    hir::Visibilities visibility;
    const Token *pragma;
  };
  OwnedVec<OpenVisibility> visibilities;
  uint32_t open_visibility = 0;
  // That of the open one.
  hir::Visibilities visibility;
  // The open groups of #pragma clang attribute, and the number of the list of all that they have.
  struct AttributeGroup {
    const Identifier *name;
    const Token *at;
    std::vector<AttributeTree> attributes = {};
  };
  std::vector<AttributeGroup> attribute_groups;
  uint32_t pushed_attributes = 0;
  // It reads declarations that have waited.
  bool is_reader = false;
  // An error that a trial has found.
  struct Finding {
    const Token *at;
    std::string message;
  };
  // A name that a trial has read, or failed to read. The next one that starts there takes a copy, or fails, or nested
  // arguments of templates would need exponential time.
  struct ReadName {
    const Token *first = nullptr, *end;
    const Scope *scope;
    const std::vector<TemplateList> *own_lists;
    // What its tokens are counted from: a declaration without its ";" looks at the next one.
    uint32_t base;
    // Unit::num_orders in front of it and behind it.
    uint32_t order, end_order;
    NameUse use;
    bool is_own_name, is_half_read;
    const Token *failed_at = nullptr;
    std::vector<Finding> findings;
    NameTree name;
  };
  // Arguments are read as types and as expressions in turns.
  std::array<ReadName, 64> read_names;
  // What the last lookupWord has found.
  struct FoundWord {
    const Token *word = nullptr;
    const Scope *scope;
    const std::vector<TemplateList> *own_lists;
    uint32_t order;
    Found found;
  } found_word;
  // C: the name that a structure, union or enumeration has in scopes.
  Identifier *tagName(Identifier *name);
  // C: whether the declaration of a name does not agree with one in the same scope.
  bool checkRepeated(SymbolKind kind, const Identifier *name, const DeclTree *tree, const Scope &in);
  // C: specifiers that do not fit the declaration. `d`: null if it declares nothing.
  bool checkSpecifiersInC(const Specifiers &s, const Declarator *d, const Token *first);
  bool parseOldStyleParams(FunctionTree &f);
  // Errors that a trial goes on behind: they are reported once the outermost one is kept.
  std::vector<Finding> findings;
  // Packs of the innermost lambda are declared behind this number. Whether it names others that nothing in it expands.
  uint32_t lambda_order = 0;
  bool lambda_has_pack = false;
  Identifier *id_final, *id_override, *id_ctor, *id_dtor, *id_conversion, *id_assign, *id_equal, *id_spaceship;

  // Goes back at its end unless it is kept.
  class Trial {
    Parser &p;
    const Token *const start;
    const bool half, failed, outer_greater;
    const ParserPlace place;
    const uint32_t slots;
    OwnedVec<Delayed> *const delayed;
    const size_t num_delayed, num_findings;
    std::vector<TemplateParamTree *> *const invented;
    const size_t num_invented;
    const Arena::Mark trees;
    const uint32_t num_kept, num_lasting, num_orders, open_visibility;
    // A lazy read sets this without opening it.
    const hir::Visibilities visibility;
    bool is_over = false;

  public:
    explicit Trial(Parser &p);
    Trial(const Trial &) = delete;
    ~Trial();
    bool keep();
  };
  // Behind a name that nothing declares: that the tokens after it make no sense follows from it.
  bool has_noted = false;
  // A part of a list. Behind an error in it the list goes on.
  class Part {
  protected:
    Parser &p;
    const Token *const start;
    const ParserPlace place;
    // To the state at the beginning, without the token.
    void goBack() {
      p.is_failed = p.is_half_read = false;
      p.ParserPlace::operator=(place);
    }

  public:
    explicit Part(Parser &p) : p(p), start(p.t), place(p) {}
    Part(const Part &) = delete;
    // Goes to `at`, or to the comma or the closing bracket `end` behind the part. False if it was the last error to
    // look for, or without such a token.
    bool skip(const Token *at);
    bool skip(Tok end);
    // The last word in front of t: what the part may have declared.
    const Token *lastName() const;
  };
  // From the beginning of a declaration, member or statement on.
  class Recovery : Part {
    const uint32_t order;
    const size_t num_delayed;
    const Restore<bool> noted;
    void declareNames(const Token *end);
    bool recover();

  public:
    explicit Recovery(Parser &p)
        : Part(p), order(p.u.num_orders), num_delayed(p.delayed ? p.delayed->size() : 0), noted(p.has_noted, false) {}
    Recovery(const Recovery &) = delete;
    // At its end. After an error in it the parser is behind it then; false if it was the last one to look for.
    bool goOn() { return (!p.is_failed && !p.u.loud.has_failed) || recover(); }
  };
  // The type of an object that is being initialized: as it is written, with DeclTree::base of the declaration that has
  // the tree, or what the analysis knows. Empty if there is none.
  struct Constructed {
    const TypeTree *type;
    uint32_t base;
    QualType known;
    Constructed() : type(nullptr), base(0) {}
    Constructed(const TypeTree *type, uint32_t base) : type(type), base(base) {}
    explicit Constructed(QualType known) : type(nullptr), base(0), known(known) {}
    explicit operator bool() const { return type || known; }
  };
  // The arguments that are being read, if there is a cursor.
  struct OpenCall {
    // Null for an initialization.
    const ExprTree *callee;
    Constructed constructed;
    const SmallVectorImpl<ExprTree *> &args;
    const Token *begin;
    // {args}
    bool is_list = false;
    // {.field = value}, while the value is read.
    const Identifier *field = nullptr;
  };
  const OpenCall *open_call = nullptr;
  // Of the innermost switch statement, if there is a cursor: the value, or null.
  ExprTree *switched = nullptr;
  // Brackets: ">" is an operator in them.
  struct InBrackets {
    Restore<bool> greater;
    explicit InBrackets(Parser &p) : greater(p.is_greater_end, false) {}
  };

  // Parser.cpp: tokens, scopes, lookup
  std::nullptr_t fail(const Token *at, std::string message);
  std::nullptr_t unsupported(const Token *at, std::string feature);
  std::nullptr_t expected(const char *what);
  // Nothing is as `n` says: silent if there is an error in it or in a declaration of its name.
  // `is_tag`: there is no class or enumeration of the name, which does not follow from an error in another declaration.
  std::nullptr_t failFor(const NameTree &n, std::string message, bool is_tag = false);
  // Reads nothing more.
  std::nullptr_t stop(const Token *at);
  // Reports an error that does not end the parser. False if it was the last one to look for.
  bool reportAt(SourceLoc loc, std::string message);
  // The reason was reported before.
  std::nullptr_t failSilently();
  // Completion.cpp
  void addMembers(Class &c, class Candidates &found);
  void complete(class Candidates &found, bool is_member);
  void completeMember(const ExprTree &object, bool is_arrow);
  void completeName(Wanted wanted, const EnumTree *expected = nullptr);
  void completeExpected(const Constructed &type);
  // Returns `type`, for an expression or a list in braces here.
  const Constructed &offer(const Constructed &type) {
    if (t == u.cursor)
      completeExpected(type);
    return type;
  }
  void completeIfAtCursor(Wanted wanted) {
    if (t == u.cursor && !u.has_completed) [[unlikely]]
      completeName(wanted);
  }
  void completeIn(const ScopeRef &r, const TypeTree *type, Wanted wanted);
  void addClass(const ClassTree &c, Class *instance, Candidates &found);
  void addOverrides(Candidates &found);
  // *range or *range.begin()
  ExprTree *firstOf(ExprTree &range);
  void initializeParams(const FunctionTree &lambda);
  // The requires-clause behind the declarator of the function, or null.
  const ExprTree *ownClause() const {
    return function && function->type ? function->type->function->requires_clause : nullptr;
  }
  void addDemands(std::span<const References::Demand> demands, Candidates &found);
  void completeCall();
  const ClassTree *likelyClassOf(const Constructed &c);
  void completeInitialized(const ClassTree &c, std::span<const MemberInitTree> inits);
  void completeDesignator(const Constructed &whole);
  Constructed elementOf(const Constructed &whole, size_t i);
  Constructed designatedBy(std::span<ExprTree *const> parts, Constructed whole);
  Constructed parameterOf(const OpenCall &call, size_t i);
  Constructed assignedType(ExprTree &left);
  ExprTree *valueOf(QualType type);
  ExprTree *withKnownParts(ExprTree &e, unsigned depth = 0);
  static Constructed fieldOf(const ClassTree *c, const Identifier *name);
  std::vector<const FunctionTree *> likelyFunctionsOf(const OpenCall &call);
  Constructed initializedType(NameTree &name, const Token *first, const FunctionTree &constructor);
  std::vector<hir::Signature> signaturesOf(const OpenCall &call);
  void initializeElement(ExprTree *range, ShortSpan<ExprTree *const> &init, InitStyle &style);
  // Reports an error behind which the reader goes on. False if it has to stop.
  bool note(const Token *at, std::string message);
  // note(), but a trial goes on behind the error.
  bool noteInTrial(const Token *at, std::string message) {
    return trial_depth ? complain(at, std::move(message)) : note(at, std::move(message));
  }
  // The same for what no later error follows from. A trial goes on, and reports it once it is kept.
  bool complain(const Token *at, std::string message);
  bool skipInvalidName(NameTree &n);
  ExprTree *invalidTree(const Token *first);
  TemplateParamTree *invalidTemplateParam(uint32_t index, const Token *name);
  // Declares the name of a parameter whose name and type were read.
  // `params` is FunctionTree::params until the list ends.
  using Params = SmallVector<ParamTree *>;
  void declareParam(ParamTree &p, FunctionTree &f, Params &params);
  // Most functions are only declared, and nothing names their parameters: they get symbols on demand.
  void createSymbol(ParamTree &p);
  // For what is read later: those of all functions around.
  void createSymbolsOfParams();
  // For a scope with Scope::has_waiting_params. Null if none of them has the name.
  Symbol *createSymbolOf(const Scope &s, const Identifier *id);
  ParamTree *invalidParam(FunctionTree &f, Params &params, const Token *name);
  // The same for a type, with a name that nothing declares or whose declaration has an error.
  TypeTree *invalidType(const Token *first);
  // Refuses *x; and *f(), whose type is `innermost` below, and gives them one. A constructor has none.
  bool checkHasType(const Specifiers &s, Declarator &d, const Token *first);
  TypeTree *parseUnknownType(NameUse use = NameUse::Type);
  bool isUnknownTypeAhead();
  bool isUnknownDeclaration();
  // int f(int *int)
  bool isKeywordAsName() const { return isKeyword(t->kind) && (peek().is(Tok::Comma) || peek().is(Tok::RParen)); }
  // Behind the brace of a class or enumeration.
  bool isSemicolonMissing();
  // A token that cannot go on behind struct S {}.
  bool isBehindType();
  // Of statements in an expression that began when there were as many errors.
  DepthMask errorsSince(unsigned num_errors) const { return u.diags.num_earlier != num_errors ? HasError : 0; }
  // Where the declaration or statement that begins at `p` probably ends.
  const Token *afterError(const Token *p) const;
  const Token *cursorLine() const;
  bool leadsToCursor(const Token *p) const;
  bool at(Tok k) const { return t->kind == k; }
  const Token &peek(unsigned n = 1) const { return t + n < tokens.end() - 1 ? t[n] : tokens.end()[-1]; }
  // An error goes to the end of the file, where what reads on stays.
  void next() { t += !at(Tok::Eof), is_half_read = false; }
  bool accept(Tok k);
  bool expect(Tok k);
  // Where clang goes on behind a declaration or statement without its semicolon: at the next token (Expression: behind
  // one), there only if a declaration begins (Member: on a new line), or behind the next semicolon.
  enum class Ending : uint8_t { Stays, Expression, Declaration, Member, Skips };
  // The message can name what it is behind.
  void noteSemicolon(const char *behind = nullptr);
  bool expectSemicolon(Ending ending);
  bool startsDeclaration();
  bool isBehindFunction();
  const Token *after(const Token *open) const;
  bool atWord(std::string_view word) const { return at(Tok::Identifier) && t->ident->name == word; }
  bool hasCursorInClause() const {
    return u.cursor && (t == u.cursor || (at(Tok::LBrace) && u.hasCursor(t, after(t))));
  }
  bool atBracedList() const { return at(Tok::LBrace) && lang.isCXX(); }
  bool expectGreater();
  uint32_t rel(const Token *p) const { return uint32_t(p - tokens.begin()) - base; }
  Extent extent(const Token *first, const Token *at = nullptr) const {
    const Token *const origin = tokens.begin() + base;
    return {uint32_t(first - origin), uint32_t((t == first ? t : t - 1) - origin),
            uint32_t((at ? at : first) - origin)};
  }
  template <class T> T *make(const Token *first, const Token *at = nullptr);
  template <class T> std::span<T *const> save(const SmallVectorImpl<T *> &v) {
    return arena.copy(std::span<T *const>(v.data(), v.size()));
  }
  template <class T> std::span<T const> save(const std::vector<T> &v) { return arena.copy(std::span<const T>(v)); }
  template <class T> std::span<T *const> save(const std::vector<T *> &v) { return arena.copy(std::span<T *const>(v)); }
  Scope *enter(Scope::Kind kind, DeclTree *owner = nullptr);
  template <class T> T *declTree(const Token *first, const Token *at, Identifier *name);
  // Puts a declaration in a scope; its slot is one of the class or function there.
  Symbol *declare(SymbolKind kind, Identifier *name, DeclTree *tree, Scope *in = nullptr);
  Scope *declarationScope() const;
  bool isLocalScope() const;
  static bool fits(const Symbol &s, Want want);
  static Symbol *visible(Symbol *s, Want want, bool with_hidden = false);
  Symbol *newestIn(const Scope &s, const Identifier *id) const;
  // The inline namespaces of one alone, also its unnamed ones, or as for N::name.
  enum class Within { Inline, Unnamed, Qualified };
  void findInNamespace(Scope &s, const Identifier *id, Want want, SmallVectorImpl<Symbol *> &found,
                       SmallVectorImpl<Scope *> &visited, Within within);
  Found join(std::span<Symbol *const> found);
  Symbol *importIn(Class &c, Symbol *s);
  Found findInClass(Class &c, const Identifier *id, Want want);
  Found findInTree(ClassTree &c, const Identifier *id, Want want, bool with_members = false);
  Found lookup(const Identifier *id, Want want);
  Symbol *findInLists(const Scope &s, const Identifier *id, Want want);
  // Whether a name is a type is often asked before it is read.
  const Found &lookupWord(const Token *word);
  Found lookupIn(const ScopeRef &r, const Identifier *id, Want want);
  bool namesTemplate(Symbol *s, bool only_types = false);
  bool namesType(Symbol *s);
  Symbol *behindAlias(Symbol *s);
  ScopeRef scopeOf(const NameTree &n);
  // `type_base`: of the declaration that the type is in.
  ScopeRef scopeOf(const TypeTree &type, uint32_t type_base);
  ScopeRef scopeOf(QualType known);
  DepthMask maskOf(const Symbol *s) const;
  bool isInBody(const Symbol &member) const;
  DepthMask maskOfThis(const Symbol *named) const;
  // For #pragma weak and redefine_extname: the variable or function that is not internal, or null.
  Entity *externalOf(Symbol &symbol);
  // The name of a symbol as asm("...") gives it.
  std::string_view asmName(std::string_view name);
  // `in`: the function that has the variables, or null for the one around the parser.
  QualType knownType(const TypeTree &type, const FunctionTree *in = nullptr);
  QualType knownType(const NameTree &name);
  QualType knownTypeOf(ExprTree &e);
  ExprTree *memberCall(ExprTree &object, std::string_view name);
  // `lists_in_front`: how much deeper the arguments are than the template.
  bool isOwnArgs(std::span<const ArgTree> args, TemplateParamTrees params, unsigned lists_in_front = 0);
  bool isOwnArgs(std::span<const ArgTree> args, const TemplateTree &tmpl);
  void chain(TemplateTree &first, TemplateTree &later);
  ClassTree *ownTree(Symbol &tmpl, std::span<const ArgTree> args);
  ClassTree *ownTreeIn(Class &in, Symbol &tmpl, std::span<const ArgTree> args);
  void pushVisibility(hir::Visibilities value, const Token *pragma);
  enum class PragmaPlace : uint8_t { File, BlockStart, Block, Class };
  void parsePragma(PragmaPlace place = PragmaPlace::Block);
  bool parseAttributePragma();
  bool atLoopPragma() const;
  StmtTree *parseLoopPragmas();
  void saveAttributes(FunctionTree &f, std::span<const AttributeTree> own);

  // ParseNames.cpp
  NameTree *parseName(NameUse use);
  NameTree *readName(NameUse use);
  bool isNewName() const;
  bool parseLastName(NameTree &n, const ScopeRef &r, NameUse use, bool is_member_access = false);
  bool parseOperator(NameTree &n, NameUse use);
  bool parseTemplateArgs(NameTree &n);
  bool parseArg(ArgTree &a);
  void checkArgs(NameTree &n, unsigned num_in_front = 0);
  const Token *afterArgs(const Token *open);
  // Moves over a token of an expression that is read later, or over a name with its template arguments, whose commas end
  // nothing.
  void skipDelayed();
  const Token *afterAccessDeclaration();
  const Token *lastOf(const Token *name);
  bool isTemplateIdAhead(const NameTree &n, const ScopeRef &r);
  NameTree *parseMemberName(const ExprTree &object, bool is_arrow);
  // Between `p` and `end`, outside of brackets.
  bool hasLogicalOperator(const Token *p, const Token *end) const;
  // The member of the class of `object`, or null if its type is not known yet or `object` has a lambda.
  Symbol *knownMember(const ExprTree &object, const Identifier *name);
  // For "<" at t behind the member `n`: whether it can begin the arguments of a template.
  bool mayBeginArgs(const ExprTree &object, bool is_arrow, NameTree &n);
  bool isUndeclared(const NameTree &n);
  bool checkOwnMember(const NameTree &n);
  NameTree *nameOf(Symbol &s, const Token *at);
  std::string wordsOf(const NameTree &n) const;
  // The scope of the declarator `n`, which was entered, has nothing as `message` says.
  std::nullptr_t failInScope(const NameTree &n, std::string message, bool is_tag = false);
  struct TypeStart {
    bool is_type;
    // A dependent name that is no type without "typename", and behind it something that only a declaration has there.
    bool names_dependent = false, lacks_typename = false;
    // The name that was read for the answer, also if it is that of no type.
    NameTree *name = nullptr;
    operator bool() const { return is_type; }
  };
  // With `is_kept` the parser is behind TypeStart::name afterwards, and the caller has a Trial to go back.
  TypeStart startsType(bool is_typename_implied = false, bool is_kept = false);
  // __fp16 of a typedef for a vector, whose elements do the same as those of _Float16. Others are promoted.
  bool atHalfVector(const Specifiers &s) const;
  TypeTree *builtinType(TypeKind kind, const Token *first);
  // `read`: the name at the beginning if it was read before, as in parseSpecifiers() and parseTypeName().
  TypeTree *parseTypeOfName(bool is_typename, NameUse use = NameUse::Type, NameTree *read = nullptr);
  static std::string constructorAsType(const Identifier &name, bool has_args);
  static bool namesConcept(const NameTree &n);
  NameTree *parseConcept();
  NameTree *checkConcept(NameTree *n);

  // ParseTypes.cpp
  TypeTree *typeTree(TypeTreeKind kind, const Token *first, TypeTree *element = nullptr);
  std::string specifierOf(const TypeTree *type, Tok basic) const;
  bool parseSpecifiers(Specifiers &s, bool is_type_only = false, bool may_lack_type = false,
                       Typename rule = Typename::ByScope, bool is_single = false, NameTree *read = nullptr);
  // `rule`: for the parameters of a function type.
  TypeTree *parseTypeName(bool is_new = false, const char *place = "a type specifier",
                          Typename rule = Typename::ByScope, NameTree *read = nullptr);
  TypeTree *parseTypeBefore(std::initializer_list<Tok> ends);
  TypeTree *withAttributes(TypeTree *of, const Specifiers &s, const Declarator &d, const Token *first);
  TypeTree *parseAuto(NameTree *constraint);
  // decltype(e), or T...[e].
  TypeTree *parseDecltype(bool allow_auto = false);
  static bool isDecltypeAuto(const Token *p) {
    return p->is(Tok::Decltype) && p[1].is(Tok::LParen) && p[2].is(Tok::Auto) && p[3].is(Tok::RParen);
  }
  // "T...[" of a type or an expression.
  static bool isPackElement(const Token *p) {
    return p->is(Tok::Identifier) && p[1].is(Tok::Ellipsis) && p[2].is(Tok::LBracket) && !p[3].is(Tok::LBracket);
  }
  // Behind decltype(e) or T...[e] at `p`, or null.
  const Token *afterDecltype(const Token *p) const {
    return p->is(Tok::Decltype) ? after(p + 1) : isPackElement(p) ? after(p + 2) : nullptr;
  }
  // Whether one that is not the scope of a name is here.
  bool atDecltype() const {
    const Token *const end = afterDecltype(t);
    return end && !end->is(Tok::ColonColon);
  }
  NameTree *parsePackElement(ExprTree *&index);
  TypeTree *parseTypeof();
  unsigned parseQualifiers(std::vector<AttributeTree> *attributes = nullptr, bool *is_atomic = nullptr);
  TypeTree *qualified(TypeTree *t, unsigned quals, const Token *first);
  bool parseDeclarator(TypeTree *base_type, Declarator &d, bool is_abstract_allowed = false);
  TypeTree *parsePointers(TypeTree *type, Declarator &d);
  TypeTree *parseDirect(TypeTree *type, Declarator &d, bool is_abstract_allowed);
  TypeTree *parseSuffixes(TypeTree *type, Declarator &d, bool is_direct);
  // `declared`: see TypeTree::slot.
  TypeTree *parseArray(TypeTree *element, uint32_t declared = 0);
  TypeTree *parseFunction(TypeTree *result, Declarator &d, bool is_direct);
  bool checkTrailing(const TypeTree *result, const Declarator &d, const Token *trailing);
  static bool isAutoType(const TypeTree *type);
  // `type` is that of a typedef or an alias.
  void refuseAuto(const TypeTree *type, const char *place);
  // A parameter whose type has a placeholder gets another type after the error. `only`: Auto or DecltypeAuto to refuse
  // one of them, Void for both.
  void refuseAuto(std::span<ParamTree *const> params, const char *place, TypeKind only = TypeKind::Void);
  // The name of a template without arguments in `type`, or null.
  static const NameTree *templateIn(const TypeTree *type);
  // Complains about `name` if it is one.
  void needsArgs(const NameTree *name);
  // As clang prints the type, if that needs no analysis.
  // `base`: of the declaration that has it.
  std::string wordsOf(const TypeTree &type, uint32_t base) const;
  void checkNoPointer(const ExprTree &operand, const Token *at);
  std::string wordsOf(const TypeTree &type) const { return wordsOf(type, base); }
  std::string wordsOf(std::span<const ArgTree> args, uint32_t base) const;
  std::string wordsOf(const Extent &e, uint32_t base) const;
  std::string wordsOf(const Extent &e) const { return wordsOf(e, base); }
  std::string qualifiedName(const ClassTree &c, const std::string &behind = "") const;
  std::string qualifiedName(const Scope *s, std::string name = "") const;
  bool parseParams(FunctionTree &f, FunctionTypeTree &type, Typename rule = Typename::ByScope);
  ParamTree *parseParam(FunctionTree &f, Params &params, Typename rule);
  bool parseNoexcept(FunctionTypeTree &type);
  // The types of throw(X, Y).
  bool parseThrown(FunctionTypeTree &type);
  bool isMemberPointer(const Token *p);
  bool namesFunctionType(const TypeTree &type) const;
  // `is_typename_implied`: a dependent name in it is a type.
  bool isParameterClause(const Token *open, Typename rule, bool may_be_value = false);
  bool isNestedDeclarator(const Token *after, bool is_abstract_allowed);
  // `place`: one of AttributePlaces, or 0 if the declaration is not known yet: Types::checkPlaces is called with it.
  void parseAttributes(std::vector<AttributeTree> &out, uint32_t place = 0, bool takes_lists = true) {
    if (atAttribute())
      readAttributes(out, place, takes_lists);
  }
  void readAttributes(std::vector<AttributeTree> &out, uint32_t place, bool takes_lists);
  bool atAttribute() const {
    return at(Tok::Attribute) || at(Tok::Alignas) || (at(Tok::LBracket) && peek().is(Tok::LBracket));
  }
  // [[ ]], or alignas in C++, which can stand where [[ ]] can.
  bool atList() const { return (at(Tok::LBracket) && peek().is(Tok::LBracket)) || (at(Tok::Alignas) && lang.isCXX()); }
  const Token *afterAttributes(const Token *p) const;
  // Goes behind those at t, where none can be.
  void refuseLists();
  // The same for all attributes in front of what takes none, such as static_assert. Those of "using" are passed over.
  void refuseInFront();
  // The same scope can define a structure, union or enumeration again. No name finds the second one.
  bool hasRepeatedTags() const { return !lang.isCXX() && u.since(LangOptions::C23); }
  // Behind a declarator. In C alignas is a specifier.
  void parseAttributesBehind(std::vector<AttributeTree> &out, uint32_t place = 0) {
    if (lang.isCXX() || !at(Tok::Alignas))
      parseAttributes(out, place, /*takes_lists=*/!at(Tok::Attribute));
  }
  void checkPlaces(std::span<AttributeTree> attributes, uint32_t place);
  // An identifier, a keyword or a word such as "and".
  bool atAttributeName() const;
  bool parseAttribute(std::vector<AttributeTree> &out, const Identifier *scope, bool in_brackets, uint32_t place);
  std::string_view parseText(bool is_asm = false);
  bool checkMayDefine(const Identifier *name, const char *place, const Token *at);
  const char *otherTemplate(const Identifier *name);
  TypeTree *parseClass(Specifiers &s, bool is_type_only, const char *place);
  TypeTree *parseEnum(Specifiers &s, bool is_type_only, const char *place);
  EnumDecl *specializedEnum(Symbol &s, Class &in, EnumTree &e, const Token *at);
  void parseClassBody(ClassTree &c);
  void parseMember(std::vector<DeclTree *> &out);
  bool parseMembers(ClassTree &c, std::vector<DeclTree *> &members);
  void parseBases(ClassTree &c);
  void readDelayed(OwnedVec<Delayed> &list);

  // ParseExpressions.cpp
  ExprTree *exprTree(ExprKind kind, const Token *first, const Token *at = nullptr, ExprTree *a = nullptr,
                     ExprTree *b = nullptr, ExprTree *c = nullptr);
  bool hasKnownType(const ExprTree &e) const;
  bool hasKnownType(const ValueTree &v) const;
  void noteOperator(ExprTree &e, const Token *at);
  void noteCoroutine(const Token *first);
  // co_await or co_yield at `first`; null without an operand.
  ExprTree *awaitTree(const Token *first, ExprTree *operand);
  ExprTree *parseExpression();
  ExprTree *parseAssignment();
  ExprTree *parseBinary(ExprTree *left, unsigned min_precedence);
  ExprTree *parseConditional();
  ExprTree *parseConstant() { return parseConditional(); }
  unsigned precedenceOf(Tok k) const;
  ExprTree *parseCast();
  ExprTree *parseUnary();
  ExprTree *parsePostfix(ExprTree *e);
  ExprTree *parsePrimary();
  ExprTree *parseKnownName();
  ExprTree *parseParenthesized();
  ExprTree *parseFold(const Token *open);
  bool isCast();
  TypeTree *parseTypeInParens();
  ExprTree *parseQuery(Tok op);
  ExprTree *parseNamedCast();
  ExprTree *parseConstruct(TypeTree *type, const Token *first);
  ExprTree *parseBracedList(Constructed constructed = {});
  ExprTree *parseClause(bool is_initializer = false, Constructed constructed = {});
  bool closeList(SmallVectorImpl<ExprTree *> &list, Tok close);
  bool parseList(SmallVectorImpl<ExprTree *> &out, Tok close, const ExprTree *callee = nullptr,
                 Constructed constructed = {});
  ExprTree *parseNew(const Token *first, bool is_global);
  ExprTree *parseDelete(const Token *first, bool is_global);
  ExprTree *parseLambda();
  bool isLambda();
  ExprTree *parseRequires();
  ExprTree *parseConstraint();
  ExprTree *parseBuiltin();
  ExprTree *parseTrait();
  bool isTrait(const Token *p);
  ExprTree *parseGeneric();

  // ParseStatements.cpp
  StmtTree *stmtTree(StmtKind kind, const Token *first);
  StmtTree *parseStatement();
  StmtTree *parseControlled(bool has_condition = true);
  StmtTree *parseBlock(bool has_scope = false);
  StmtTree *parseIf();
  StmtTree *parseFor(bool is_expansion = false);
  StmtTree *parseTry(bool is_function);
  bool parseHandlers(StmtTree &s);
  StmtTree *parseAsmStatement();
  bool hasInitializer() const;
  bool parseCondition(StmtTree &s, bool may_init);
  bool parseConditionInParens(StmtTree &s, bool may_init);
  // `is_condition`: or the first part of a for.
  bool isDeclaration(bool is_condition = false);
  StmtTree *parseDeclarationStatement(bool is_init = false);
  void parseFunctionBody(FunctionTree &f);

  // ParseChecks.cpp
  // Whether the name can have both this declaration and the earlier ones of the scope.
  void checkRedeclared(Symbol &s, const Token *at);
  bool checkTag(const Symbol &s, Tok key, const Token *first);
  bool refusesTag(const Symbol &s, Tok key, const Token *first, const Token *word, bool has_args);
  bool checkNamesake(const Symbol *o, Tok key, const Token *first, const Token *word, bool is_use);
  Found findTag(const NameTree *n, Identifier *name, bool is_friend);
  Scope *scopeOfTag(bool is_friend) const;
  bool checkEnumAgain(const EnumTree *old, const EnumDecl *of, const EnumTree &e, const Token *word);
  bool checkSameAccess(const DeclTree &old, const Token *word);
  bool conflicts(Symbol &a, Symbol &b);
  void checkAnonymous(const ClassTree &c);
  std::string aliasError(const Symbol *s, const Scope &members, const Token *word);
  bool checkUsing(const NameTree &n, const Token *at, const Token *word, bool is_typename);
  void checkAlignas(AttributeTrees attributes, const char *place);
  bool isAmbiguous(std::span<Symbol *const> found);
  void chooseBase(const ScopeRef &r, const Identifier *id, Want want, Found &found);
  // A member that a lookup finds in the class `in`. `virtual_base`: the last virtual base on the way there, or None.
  struct BaseMember {
    Symbol *symbol;
    ScopeRef in, virtual_base;
  };
  static bool isSameClass(const ScopeRef &a, const ScopeRef &b);
  SmallVector<std::pair<ScopeRef, bool>> basesOf(const ScopeRef &r);
  bool hasVirtualBase(const ScopeRef &r, const ScopeRef &base);
  void findMembers(const ScopeRef &r, const Identifier *id, Want want, const ScopeRef &virtual_base,
                   SmallVector<BaseMember> &found);
  static std::string ambiguity(const Identifier &name, const Found &found);
  bool checkConflicts(Symbol &s, const Token *at);
  // The message for a name that finds nothing, and for a qualified one.
  std::string missing(const NameTree &n);
  std::string missingName(const NameTree &n, const char *what = "member");
  // " in 'A'" for A::b.
  std::string placeOf(const NameTree &n);
  const char *missingType() const {
    return !lang.isCXX() && lang.standard < LangOptions::C23
               ? "type specifier missing, defaults to 'int'; ISO C99 and later do not support implicit int"
               : "a type specifier is required for all declarations";
  }
  // The same for `n`, which "::" follows. `r` is what is in front of it.
  std::string missingScope(const NameTree &n, const ScopeRef &r);
  bool checkObjectIsFirst(std::span<ParamTree *const> params, const char *whole);
  bool checkGuide(const FunctionTree &f, const Declarator &d);
  bool checkFunction(FunctionTree &f, const Declarator &d);
  // Of lambdas.
  bool checkCaptureInit(const VariableTree &v, const Token *first);
  bool checkCapture(const LambdaTree &l, const CaptureTree &c, Symbol &found, const Token *word);
  bool isOutside() const;
  void checkCaptureNames(const LambdaTree &l, std::span<TemplateParamTree *const> params);
  void parseLambdaSpecifiers(LambdaTree &l);
  void checkRequires(FunctionTree &f, const Declarator &d, const TemplateTree *tt, bool is_member, const Token *first);
  void refuseRequires(const FunctionTree *f);
  void checkFriendTemplate(const FunctionTree &f, const Declarator &d, const TemplateTree &tt);
  void checkLocalExtern(const Symbol &s, const Token *at);
  void moveRequires(const FunctionTree *outer, const FunctionTree *f);
  void parseVirtSpecifiers(const Specifiers &s, FunctionTree *f, bool has_scope, bool is_template);
  // `f`: a member. A static one cannot use the object behind its parameters.
  void checkStatic(FunctionTree &f);
  // Takes the ellipsis behind a pattern, whose packs it expands.
  bool expands(DepthMask &pattern);
  // Reports packs that nothing expands, at `at`; `what`: what has them. Those from outside of a lambda are left to what
  // is around it.
  template <class Tree> void checkPacks(Tree *tree, const Token *at, const char *what) {
    if (tree && (tree->mask & (HasPack | HasError)) == HasPack)
      failPacks(tree->mask, [tree](NameWalker &w) { w.walk(tree); }, at, what);
  }
  void checkPacks(ExprTree *e, const char *what = "expression") {
    checkPacks(e, e ? &tokens[base + e->extent.first] : t, what);
  }
  void failPacks(DepthMask &mask, const std::function<void(NameWalker &)> &walk, const Token *at, const char *what);
  void checkPacks(std::span<const ArgTree> args, const char *what);
  void checkPacks(TemplateParamTree &p);
  // `what`: what the arguments behind the name declare, null for what another error is about.
  void checkPacksInName(NameTree &n, bool is_friend, const char *what);
  bool checkNoThis(const TypeTree *type, const ExprTree *value);
  bool checkFriend(const FunctionTree &f, const Declarator &d, bool has_body, bool is_known);
  bool checkDefaultArguments(const FunctionTree &f);
  bool checkNoDefaultArguments(const FunctionTree &f);
  bool checkEmptyDeclaration(const Specifiers &s, const DeclTree *tag);
  bool checkQualifiedTag(const Scope &place, const NameTree &n, const Specifiers &s, const Token *word,
                         bool is_special = false);
  // `home`: the scope that the declaration is in; that of the name was entered.
  const Token *wordOf(const Specifiers &s, std::initializer_list<Tok> kinds) const;
  const Token *storageOf(const Specifiers &s) const;
  std::string noFunction(Tok specifier) const;
  enum class SpecifierPlace { TypeName, Condition, Param, OldParam };
  void refuseSpecifiers(Specifiers &s, SpecifierPlace place);
  void refuseInFriend(Specifiers &s);
  void refuseRegister(const Specifiers &s);
  void checkStorage(Specifiers &s, const Declarator &d, const Scope &home);
  // `what`: "loop" or "expansion".
  void checkLoopVariable(Specifiers &s, const Declarator &d, const char *what);
  bool checkSpecifiers(Specifiers &s, const Declarator &d, const Scope &home, bool is_template);

  // ParseDeclarations.cpp
  bool isAlias(const Identifier *name) const;
  bool isKnown(const Identifier *name) const;
  bool isFunction(const hir::Outliner &outliner, const hir::OutlineEntry &e);
  bool wait();
  bool waitInClass(const ClassTree &c, std::vector<DeclTree *> &members);
#ifndef NDEBUG
  // The declaration at namespace scope that is parsed at once for the check of its names.
  const Token *outline_checked = nullptr;
#endif
  void endClasses(size_t first);
  bool waitWithBody(FunctionTree &f);
  bool skipBody();
  void beginReading(uint32_t first);
  void parseTopLevel();
  void parseNamespace();
  NameTree *parseNamespaceName();
  void parseLinkage();
  void parseLinkageWithAttributes(const Token *first);
  void parseUsing(std::vector<DeclTree *> *out, bool has_attributes = false, bool is_alias_only = false);
  bool parseUsingName(const Token *first, std::vector<DeclTree *> *out);
  DeclTree *parseStaticAssert();
  // What goes to the block, the class or the unit.
  void finishDecl(DeclTree *d, std::vector<DeclTree *> *out);
  void parseFriendTypes(Specifiers &s, const Token *first, std::vector<DeclTree *> *out);
  void parseSimple(std::vector<DeclTree *> *out, const std::vector<TemplateList> &lists, const Token *first,
                   bool is_condition = false, std::vector<AttributeTree> attributes = {});
  bool parseInitializer(ValueTree &v);
  bool parseInitializer(InitStyle &style, ShortSpan<ExprTree *const> &init, const TypeTree *type = nullptr);
  DeclTree *declareFunction(Specifiers &s, Declarator &d, const std::vector<TemplateList> &lists, const Token *first);
  DeclTree *declareVariable(Specifiers &s, Declarator &d, const std::vector<TemplateList> &lists, const Token *first);
  void declareAnonymous(Specifiers &s, ClassTree &c, const Token *first, std::vector<DeclTree *> *out);
  // The "[" of auto &[a, b], where a declarator begins, or null. int [a] is one with a wrong type.
  const Token *bracketOfBindings(bool is_auto) const;
  // `attributes` stand in front of it.
  DeclTree *parseBindings(Specifiers &s, const Token *first, std::vector<AttributeTree> &attributes);
  // Whether the "(" in front of `p` encloses the name of a constructor or conversion function, as in (A)(int) and
  // (operator int)(), and not a condition of "explicit".
  bool isParenthesizedName(const Token *p) const;
  bool isConstructorAhead();
  bool isMemberSpecialization(const std::vector<TemplateList> &lists, const NameTree *name);
  void enterDeclaratorScope(NameTree &n);
  ClassTree *classTreeOf(const ScopeRef &r);
  void parseTemplate(std::vector<DeclTree *> *out);
  bool parseTemplateParams(TemplateList &list);
  TemplateParamTree *parseTemplateParam(uint32_t index);
  TemplateTree *wrap(DeclTree *pattern, const TemplateList &list, unsigned at_depth, const Token *first);
  void parseInstantiation(bool is_extern, const Token *first);
  void parseConceptDefinition(const std::vector<TemplateList> &lists, const Token *first);
  Scope *inlineScopeOf(Scope &s, DeclTree &function);
  void addFunction(FunctionTree &f, DeclTree &outer, Scope *in, SymbolKind kind);
  void addCDefinition(const FunctionTree &f, Symbol &s);
  Scope *namespaceAround(Scope *s) const;

  // TemplateRules.cpp
  // Whose parameters: of a function, of a member outside of its class template, of a friend.
  enum class ParamsOf { Other, Concept, Function, Member, Friend };
  void checkShadow(const Identifier *name, const Token *at);
  void checkParams(TemplateParamTrees params, const TemplateTree *old, ParamsOf of);
  void checkTemplatePlace(const TemplateList &list, bool is_friend_function = false);
  void addPartial(TemplateTree &tt, const Token *at);
  bool checkKind(Symbol &s, const Token *at);
  bool reject(const Token *at, std::string message);
  bool checkSameParams(TemplateParamTrees old, TemplateParamTrees later, const Token *first);
  bool checkConstrained(const TemplateTree &old, const TemplateTree &later, const Token *at);
  bool checkAgain(Symbol &s, TemplateTree &later);
  bool checkVisibility(const ClassTree &old, const ClassTree &later, const Token *at);
  bool matchLists(const NameTree *n, std::vector<TemplateList> &lists, bool is_friend, const Token *word,
                  const Token *first, bool &has_own);
  bool matchLists(Declarator &d, std::vector<TemplateList> &lists, bool is_friend, const Token *first);
  bool checkMemberScope(const NameTree &n, const std::vector<TemplateList> &lists, const Token *friend_at);
  bool checkPlace(const Symbol &s, const TemplateList &list, const NameTree *n, const char *what, const Token *at);
  bool checkEnclosed(const NameTree &n, const std::string &name, const Scope &here, const Token *at);
  bool checkInstantiation(const Symbol &s, const Scope *here, const NameTree &n, const Token *at);
  void checkConcept(const TemplateTree &tt, const Token *word, size_t num_lists);
  bool isConstructorOutside() const;
};

// A keyword that begins a type specifier, also one in front of which "auto" is a storage class.
bool isTypeWord(Tok k);
// One that only declarations have.
bool isStorageWord(Tok k);
// struct A { } in front of a declarator.
bool definesType(const TypeTree *type);
} // namespace lamvil::front
