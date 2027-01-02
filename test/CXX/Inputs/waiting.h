// Declarations that are only read when something needs them.
inline int num_objects = 0;
const int two = 2;
typedef int number;
namespace n {
struct Name {
  int length;
};
template <class T> struct Option {
  T value;
  Option(T v) : value(v) { ++num_objects; }
  Option(const Name &a) : value(a.length) { ++num_objects; }
};
// These are variables, whose constructors have effects; the rest are functions.
static Option<int> option_a(two);
static Option<int> option_b(two & 3);
static Option<int> option_c(int(4) + 1);
static Option<int> option_d("four"[0]);
static Option<int> function_a(number);
static Option<int> function_b(Name &);
static Option<int> function_c(Name a, number);

// The definition is a friend of a class that nothing else names.
int thrown(unsigned);
class Exception {
  friend int thrown([[maybe_unused]] unsigned a) { return a + 1; }
};

// The members are defined outside of the namespace, through a directive.
template <class T> struct Order {
  auto compute(T a) -> T;
  static int counter;
};

// The class of a base is mentioned by the instance that is its base.
template <class T> struct Shared;
template <class T> struct Future;
template <class T> struct Basic {
  Basic() = default;
  Basic(Future<T> &&);
  int state = 7;
};
template <> struct Future<void> : Basic<void> {
  int more = 1;
};
template <> struct Shared<void> : Basic<void> {
  int more = 2;
};

// Only a declaration of the class is needed.
struct Late;
inline int measure(Late *);
struct Late : Basic<int> {
  int size = 5;
};
inline int measure(Late *l) { return l->size + l->state; }
// The body sees only what is in front of it.
inline int pick(long) { return 1; }
inline int pickEarly() { return pick(0); }
inline int pick(int) { return 2; }

// What was named already has its definition, specializations and guides behind that.
template <class T> T twice(T);
struct Twice {
  int value = twice(21);
};
template <class T> T twice(T a) { return 2 * a; }
template <class T> struct Size;
typedef Size<char> NamesSize;
template <class T> struct Size {
  static constexpr int value = 0;
};
template <> struct Size<long> {
  static constexpr int value = 1;
};
template <class T> struct Size<T *> {
  static constexpr int value = 2;
};
template <class T> struct Box {
  T value;
  Box(int &a);
};
template <class T> n::Box<T>::Box(int &a) : value(&a) {}
Box(int &) -> Box<int *>;
// The type of `Text` needs only the name of the instance.
template <class T> struct Chars;
typedef Chars<char> Text;
template <class T> struct Chars {
  int size() { return sizeof(T) + count(nullptr); }
  static int count(const Text *) { return 6; }
};
extern template struct Chars<char>;
// Nothing needs the class to be complete before the function is emitted.
template <class T> struct Elsewhere {
  static int get() { return number; }
  static int number;
};
template <class T> int Elsewhere<T>::number = 1;
extern template struct n::Elsewhere<char>;
// The condition is no body of the function.
constexpr int chosen(int a) __attribute__((enable_if(a == 1, "one"))) { return 10; }
constexpr int chosen(long a) { return 20; }
// The definition of a member names the class by another name.
template <class T> struct Proxy {
  int get() { return 1; }
};
typedef Proxy<int> IntProxy;
template <> inline int IntProxy::get() { return 2; }
// Nothing has read the class when the template of the expression is parsed.
template <class T> struct Formatted {
  template <unsigned N> int sized() const { return N; }
};
template <class T> auto format(T) { return Formatted<T>(); }
template <class T> int sizeOfFormatted(T t) { return format(t).sized<8>(); }
// `Lines` is known when its definition is read, for the base of what `LineColumn` names.
struct Lines;
inline int linesOf(Lines *) { return 1; }
template <class T> struct Column;
typedef Column<Lines> LineColumn;
struct Lines {
  int size(const LineColumn *) const { return 7; }
};
template <class T> struct Column : Lines {};
inline namespace literals {
constexpr int operator""_twice(unsigned long long a) { return 2 * a; }
} // namespace literals
struct Outer {
  struct Inner;
  int get();
};
struct Outer::Inner {
  int value = 9;
};
inline int Outer::get() { return Inner().value; }
namespace nominated_later {
enum class Kind : char {};
}
enum class Kind : short {};
struct WithKind {
  Kind kind;
};
// A member does not see a later one of the same name.
struct Job {
  enum class Stage { Created, Done = 5 };
  Stage stage() const { return Stage; }
  void set(Stage s) { Stage = s; }
  Stage Stage;
};
// The body of twice() is kept if the parser goes back in Sized.
struct Four {
  static constexpr int value = 4;
};
template <int n> struct Count {
  static constexpr int value = n;
};
template <class P> struct Sizes {
  static constexpr int twice(int a) { return 2 * a; }
  template <class R> using Sized = Count<twice(R::value)>;
  template <class Q, class = Sized<Q>> Sizes(Q) {}
};
// The members see no operator behind the class.
struct Angle {
  int a() const { return 1; }
  int b() const { return a(); }
  int operator-() const { return b(); }
  int negated() const { return -*this; }
};
inline int operator-(const Angle &) { return 2; }
// A member declares a class of the namespace.
struct Linker {
  int add(struct Module *) { return 1; }
  int size(Module *m);
};
struct Module {
  int size;
};
inline int Linker::size(Module *m) { return m->size; }
// It overrides without a word.
struct Shape {
  virtual int area() const { return 1; }
};
struct Square : Shape {
  int area() const { return 4; }
  int side() const { return 2; }
};
inline int areaOf(const Shape &s) { return s.area(); }
// The definitions of members wait until something needs that member.
template <class T> struct Members {
  struct Inner {
    Inner(T a);
    int get() const;
    int value;
  };
  Members(T a);
  ~Members();
  int get() const;
  int get(int a);
  Members &operator+=(T a);
  explicit operator bool() const;
  template <class U> int as(U a) const;
  T value;
};
struct Plain {
  Plain(int a);
  int scaled(int a) const;
  operator long() const;
  operator Name() const;
  virtual int get() const;
  template <class T> T as() const;
  int value;
};
template <class T> Members<T>::Inner::Inner(T a) : value(a + 1) {}
template <class T> int Members<T>::Inner::get() const { return value; }
template <class T> Members<T>::Members(T a) : value(a) {}
template <class T> Members<T>::~Members() { num_objects += 100; }
template <class T> int Members<T>::get() const { return value; }
template <class T> int Members<T>::get(int a) { return value + a; }
template <class T> Members<T> &Members<T>::operator+=(T a) { return value += a, *this; }
template <class T> Members<T>::operator bool() const { return value == 7; }
template <class T> template <class U> int Members<T>::as(U a) const { return Inner(value).get() * a; }
inline Plain::Plain(int a) : value(a) {}
inline int Plain::scaled(int a = 3) const { return value * a; }
inline Plain::operator long() const { return value + 1; }
inline Plain::operator Name() const { return {value + 3}; }
inline int Plain::get() const { return value + 2; }
template <class T> T Plain::as() const { return T(value) / 2; }
// So do classes that were declared before, unless their definition says more than that.
struct Declared;
Declared *declared();
struct Declared {
  int value = 11;
};
inline Declared *declared() {
  static Declared d;
  return &d;
}
template <class T, class U> struct Defaulted;
template <class T, class U = short> struct Defaulted {
  U value;
};
class Mentions {
  template <class T> friend struct Mentioned;
};
static_assert(sizeof(Mentions) == 1);
template <class T> struct Mentioned {
  static constexpr int value = 12;
};
template <> struct Mentioned<int> {
  static constexpr int value = 13;
};
inline int status(int a) { return a; }
struct status {
  int value = 17;
};
template <class T> struct Special;
template <class T> struct Special<T *> {
  static constexpr int value = 14;
};
template <> struct Special<int> {
  static constexpr int value = 15;
};
template <class T> struct Special {
  static constexpr int value = 16;
};
} // namespace n
using namespace n;
template <class T> auto Order<T>::compute(T a) -> T { return a * 3; }
template <class T> int Order<T>::counter = 40;

// The class is a result of a function that only a thunk calls, and a type that is thrown.
struct Symbol {
  long address, flags;
  Symbol(long a) : address(a), flags(~a) {}
  Symbol(const Symbol &s) : address(s.address), flags(s.flags) {}
  ~Symbol() {}
};
struct First {
  virtual ~First() = default;
  long first = 1;
};
struct Finder {
  virtual Symbol find(int a, int b) = 0;
  virtual Symbol findOther(int a, int b) = 0;
};
struct Manager : First, Finder {
  Symbol find(int a, int b) override;
  Symbol findOther(int a, int b) override;
};
struct Unread {
  int a;
};
struct Read : Unread {};
// The body is read while that of a function which uses it is checked, and stays when that one goes.
template <class T> auto doubled(T x) {
  int a = x, b = a + x;
  if (b > 100)
    return a * 3 + b * 5 + int(sizeof(T));
  return b;
}
// The body does not take the language of the declaration that was read before it.
inline int callUnknown() {
  int unknown(int);
  return unknown(0);
}
template <class T> int callUnknownFrom(T) { return callUnknown(); }
extern "C" {
extern int read_last;
}
// The type of `n` in callWith<int> needs the body of callWith<char>.
template <class T> struct TypeOfCall;
template <class T> constexpr auto callWith(T first, typename TypeOfCall<T>::type n, T last) {
  long sum = first + n + last;
  return sum;
}
template <> struct TypeOfCall<char> {
  typedef int type;
};
template <class T> struct TypeOfCall {
  typedef decltype(callWith('a', 1, 'b')) type;
};
// The names of operators in arguments: "<" and ">" in them are no brackets.
struct Operand {};
template <class T> int operator+(Operand, T) { return 1; }
template <class T> int operator>(Operand, T) { return 2; }
template <auto P> int named();
template <> inline int named<&operator+<int>>() { return 4; }
template <> inline int named<&operator> <int>>() { return 5; }

// The name of the using-declaration does not read the definition with the default argument.
namespace defaulted {
template <class T, unsigned N> class Array;
}
namespace n {
using defaulted::Array;
}
namespace defaulted {
template <class T, unsigned N = 4> class Array {
  T t[N];
};
}
struct TypedefRoot {
  int x;
};
typedef struct TypedefDerived : public TypedefRoot {
  int y;
} *TypedefDerivedPtr;
typedef struct TypedefFinal final : public TypedefDerived {
  int z;
} *TypedefFinalPtr;
// The type of a typedef or alias-declaration can declare a name of its own.
using EnumAlias = enum AliasedEnum { aliased_value = 4 };
using ClassAlias = struct AliasedClass { int i; };
typedef const struct ConstClass { int i; } ConstAlias;
using Elaborated = class NamedByAlias;
// The braces of an underlying type do not open the list of enumerators.
enum Braced : decltype(int{1}) { braced_value = 2 };
// Only neverCalled() names Registered<int>::x, whose initializer calls a function that is checked, and its body freed,
// before it is known that it is needed.
inline int registrations;
inline int registerOnce() { return ++registrations; }
template <class T> struct Registered {
  static int x;
  static void touch() { (void)x; }
};
template <class T> int Registered<T>::x = registerOnce();
inline void neverCalled() { registerOnce(), Registered<int>::touch(); }
// Referring<HoldsReferring> looks for HoldsReferring::result_type, and that class needs the size of the specialization.
template <class T> struct NeedsSize { static_assert(sizeof(T) != 0, ""); };
template <class T, class = void> struct ResultOf {};
template <class T> struct ResultOf<T, decltype(void(sizeof(typename T::result_type)))> {};
template <class T> struct Referring : ResultOf<T> { T *p; };
class HoldsReferring {
  NeedsSize<Referring<HoldsReferring>> children;
};
// The same where the outer specialization does not need the class of the inner one.
template <class T> struct Owner { T *p; };
template <class T> struct Traits { static const bool value = sizeof(T) != 0; };
template <class T> struct Base { static_assert(Traits<T>::value, ""); };
template <class T> struct Vector : Base<T> { T *p; };
class HoldsOwners {
  Vector<Owner<HoldsOwners>> owners;
};
// Naming Owner<DefinedLater> does not complete DefinedLater, which is defined later and has a member of NamesLater.
struct DefinedLater;
struct NamesLater {
  Vector<Owner<DefinedLater>> *owners;
  Owner<Owner<DefinedLater>> owner;
};
struct DefinedLater {
  NamesLater inner;
};
// The same while the bases of the class are read.
struct DerivesBeforeItsUser;
struct UserOfDerived;
struct DerivesBeforeItsUser : Vector<Owner<UserOfDerived>> {};
struct UserOfDerived {
  DerivesBeforeItsUser d;
};
// Iter<Json<int>> looks into Json<int>, which the declaration of unused_json() has named. Nobody else has completed it,
// and it has a member of the iterator.
template <class T, class = void> struct HasNothing { static const int value = 0; };
template <class T> struct HasNothing<T, typename T::nothing> { static const int value = 1; };
template <class J> struct Iter {
  using object = typename J::object;
  static_assert(HasNothing<J>::value == 0, "");
  int position;
};
template <class T> struct Json {
  using object = T;
  Iter<Json> first;
};
Json<int>::object unused_json();
// NodeItem completes the list, but not its arguments. The type of iterator needs NodeOption<NodeBlock>, which must not
// complete NodeBlock, as a friend of that has the same type.
template <class T> struct NodeOption { static const bool value = true; };
template <bool> struct PickLink { using type = long; };
template <class T, class U> struct NodeList { using iterator = typename PickLink<NodeOption<U>::value>::type; };
struct NodeBlock;
struct NodeItem {
  char size[sizeof(NodeList<NodeItem, NodeBlock>)];
  NodeList<NodeItem, NodeBlock>::iterator erase();
};
struct NodeBlock {
  friend NodeList<NodeItem, NodeBlock>::iterator NodeItem::erase();
};
// The same where the type of Entry::erase() is the first to complete the list, as with -g: a base of it has iterator.
template <class T, class U> struct ListBase { using iterator = long; };
template <class T, class U> struct EntryList : ListBase<T, U> {};
struct EntryBlock;
struct Entry {
  EntryList<Entry, EntryBlock>::iterator erase();
};
struct EntryBlock {
  friend EntryList<Entry, EntryBlock>::iterator Entry::erase();
};
// The member class of Row is needed for a base of RowVector<Row::Entry>, while that is being completed: that must not
// complete Row, which needs the vector.
template <class T, bool = __is_trivially_copyable(T)> struct RowBase { T *begin; };
template <class T> struct RowVector : RowBase<T> { ~RowVector(); int size; };
struct Row {
  struct Entry { int i; Entry(int); };
  RowVector<Entry> entries;
  RowVector<RowVector<Entry>> rows;
};
// The value of an enumerator needs PlaneAngle, whose base has a default argument with the same value.
template <class T> struct DimensionPair {};
template <class T> char isRegistered(const T &);
template <class T> struct CheckDimension { enum { value = sizeof(isRegistered(DimensionPair<T>())) }; };
template <class T, int = CheckDimension<T>::value> struct Dimension { using type = T; };
struct PlaneAngle : Dimension<PlaneAngle> {};
struct LineLength : Dimension<LineLength> {};
