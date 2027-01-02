// RUN: %S/Inputs/verify.py %s -std=c++20
// Names that only an instance can look up, and the functions that friends name.
struct A1 {
  operator int();
  int x;
};
template <class T, class U> struct A : T {
  using T::x;           // expected-error {{no member named 'x' in 'A2'}}
  using T::operator U;  // expected-error {{no member named 'operator}}
};
struct A2 {
  operator int();
};
template struct A<A1, int>;
template struct A<A2, int>;
template struct A<A1, float>;
struct A3 : A1 {
  using A1::operator char; // expected-error {{no member named 'operator char' in 'A1'}}
};

struct B1 {
  struct S {};
  union U {};
  enum E {};
  typedef S T;
};
template <class T> void b1() {
  class T::S s;
  union T::U u;
  enum T::E e;
}
template void b1<B1>();
template <class T> void b2() {
  enum T::T t; // expected-error {{typedef 'T' cannot be referenced with the 'enum' specifier}}
}
template void b2<B1>();
template <class T> void b3() {
  union T::S s; // expected-error {{use of 'S' with tag type that does not match previous declaration}}
}
template void b3<B1>();

template <class T> struct C {
  T __restrict x; // expected-error {{restrict requires a pointer or reference ('int' is invalid)}}
};
template struct C<int *>;
template struct C<int &>;
template struct C<int>;
int *__restrict c1[2];
int __restrict c2; // expected-error {{restrict requires a pointer or reference ('int' is invalid)}}

template <template <class> class> struct D {};
template <class T> struct D1 {
  D<T::template B> x; // expected-error {{'B' is a private member of 'D2'}}
};
class D2 {
  template <class T> struct B {};
};
class D3 {
  template <class T> struct B {};
  friend D1<D3>;
};
D1<D2> d1;
D1<D3> d2;

struct E1 {
  static int (*v)(int);
  template <class T> static int f(T);
};
template <class T> int e() {
  T::template f<int>(1);
  return T::template v<int>(1); // expected-error {{'v' following the 'template' keyword does not refer to a template}}
}
int e1 = e<E1>();

template <class T> class F1 {
  void f();
  friend T;
};
template <class T> class F2 {
  friend void F1<T>::f(); // expected-error {{'f' is a private member of 'F1<int>'}}
};
template struct F2<int>;
class F3 {
  friend void F1<F3>::f();
};

namespace n {
struct G;
namespace m {
struct H;
}
void g(G);
void h(m::H);
struct G {
  friend void n::g(G);
};
namespace m {
struct H {
  friend void n::h(H);
};
} // namespace m
} // namespace n
void g1(n::G a, n::m::H b) {
  g(a);
  h(b); // expected-error {{use of undeclared identifier 'h'}}
}

// A partial specialization that is only declared: nothing comes from the primary template.
namespace declared_only {
template <class T> struct A {
  int v;
  typedef int type;
};
template <class T> struct A<T *>;
template <class T> void f(T, typename A<T>::type);
int f(...);
int in_f = f((int *)nullptr, 1);
A<int *> *pointer;
int value(A<char> &a) { return a.v; }
int value(A<char *> &a) { return a.v; } // expected-error {{'declared_only::A<char *>'}}
template <class T> struct Later {};
template <class T> struct Later<T *>;
template <class T> constexpr int size() { return sizeof(Later<T *>); }
template <class T> struct Later<T *> {
  char v[7];
};
static_assert(size<int>() == 7);
} // namespace declared_only

// The body of a lambda is no part of a substitution.
namespace lambdas {
struct HasX {
  static const int in_lambda = 1;
};
template <class T> auto f(T) -> decltype([] { return T::in_lambda; }()); // expected-error {{type 'int' cannot be used prior to '::' because it has no members}}
void f(...);
template <class T> auto g(T) -> decltype([] { return T::in_lambda; }());
void h() {
  f(1); // expected-note 0-9 {{}}
  g(HasX());
}
template <class T> concept C = requires { [] { T::in_concept; }; }; // expected-error {{type 'char' cannot be used prior to '::' because it has no members}}
static_assert(!C<char>); // expected-note 0-9 {{}}
template <class T> auto k(T t) -> decltype([](T u) { return u; }(t).x);
int k(...);
int in_k = k(1);
} // namespace lambdas

// An instance of a class has the initializers of its constants that are not inline.
namespace constants {
template <class T> struct A {
  static const int v = T::in_constant; // expected-error {{type 'long' cannot be used prior to '::' because it has no members}}
  static inline const int unused = T::in_unused;
};
struct HasConstant {
  static const int in_constant = 1;
};
A<char> *a;
A<HasConstant> b;
A<long> c; // expected-note 0-9 {{}}
template <class T> struct Special {
  static const int v = sizeof(T);
};
template <> const int Special<int>::v;
Special<int> d;
} // namespace constants

namespace explicit_instantiations {
template <class T> struct A {
  enum class E { e = T::in_enum }; // expected-error {{type 'bool' cannot be used prior to '::' because it has no members}}
  template <class U> void f(typename U::type);
};
A<char> a;
template struct A<bool>; // expected-note 0-9 {{}}
template <class T> struct B {
  template <class U> typename T::in_result f(U); // expected-error {{type 'bool' cannot be used prior to '::' because it has no members}}
};
template struct B<bool>; // expected-note 0-9 {{}}
} // namespace explicit_instantiations

// The name behind the keyword "template" has to be that of a template, also without arguments.
namespace template_keyword {
struct A {
  operator int();
  int operator+(int);
  template <class T> int operator-(T);
};
int conversion(A a) { return a.template operator int(); } // expected-error 1+{{template}}
int plain(A a) { return a.template operator+(1); }        // expected-error {{'operator+' following the 'template' keyword does not refer to a template}}
int qualified(A a) { return a.A::template operator+(1); } // expected-error {{'operator+' following the 'template' keyword does not refer to a template}}
int generic(A a) { return a.template operator-(1); }
template <class T> int dependent(T t) {
  return t.template operator+(1); // expected-error {{'operator+' following the 'template' keyword does not refer to a template}}
}
template int dependent(A); // expected-note {{requested here}}
// The keyword belongs to the class.
template <class T> struct B { int f(); int operator+(int); template <class U> int g(); ~B(); };
struct D : B<int> {};
int of_class(D d) { return d.template B<int>::f() + d.template B<int>::operator+(1); }
template <class T> struct E : B<T> {
  int h() { return this->template B<T>::f() + this->template B<T>::operator+(1); }
  int i() { return this->template B<T>::template g<int>(); }
};
template struct E<int>;
template <class T> void destroy(B<T> *b) { b->template B<T>::~B(); }
template void destroy(B<int> *);
} // namespace template_keyword
// The members of an instance are declared in order, so that what is behind the one that asks is not there yet.
namespace members_behind {
template <class, class> struct Same { static constexpr bool value = false; };
template <class T> struct Same<T, T> { static constexpr bool value = true; };
template <class T> struct Base { using a = T; using b = T *; };
template <class T> struct Crossed : Base<T> { using a = typename Crossed::b; using b = typename Crossed::a; };
static_assert(Same<Crossed<int>::a, int *>::value && Same<Crossed<int>::b, int *>::value);
static_assert(Same<Crossed<char>::b, char *>::value && Same<Crossed<char>::a, char *>::value);
template <class T, class = void> struct Has { static constexpr int value = 0; };
template <class T> struct Has<T, decltype(void(sizeof(typename T::later)))> { static constexpr int value = 1; };
template <class T> struct Asks { using array = int[Has<Asks>::value + 1]; using later = int; };
static_assert(sizeof(Asks<int>::array) == sizeof(int));
} // namespace members_behind

// While the type of a member is computed, a template that it uses does not find the members behind it.
namespace later_members {
template <class T> auto has_value(int) -> decltype(T::value, 1L);
template <class T> char has_value(...);
template <class T> auto has_field(int) -> decltype(T().field, 1L);
template <class T> char has_field(...);
template <class T> auto has_class(int) -> decltype(typename T::Inner(), 1L);
template <class T> char has_class(...);
template <class T> auto call(int) -> decltype(T::overloaded(0));
template <class T> struct S {
  template <class U = S> static auto own(int) -> decltype(U::value, 1L);
  template <class U = S> static char own(...);
  static char overloaded(...);
  using Value = decltype(has_value<S>(0));
  using Field = decltype(has_field<S>(0));
  using Class = decltype(has_class<S>(0));
  using Own = decltype(own(0));
  using Call = decltype(call<S>(0));
  static decltype(has_value<S>(0)) variable;
  static decltype(has_value<S>(0)) function();
  char array[sizeof(has_value<S>(0))];
  // The body sees all members, also after the declaration did not find them.
  static constexpr int body(char (*)[sizeof(has_value<S>(0))]) { return sizeof(has_value<S>(0)); }
  // Nor does the exception specification keep what it finds too early.
  static char specified() noexcept(sizeof(has_value<S>(0)) == sizeof(long));
  using Specified = decltype(specified());
  static const int value = 1;
  int field;
  struct Inner {};
  static long overloaded(int);
  using Behind = decltype(has_value<S>(0));
};
static_assert(sizeof(S<int>::Value) == 1 && sizeof(S<int>::Field) == 1 && sizeof(S<int>::Class) == 1, "");
static_assert(sizeof(S<int>::Own) == 1 && sizeof(S<int>::Call) == 1 && sizeof(S<int>::variable) == 1, "");
static_assert(sizeof(S<int>::function()) == 1 && sizeof(S<int>::array) == 1, "");
static_assert(S<int>::body(nullptr) == sizeof(long), "");
// To find no member does not complete the class within one of its fields. Access through an object needs the complete
// class outside of it.
template <class T> struct Fields {
  char absent[sizeof(has_value<Fields>(0))];
  int field;
  char behind[sizeof(has_field<Fields>(0))];
  decltype(((Fields *)nullptr)->field) inside;
};
static_assert(sizeof(Fields<int>::absent) == 1 && sizeof(Fields<int>::behind) == 1, "");
static_assert(sizeof(Fields<int>::inside) == sizeof(int), "");
// clang evaluates it where Specified needs the type, and keeps the result.
#ifdef __lamvil__
static_assert(noexcept(S<int>::specified()), "");
#endif
// A definition outside of the class sees all of it.
template <class T> struct Outside { static char array[]; int field; };
template <class T> char Outside<T>::array[sizeof(Outside<T>)];
static_assert(sizeof(Outside<int>::array) == sizeof(int), "");
template <class T> struct InOneEnum {
  enum { before = sizeof(has_value<InOneEnum>(0)), value = sizeof(has_value<InOneEnum>(0)), behind = sizeof(has_value<InOneEnum>(0)) };
};
static_assert(InOneEnum<int>::before == 1 && InOneEnum<int>::value == 1 && InOneEnum<int>::behind == sizeof(long), "");
template <class T> struct InSeveralEnums {
  enum { before = sizeof(has_value<InSeveralEnums>(0)) };
  // Only instantiated when something needs it.
  enum class Scoped { enumerator = sizeof(has_value<InSeveralEnums>(0)) };
  enum { value };
  enum { behind = sizeof(has_value<InSeveralEnums>(0)) };
};
static_assert(InSeveralEnums<int>::before == 1 && InSeveralEnums<int>::behind == sizeof(long), "");
static_assert(int(InSeveralEnums<int>::Scoped::enumerator) == sizeof(long), "");
// The class is complete before its exception specifications, default arguments and member classes are instantiated, so
// that Known<S> does not need S, and S does not need Known<S>, while the specialization of Known is chosen.
template <class T, class = void> struct Known { static constexpr int value = 1; };
template <class T> struct Known<T, decltype(void(T::absent))> { static constexpr int value = 2; };
template <class T> struct Specification {
  static void function() noexcept(Known<Specification>::value == 1);
  char array[Known<Specification>::value];
};
static_assert(noexcept(Specification<int>::function()), "");
template <class T> struct DefaultArgument {
  static constexpr int function(int i = Known<DefaultArgument>::value) { return i; }
  char array[Known<DefaultArgument>::value];
};
static_assert(DefaultArgument<int>::function() == 1, "");
template <class T> struct MemberClass {
  struct Inner { char array[Known<MemberClass>::value]; };
  char array[Known<MemberClass>::value];
};
static_assert(sizeof(MemberClass<int>::Inner) == 1, "");
template <class T> struct MemberDefinition {
  static char array[];
  char field[Known<MemberDefinition>::value];
};
template <class T> char MemberDefinition<T>::array[Known<MemberDefinition<T>>::value];
static_assert(sizeof(MemberDefinition<int>::array) == 1, "");
// The class instantiates its unscoped enumerations, so the later function is not the first that needs KnownField.
template <class T, class = void> struct KnownField { static constexpr int value = 1; };
template <class T> struct KnownField<T, decltype(void(T::later))> { static constexpr int value = 2; };
template <class T> struct EnumInOrder {
  enum { before = KnownField<EnumInOrder>::value };
  static const int later = 1;
  static char (&function())[KnownField<EnumInOrder>::value];
};
EnumInOrder<int> enum_in_order;
static_assert(EnumInOrder<int>::before == 1 && sizeof(EnumInOrder<int>::function()) == 1, "");
template <class T> struct SizeInEnum {
  int i;
  enum { size = sizeof(SizeInEnum) }; // expected-error {{invalid application of 'sizeof' to an incomplete type}}
};
SizeInEnum<int> size_in_enum;
// Naming an instance completes it, so the alias does not find what comes later, whatever is named first.
template <class T> struct AliasInOrder {
  using Alias = char[KnownField<AliasInOrder>::value];
  static const int later = 1;
  static char (&function())[KnownField<AliasInOrder>::value];
};
static_assert(sizeof(AliasInOrder<int>::function()) == 1 && sizeof(AliasInOrder<int>::Alias) == 1, "");
} // namespace later_members
