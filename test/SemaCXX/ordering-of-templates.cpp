// RUN: %S/Inputs/verify.py %s -std=c++23
// Which template is more specialized if parts of its types are not deduced.
template <class T> struct Id { using type = T; };
template <class X, class Enable = void> struct Bar {};

// Nothing says that Id<T *>::type is T *.
template <class X> int a(Bar<X, typename Id<X>::type>);
template <class T> int a(Bar<T *, T *>);
int a1 = a(Bar<int *, int *>()); // expected-error {{call to 'a' is ambiguous}}
int a2 = a(Bar<int, int>());
template <class X> int b(Bar<X, typename Id<X>::type>);
template <class T> long b(Bar<T *, typename Id<T *>::type>);
static_assert(sizeof(b(Bar<int *, int *>())) == 8);
template <class X> int c(X, typename Id<X>::type);
template <class T> long c(T *, T *);
int *p;
static_assert(sizeof(c(p, p)) == 8);
template <class X, class = typename Id<X>::type> int d(X);
template <class T> long d(T *);
static_assert(sizeof(d(p)) == 8);

// Addresses.
int (*a3)(Bar<int *, int *>) = a; // expected-error {{address of overloaded function 'a' is ambiguous}}
int (*a4)(Bar<int, int>) = a;
template <class T> void e(T);
template <class T> void e(T *);
template <class T> void e(T &);
void (*e1)(int *) = e;
void (*e2)(int *) = &e<int>;
void (*e3)(int) = e;
void (*e4)(int &) = e; // expected-error {{address of overloaded function 'e' is ambiguous}}
template <class T> void f(T) requires(sizeof(T) > 1);
template <class T> void f(T) requires(sizeof(T) > 2);
void (*f1)(int) = f; // expected-error {{address of overloaded function 'f' is ambiguous}}
void (*f2)(short) = f;
template <class T> concept Small = sizeof(T) < 9;
template <class T> concept Tiny = Small<T> && sizeof(T) < 3;
template <Small T> void g(T);
template <Tiny T> void g(T);
template <class T> void g(T);
void (*g1)(char) = g;
void (*g2)(long) = g;
template <class T> T h();
template <class T> T *h();
int *(*h1)() = h;
struct S {
  template <class T> void m(T);
  template <class T> void m(T *);
  template <class T> static void s(T);
  template <class T> static void s(T *);
};
void (S::*m1)(int *) = &S::m;
void (*s1)(int *) = &S::s;

// An ambiguous address removes a candidate.
template <class T, class F> decltype(static_cast<void (*)(T)>(F::template f<>), 1) t(int);
template <class T, class F> long t(...);
struct F {
  template <class X> static void f(Bar<X, typename Id<X>::type>);
  template <class T> static void f(Bar<T *, T *>);
};
static_assert(sizeof(t<Bar<int *, int *>, F>(0)) == 8);
static_assert(sizeof(t<Bar<int, int>, F>(0)) == 4);

// Explicit objects.
auto lambda = [](this auto) {};
struct O { void operator()(this auto) {} void n(this auto) {} };
struct O2 { void operator()(this auto) {} void n(this auto) {} };
struct Both : O, O2 { using O::n; using O2::n; };
struct WithLambda : decltype(lambda), O { using decltype(lambda)::operator(); using O::operator(); };
void (*n1)(int) = &Both::n; // expected-error {{address of overloaded function 'n' is ambiguous}}
void (*n2)(int) = &WithLambda::operator();

// A template whose pack stands for a single parameter, as in Pack<int> for A<T>, is a worse match than any other.
namespace packs_for_one {
template <class...> struct Pack {};
template <class> struct One {};
template <template <class> class A, class T> char f(A<T>);
template <class T> int f(T);
static_assert(sizeof(f(One<int>())) == 1 && sizeof(f(Pack<int>())) == sizeof(int), "");
template <template <class> class A, class T> char alone(A<T>);
static_assert(sizeof(alone(Pack<int>())) == 1, "");
template <class T> struct X { static const int v = 1; };
template <template <class> class A, class T> struct X<A<T>> { static const int v = 2; };
static_assert(X<One<int>>::v == 2 && X<Pack<int>>::v == 1, "");
// CWG2398 is open. As P3310R6 proposes, a partial specialization that needs such a match is only used if no other one
// matches, the primary template included. g++ uses the one of P, and finds those of Q ambiguous.
template <template <class...> class> struct P { static const int v = 1; };
template <template <class> class A> struct P<A> { static const int v = 2; };
static_assert(P<One>::v == 2 && P<Pack>::v == 1, "");
template <template <class...> class> struct Q { static const int v = 1; };
template <template <class> class A> struct Q<A> { static const int v = 2; };
template <template <class, class> class A> struct Q<A> { static const int v = 3; };
static_assert(Q<One>::v == 2 && Q<Pack>::v == 1, "");
// The primary template needs it, too.
template <template <class> class A, class T> struct Y { static const int v = 1; };
template <template <class> class A, class T> struct Y<A, T *> { static const int v = 2; };
static_assert(Y<Pack, int *>::v == 2, "");
template <class T> const int variable = 1;
template <template <class> class A, class T> const int variable<A<T>> = 2;
static_assert(variable<Pack<int>> == 2, "");
}

// The const of a parameter is not in the type of the function, but const T... and T... are different declarations.
namespace constant_packs {
template <class...> struct Types;
int g(int, long);
template <class... T> Types<T...> *f(int (*)(const T...));
static_assert(__is_same(decltype(f(g)), Types<int, long> *), "");
template <class T> struct X;
template <class... T> struct X<int(const T...)> { using type = Types<T...>; };
static_assert(__is_same(X<int(int, long)>::type, Types<int, long>), "");
template <class... T> struct S { void f(const T...); };
template <class... T> void S<T...>::f(T...) {} // expected-error {{does not match any declaration in 'constant_packs::S<T...>'}}
}

// A template is not looked at if a function takes the arguments as they are.
#include <initializer_list>
namespace perfect_matches {
template <class T> struct Never { static_assert(sizeof(T) == 0); }; // expected-error {{static assertion failed}}
template <class T> typename Never<T>::type f(T);
int f(int);
int f1 = f(1);
struct S { template <class T> typename Never<T>::type m(T); int m(int); } s;
int m = s.m(1);
struct O {};
template <class T> typename Never<T>::type operator+(T, O);
int operator+(int, O);
int o = 1 + O();
// This one needs a conversion.
int f2 = f('c');
// Not even one that takes a list.
template <class T> char list(std::initializer_list<T>);
int list(O);
template <class T> char list_of_int(std::initializer_list<T>);
int list_of_int(int);
struct NoAggregate { NoAggregate(); };
template <class T> char list_of_class(std::initializer_list<T>);
int list_of_class(NoAggregate);
static_assert(sizeof(list({O()})) == sizeof(int));
static_assert(sizeof(list_of_int({1})) == 1);
static_assert(sizeof(list_of_class({NoAggregate()})) == 1);
}

// A guide of the program is only preferred to a constructor if no argument tells them apart.
namespace guides_and_constructors {
template <class T> struct A { A(T, int); };
A(const int *, double) -> A<int *>;
A a(new int, 1.5); // expected-error {{ambiguous deduction for template arguments of 'A'}}
template <class T> struct B { B(T, int); };
B(int, int) -> B<long>;
static_assert(__is_same(decltype(B(1, 2)), B<long>));
}

// [temp.func.order]: the object of a member is compared with the first parameter of a function that is not a member.
namespace member_and_nonmember {
template <class T> concept Small = sizeof(T) == 1;
struct S {
  template <class T> constexpr int operator+(const T &) const { return 1; }
  template <class T> constexpr int operator-(const T &) { return 1; }
  template <Small T> constexpr int operator*(const T &) const { return 1; }
};
template <class T> requires Small<T> constexpr int operator+(const S &, const T &) { return 2; }
template <class T> requires Small<T> constexpr int operator-(S &&, const T &) { return 2; }
template <class T> constexpr int operator*(const S &, const T &) { return 2; }
static_assert(S() + 'a' == 2 && S() + 1 == 1);
static_assert(S() - 'a' == 2);
static_assert(S() * 'a' == 1 && S() * 1 == 2);
} // namespace member_and_nonmember

// Constraints do not prefer a reversed template to one that is not rewritten.
namespace reversed_template {
struct S {};
struct Marker {};
template <class T> requires(sizeof(T) == 1) constexpr bool operator==(const S &, const T &) { return false; }
template <class T> constexpr bool operator==(const T &, const S &) { return true; }
static_assert(!(S() == Marker()));
static_assert(Marker() == S());
} // namespace reversed_template

// [temp.func.order]/6: constraints only order templates whose parameters are equivalent.
namespace constraints_and_parameters {
template <class T> concept Big = sizeof(T) > 4;
template <class T, class U = int> requires Big<T> int number(T);
template <class T> char *number(T);
template <Big T, int N = 1> int kind(T);
template <class T, class U = int> char *kind(T);
template <Big T, int N = 1> int type(T);
template <class T, long N = 1> char *type(T);
template <Big T, class... U> int pack(T);
template <class T, class U = int> char *pack(T);
int a = number(1.5); // expected-error {{call to 'number' is ambiguous}}
int b = kind(1.5);   // expected-error {{call to 'kind' is ambiguous}}
int c = type(1.5);   // expected-error {{call to 'type' is ambiguous}}
int d = pack(1.5);   // expected-error {{call to 'pack' is ambiguous}}
template <Big T, class U = int, int N = 1> int same(T);
template <class T, class V = long, int M = 2> char *same(T);
int e = same(1.5);
template <class T> concept Any = true;
template <class T> struct Holder {};
template <template <Any> class X, class T> requires Big<T> int inner(X<T>);
template <template <class> class X, class T> char *inner(X<T>);
int f = inner(Holder<double>());
} // namespace constraints_and_parameters

// Default arguments of a template behind the arguments of a template template parameter.
namespace template_template_parameters {
template <class T, class U = int> struct WithDefault {};
template <template <class> class C, class T> char *one(C<T>);
template <class T> int one(WithDefault<T>);
template <template <class> class C, class T> char *any(C<T>);
template <class T, class U> int any(WithDefault<T, U>);
template <template <class...> class C, class T> char *pack(C<T>);
template <class T> int pack(WithDefault<T>);
template <template <class...> class C, class T> char *other(C<T>);
template <class T, class U> int other(WithDefault<T, U>);
int a = one(WithDefault<long>());
int b = any(WithDefault<long>());
int c = pack(WithDefault<long>());
int d = other(WithDefault<long>()); // expected-error {{call to 'other' is ambiguous}}
template <class T> constexpr int which = 0;
template <template <class...> class C, class T> constexpr int which<C<T>> = 1;
template <class T, class U> constexpr int which<WithDefault<T, U>> = 2;
int e = which<WithDefault<long>>; // expected-error {{ambiguous partial specializations of 'which}}
} // namespace template_template_parameters

// A trailing pack without a counterpart in the other template is ignored, and A of Id<A> is not deduced.
namespace trailing_packs {
template <class A = int, class... B> constexpr int f(typename Id<A>::type, B...) { return 1; }
template <class A> constexpr int f(A) { return 2; }
constexpr int (*f1)(int) = f;
static_assert(f1(0) == 1);
template <class A = int, class... B> constexpr int g(typename Id<A>::type, B...) { return 1; }
template <class A, class... B> constexpr int g(A, B...) { return 2; }
static_assert(g(0, 0) == 1);
template <class A = int, class... B> int h(typename Id<A>::type, B...);
template <class A = int> int h(typename Id<A>::type);
int (*h1)(int) = h; // expected-error {{ambiguous}}
} // namespace trailing_packs

// The constraints tell which template an explicit specialization or instantiation belongs to, in any order.
namespace specializations {
template <class T> concept Small = sizeof(T) < 8;
template <class A> requires Small<A> constexpr int f(A) { return 1; }
template <class A> constexpr int f(A) { return 2; }
template <> constexpr int f(int) { return 3; }
static_assert(f(0) == 3);
struct S {
  template <class A> requires Small<A> constexpr int m(A) const { return 1; }
  template <class A> constexpr int m(A) const { return 2; }
};
template <> constexpr int S::m(int) const { return 3; }
static_assert(S().m(0) == 3);
template <class A> int g(A);
template <class A, class... B> int g(A);
template <> int g(int); // expected-error {{ambiguous}}
} // namespace specializations

// A template template parameter that can be the argument for the other one, but not vice versa, is more specialized.
namespace template_parameters_of_functions {
template <class> struct One {};
template <class...> struct Many {};
template <class, class...> struct Rest {};
template <int> struct Int {};
template <template <class...> class C> constexpr int f(C<int>) { return 1; }
template <template <class> class C> constexpr int f(C<int>) { return 2; }
static_assert(f(One<int>()) == 2);
static_assert(f(Many<int>()) == 1);
constexpr int (*f1)(One<int>) = f;
static_assert(f1({}) == 2);
// A deduced template whose pack is for one parameter is worse.
constexpr int (*f2)(Many<int>) = f, (*f3)(Many<int>) = f<Many>;
static_assert(f2({}) == 1 && f3({}) == 2);
template <template <class, class...> class C> constexpr int g(C<int>) { return 1; }
template <template <class...> class C> constexpr int g(C<int>) { return 2; }
static_assert(g(Rest<int>()) == 1);
template <template <int> class C> constexpr int h(C<0>) { return 1; }
template <template <short> class C> constexpr int h(C<0>) { return 2; }
template <> constexpr int h(Int<0>) { return 3; }
static_assert(h(Int<0>()) == 3);
int object;
template <const int *> struct Pointer {};
template <template <const int *> class C> constexpr int k(C<&object>) { return 1; }
template <template <int *> class C> constexpr int k(C<&object>) { return 2; }
constexpr int (*k1)(Pointer<&object>) = k<Pointer>;
static_assert(k1({}) == 1);
template <template <int> class C> int i(C<0>);
template <template <int...> class C> int i(C<0>);
template <template <int> class C> int j(C<0>);
template <template <auto> class C> int j(C<0>);
int i1 = i(Int<0>());
int j1 = j(Int<0>()); // expected-error {{call to 'j' is ambiguous}}
} // namespace template_parameters_of_functions

// Partial specializations. Arguments that nothing is deduced from have to fit, too ([temp.func.order]).
namespace partial {
template <class T, int I, int J> struct A;
template <class T, int I> struct A<T *, I, I + 2> {};
template <class T, int I> struct A<T *, 1, I> {};
A<char *, 1, 3> a1; // expected-error {{ambiguous partial specializations}}
A<char *, 2, 4> a2;
template <class T, int N> struct B;
template <class T, int N> struct B<T[N], N + 1> {};
template <int N> struct B<int[N], N + 1> {};
B<int[3], 4> b;
template <class T> struct V { using x = int; using self = T; };
template <class T, class U> struct C;
template <class T> struct C<T, typename T::x> {};
template <class T> struct C<V<T>, int> {};
C<V<char>, int> c; // expected-error {{ambiguous partial specializations}}
template <class T, class U> struct D;
template <class T> struct D<T, typename T::x> {};
template <class T> struct D<V<T>, typename V<T>::x> {};
D<V<char>, int> d;
// The qualifiers of a class make no difference to what its members name.
template <class T, class U> struct M;
template <class T> struct M<T, typename T::x> {};
template <class T> struct M<const T, typename T::x> { static constexpr bool is_chosen = true; };
static_assert(M<const V<char>, int>::is_chosen);
// An argument that names only known parameters has a value.
struct Known {};
template <class T> struct Simple { static constexpr bool value = false; };
template <bool B, int N> struct Values {};
template <class T, class F, class E> struct L;
template <class T, class F> struct L<T, F, Values<!Simple<F>::value, sizeof(F)>> {};
template <class T> struct L<V<T>, Known, Values<true, 1>> { static constexpr bool is_chosen = true; };
static_assert(L<V<int>, Known, Values<true, 1>>::is_chosen);

// void_t<...> is void.
template <class...> using void_t = void;
template <class...> using int_t = int;
template <class T, class U = void> struct E;
template <class T> struct E<T, void_t<typename T::x>> {};
template <class T> struct E<V<T>> { static constexpr bool is_chosen = true; };
static_assert(E<V<int>>::is_chosen);
template <class T, class U = void> struct F;
template <class T> struct F<V<T>, void_t<typename V<T>::x>> { static constexpr bool is_chosen = true; };
template <class T> struct F<T, void_t<typename T::x, typename T::self>> {};
static_assert(F<V<int>>::is_chosen);
template <class...> struct List {};
template <class T, class U> struct G;
template <class T> struct G<T, List<int_t<typename T::x>>> {};
template <class T> struct G<V<T>, List<int>> { static constexpr bool is_chosen = true; };
static_assert(G<V<int>, List<int>>::is_chosen);
template <class T, class U> struct H;
template <class T> struct H<T, List<int>> {};
template <class T> struct H<V<T>, List<int_t<typename V<T>::x>>> { static constexpr bool is_chosen = true; };
static_assert(H<V<int>, List<int>>::is_chosen);

// An expansion that nothing corresponds to is ignored, and makes a pattern worse that is as good otherwise.
template <class T, class... U> struct J;
template <class T, class U, class... R> struct J<T, U *, R...> { static constexpr bool is_chosen = true; };
template <class T, class U> struct J<T, U> {};
static_assert(J<int, int *>::is_chosen);
template <class... T> struct K;
template <class T, class... U> struct K<T, U...> {};
template <class T> struct K<T> { static constexpr bool is_chosen = true; };
static_assert(K<int>::is_chosen);
template <class T, class U, class... R> struct K<T, U, R...> {};
K<int, int> k;

// A pack among the parameters does not keep the other arguments from being compared.
template <class... T> struct P;
template <class T, class... R> struct P<T, typename T::x, R...> {};
template <class T> struct P<T, int> {};
P<V<int>, int> p1; // expected-error {{ambiguous partial specializations}}
P<V<int>, int, int> p2;
template <class T, class U> struct Q;
template <class T, class... R> struct Q<T, List<typename T::x, R...>> {};
template <class T, class... R> struct Q<T, List<int, R...>> {};
Q<V<int>, List<int, char>> q; // expected-error {{ambiguous partial specializations}}

// The pack of one pattern is an element for the pack of the other, also in what is not deduced.
template <class T> struct Id { using type = T; };
template <class T, class U> struct R;
template <class... A> struct R<List<A...>, List<typename Id<A>::type...>> {};
template <class B, class... A> struct R<List<B, A...>, List<typename Id<B>::type, typename Id<A>::type...>> {
  static constexpr bool is_chosen = true;
};
static_assert(R<List<int, char>, List<int, char>>::is_chosen);
template <class T, int... N> struct Array {};
template <int...> struct Ints {};
template <class T, class I> struct S;
template <class T, int... N, class... A, int... I> struct S<Array<T (*)(A...), N...>, Ints<I...>> {};
template <class T, class... A, int... I> struct S<Array<T (*)(A...)>, Ints<I...>> {
  static constexpr bool is_chosen = true;
};
static_assert(S<Array<void (*)(int, char)>, Ints<0>>::is_chosen);

// An argument that names a known and an open parameter.
template <class T, class U> struct W;
template <class T, class... R> struct W<T, List<typename T::x, R...>> {};
template <class T> struct W<T, List<int>> {};
W<V<int>, List<int>> w; // expected-error {{ambiguous partial specializations}}
template <int M, int N> using Swap = Ints<N, M>;
template <class T, class U> struct X;
template <class T, class U> struct X<List<T, U>, List<typename T::x, List<typename U::x>>> {};
template <class T> struct X<List<T, V<int>>, List<typename T::x, List<int>>> { static constexpr bool is_chosen = true; };
template <class T, class U> struct X<List<T, U>, Swap<T::n, sizeof(U)>> {};
template <class T> struct X<List<T, char>, Ints<1, T::n>> { static constexpr bool is_chosen = true; };
struct Two { static constexpr int n = 2; };
static_assert(X<List<V<int>, V<int>>, List<int, List<int>>>::is_chosen);
static_assert(X<List<Two, char>, Ints<1, 2>>::is_chosen);
} // namespace partial

// A reference to a type with fewer qualifiers is less specialized, also if other parameters decide the opposite.
namespace by_qualifiers {
template <class T> constexpr int f(T &, T *) { return 1; } // expected-note {{candidate function}}
template <class T, class U> constexpr int f(const T &, U) { return 2; } // expected-note {{candidate function}}
template <class T> constexpr int g(const T &, T *) { return 1; }
template <class T, class U> constexpr int g(T &, U) { return 2; }
template <class T, class... U> constexpr int h(const T &, U...) { return 1; }
template <class T> constexpr int h(volatile T &) { return 2; }
const int i = 0;
int j;
int a = f(i, &i); // expected-error {{call to 'f' is ambiguous}}
static_assert(f(j, &j) == 1 && g(i, &j) == 1 && g(j, &j) == 2);
// Neither of const and volatile is more qualified, so the parameter pack decides.
static_assert(__is_same(decltype(h(j)), int));
} // namespace by_qualifiers

// Nothing deduces V, so the conversion to OnlyLong<int> is not looked at, which would instantiate the class.
namespace missing_argument {
template <class T> struct OnlyLong {
  static_assert(sizeof(T) > 4);
  OnlyLong(int);
};
template <class V> void f(int, OnlyLong<int> &&);
int f(long, int);
int i = f(1, 1);
} // namespace missing_argument

// In the partial ordering, int_t<T> is int also within other types.
namespace aliases_in_compound_types {
template <class T> using int_t = int;
struct S;
template <class T, class P, class U> struct X;
template <class T, class U> struct X<T, int_t<T> *, U> { static constexpr int v = 1; };
template <class T> struct X<T, int *, int> { static constexpr int v = 2; };
template <class T, class U> struct X<T, int_t<T> S::*, U> { static constexpr int v = 1; };
template <class T> struct X<T, int S::*, int> { static constexpr int v = 3; };
template <class T, class U> struct X<T, const int_t<T> (&)[3], U> { static constexpr int v = 1; };
template <class T> struct X<T, const int (&)[3], int> { static constexpr int v = 4; };
template <class T, class U> struct X<T, int_t<T>(int_t<T>, char), U> { static constexpr int v = 1; };
template <class T> struct X<T, int(int, char), int> { static constexpr int v = 5; };
static_assert(X<char, int *, int>::v == 2 && X<char, int *, char>::v == 1);
static_assert(X<char, int S::*, int>::v == 3 && X<char, const int (&)[3], int>::v == 4);
static_assert(X<char, int(int, char), int>::v == 5);
} // namespace aliases_in_compound_types

// A target that is noexcept only takes functions that are, before the more specialized one is chosen.
namespace noexcept_targets {
template <class T> constexpr int f(T) noexcept { return 1; }
template <class T> constexpr int f(T *) { return 2; }
constexpr int (*p)(int *) noexcept = f, (*q)(int *) = f;
static_assert(p(nullptr) == 1 && q(nullptr) == 2);
} // namespace noexcept_targets

// A conversion that removes noexcept is worse than one that does not. Two targets can choose different functions.
namespace removed_noexcept {
int f(int *);
int f(long) noexcept;
int g(int (*)(int *)); // expected-note {{candidate function}}
int g(int (*)(long) noexcept); // expected-note {{candidate function}}
int a = g(f); // expected-error {{call to 'g' is ambiguous}}
template <class T> int h(T) noexcept(sizeof(T) > 1);
char k(int (*)(int));
long k(int (*)(int) noexcept);
static_assert(sizeof(k(h)) == sizeof(long));
} // namespace removed_noexcept

// Without a matching target, constraints only tell apart functions with the same parameters.
namespace constraints_without_target {
template <class T> concept Small = sizeof(T) <= 4;
template <class T> int f(T);
template <Small T> int f(T *);
template <class T> constexpr int g(T) { return 1; }
template <Small T> constexpr int g(T) { return 2; }
template <class T> constexpr bool casts = requires { (T)(f<int>); };
static_assert(!casts<long (*)(long)> && casts<int (*)(int *)>);
constexpr auto p = g<int>;
static_assert(p(0) == 2);
struct S {
  template <class T> int f(T);
  template <Small T> int f(T) const;
};
template <class T> constexpr bool casts_member = requires { (T)(&S::f<int>); };
static_assert(!casts_member<long (S::*)()> && casts_member<int (S::*)(int)>);
} // namespace constraints_without_target

// The result is a part of the function types that the partial ordering compares for an address.
namespace results {
template <class T> concept Small = sizeof(T) <= 4;
template <class T, class U> auto f(const T &, U) { return 1; } // expected-note {{candidate function}}
template <class... T> int f(T...); // expected-note {{candidate function}}
int (*p)(const int &, int) = f; // expected-error {{address of overloaded function 'f' is ambiguous}}
template <Small T> T g(T); // expected-note {{candidate function}}
template <class T> int g(T); // expected-note {{candidate function}}
int (*q)(int) = g; // expected-error {{address of overloaded function 'g' is ambiguous}}
template <Small T> constexpr auto h(T) { return 1; }
template <class T> constexpr auto h(T) { return 2; }
constexpr int (*r)(int) = h;
static_assert(r(0) == 1);
} // namespace results

// Arguments within a template-id that are not deduced have values in the partial ordering: T::n is 4 here.
namespace computed_arguments {
template <class T, int N> struct Z { static constexpr int n = N; };
template <class A, class B> struct X;
template <class T, int N> struct X<Z<void, 4>, Z<T, N>> {}; // expected-note {{matches}}
template <class T, class U> struct X<T, Z<U, T::n>> {}; // expected-note {{matches}}
X<Z<void, 4>, Z<void, 4>> a; // expected-error {{ambiguous partial specializations}}
template <class A, class B> struct Y;
template <class T> struct Y<Z<void, 4>, Z<T, 4>> { static constexpr int v = 1; };
template <class T, class U> struct Y<T, Z<U, T::n>> { static constexpr int v = 2; };
static_assert(Y<Z<void, 4>, Z<void, 4>>::v == 1);
} // namespace computed_arguments

// A parameter that only names explicit arguments takes no part in the deduction for an address: T & is const int &.
namespace explicit_arguments {
template <class T, class U> constexpr int f(T &, U) { return 1; }
constexpr int (*p)(const int &, int) = f<const int &>;
static_assert(p(0, 0) == 1);
template <class T, class... U> int g(const T &, U...);
template <class R, class A> char h(R (*)(A));
static_assert(sizeof(h(g<int &>)) == 1);
} // namespace explicit_arguments

// No conversion exists for a target that several functions fit equally well.
namespace ambiguous_targets {
template <class T, class U> int f(T, U);
template <class T, class U> int f(U, T);
int f(long);
char g(int (*)(int, int));
long g(int (*)(long));
char h(int (&)(int, int));
long h(int (&)(long));
static_assert(sizeof(g(f)) == sizeof(long) && sizeof(h(f)) == sizeof(long));
int (*p)(int, int) = f; // expected-error {{address of overloaded function 'f' is ambiguous}}
auto q = (int (*)(int, int))f; // expected-error {{address of overloaded function 'f' is ambiguous}}
struct S {
  template <class T, class U> int f(T, U);
  template <class T, class U> int f(U, T);
};
auto r = static_cast<int (S::*)(int, int)>(&S::f); // expected-error {{address of overloaded function 'f'}}
} // namespace ambiguous_targets

// The functions of an overload set can have the same type, so that a parameter is deduced from it.
namespace same_types {
template <class T> concept Small = sizeof(T) <= 4;
template <class T> constexpr int f(T) { return 1; }
template <Small T> constexpr int f(T) { return 2; }
template <class R, class A> constexpr int g(R (*p)(A)) { return p(0); }
static_assert(g(f<int>) == 2 && g(f<long>) == 1);
} // namespace same_types

// Templates whose results differ in const are different ones, also as members.
namespace const_results {
template <class T> constexpr int f(T) { return 1; }
template <class T> constexpr const int f(T) { return 2; }
constexpr int (*p)(int) = f;
constexpr const int (*q)(int) = f;
static_assert(p(0) == 1 && q(0) == 2);
struct S {
  template <class T> T g(T);
  template <class T> const T g(T);
};
template <class T> const T S::g(T x) { return x; }
template <class T> T S::g(T x) { return x; }
} // namespace const_results

namespace packs_of_template_parameters {
template <class> struct One {};
template <class, class = void> struct Default {};
// Boost.Intrusive has both.
template <class P, class U> struct Rebind;
template <template <class, class...> class P, class A, class... Rest, class U> struct Rebind<P<A, Rest...>, U> {
  static constexpr int v = 1;
};
template <template <class> class P, class A, class U> struct Rebind<P<A>, U> { static constexpr int v = 2; };
static_assert(Rebind<One<int>, long>::v == 1);
template <class P, class U> struct AnyPack;
template <template <class> class P, class A, class U> struct AnyPack<P<A>, U> { static constexpr int v = 1; };
template <template <class...> class P, class A, class... Rest, class U> struct AnyPack<P<A, Rest...>, U> {
  static constexpr int v = 2;
};
static_assert(AnyPack<One<int>, long>::v == 1);
template <class> struct Value;
template <template <int> class C, int N> struct Value<C<N>> { static constexpr int v = 1; };
template <template <int...> class C, int N> struct Value<C<N>> { static constexpr int v = 2; };
template <int> struct Int {};
static_assert(Value<Int<3>>::v == 1);
template <template <class> class P, class A> constexpr int f(P<A>) { return 1; }
template <template <class, class> class P, class A, class B> constexpr int f(P<A, B>) { return 2; }
static_assert(f(Default<int>()) == 2);
} // namespace packs_of_template_parameters
