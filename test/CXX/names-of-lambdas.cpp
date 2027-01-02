// What a lambda demands of its template arguments is part of its name.
// RUN: env CXXFLAGS=-std=c++20 %S/Inputs/compare.sh %s %t
#include <typeinfo>
template <class T>
concept C = true;
template <class T, class U>
concept C2 = true;
template <class T, int N>
concept Sized = sizeof(T) >= N;
namespace n {
template <class T>
concept D = true;
}
template <class...> struct Many {};
template <class, class> struct Two {};
template <auto> struct Value {};
inline auto a = []<C T, n::D<> U, C2<T> V>(T, U, V, C auto) { return 1; };
inline auto b = []<Sized<sizeof(int)> T, C2<T>... U>(T, U...) { return 1; };
inline auto c = []<C auto M, C2<int> auto... N>(Value<M>, Value<N>...) { return 1; };
inline auto d = []<template <class T, C2<T>> class TT, template <C...> class UU>(TT<int, char>, UU<int>) { return 1; };
inline auto e = []<class T>
  requires C<T> && (sizeof(T) == 4)
(T) { return 1; };
// This clause is part of the names of the operator and of the conversion.
inline auto f = []<class T>(T x)
  requires C2<T, decltype(x)>
{ return 1; };
// Lambdas with different constraints are counted on their own.
template <class F> int name(F) { return 1; }
inline int counted() {
  auto a = []<C T>(T) {};
  auto b = []<class T>(T) {};
  auto c = []<C T>(T) {};
  return name(a) + name(b) + name(c);
}
// What typeid does not evaluate counts as well, once.
inline int inTypeid(int n) {
  auto a = [] {};
  const std::type_info &type = typeid([n] { return n; });
  auto b = [] {};
  return name(a) + name(b) + !type.name();
}
// In an instance, the constraints name the parameters of the templates around the lambda, not their arguments.
template <class T> struct Has { static constexpr bool value = true; static constexpr int number = 2; };
template <class T> int plain(T t) {
  int (*p)() = []() requires(Has<T>::value && sizeof(T) > 1) { return 1; };
  return p() + [t]() requires requires(T x) { x + 1; { x } -> C2<T>; } { return 1; }() + []() requires C<decltype(t)> { return 1; }() +
         []() { return []() requires C2<T, int> { return 1; }(); }();
}
template <class T, int N> int generic() {
  auto nested = [](auto x) { return []<class V>(V) requires(C2<T, V> && C<decltype(x)>) { return 1; }(x); };
  return []<class U, C2<T> V>(U, V) requires(Has<U>::value && N > 1) { return 1; }(1, 1) + nested(1) +
         []<class U> requires C2<T, U> (U) { return 1; }(1) + [](C2<T> auto) { return 1; }(1) + name([]<C2<T> U, T M>(U) { return 1; });
}
template <template <class> class X, class... T> int packs() {
  return []() requires(C<T> && ...) { return 1; }() + []<C2<T>... U>(U...) requires(X<U>::value && ...) { return 1; }(T()...);
}
template <class T> struct Member {
  static constexpr bool ok = true;
  int d = []() requires C<T> { return 1; }();
  template <class U> int f(U) { return []<class V>(V) requires(ok && C2<T, U> && C2<U, V>) { return 1; }(1); }
  int g() { struct Local { int h() { return []() requires C<Member> { return 1; }(); } }; return Local().h(); }
  friend int friendly(Member) { return []() requires C<T> { return 1; }(); }
};
template <class T> struct Member<T *> { int f() { return []() requires C<T> { return 1; }(); } };
// Later lambdas of an initializer substitute the prefix of the first one.
struct Callables {
  template <class T, class U> Callables(T, U) {}
};
template <class T> struct WithCallables {
  Callables c{[] {}, [] {}};
};
int inLocalClass() {
  struct Local {
    struct Inner {
      Callables c{[] {}, [] {}};
    } inner;
    Callables c{[] {}, [] {}}, d{inner, Inner()};
  } local;
  return 1;
}
template <class T> inline auto variable = []<class U>(U) requires C2<T, U> { return 1; };
// The closure type in an alias belongs to the function, and is counted once.
template <class T> struct OfClosure {
  static int count() {
    static int n = 0;
    return ++n;
  }
};
inline int inAlias() {
  auto before = [] { return 0; };
  using A = OfClosure<decltype([] { return 1; })>;
  typedef decltype([](int i) { return i; }) Typedef;
  auto after = [] { return 2; };
  return before() + A::count() + Typedef()(3) + after();
}

int main() {
  plain(1), generic<int, 2>(), packs<Has, int, char>(), Member<int>().f('a'), Member<int>().g(), friendly(Member<int>());
  Member<int *>().f(), variable<int>('a');
  WithCallables<int> w;
  inLocalClass();

  a(1, 2, 3, 4), b(1), b(1, 2, 'a'), c(Value<1>()), c(Value<1>(), Value<'a'>());
  d(Two<int, char>(), Many<int>()), e(1), f(1);
  int (*p)(int) = e, (*q)(int) = f;
  p(1), q(1), counted(), inTypeid(1), inAlias();
}
