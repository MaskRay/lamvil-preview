// All uses of a default argument or member initializer have the same lambda, with the name of clang if other files can
// have it, too.
// RUN: env CXXFLAGS=-std=c++20 %S/Inputs/compare.sh %s %t
// The numbers of the lambdas in both() differ in the two files.
// RUN: lamvil -std=c++20 -fno-clang -O2 -c %s -o %t.a.o
// RUN: lamvil -std=c++20 -fno-clang -O2 -DOTHER -c %s -o %t.b.o
// RUN: clang++ -std=c++20 -O2 -DOTHER -c %s -o %t.c.o
// RUN: clang++ %t.a.o %t.b.o -o %t.ab && %t.ab | diff %t.expected -
// RUN: clang++ %t.b.o %t.a.o -o %t.ba && %t.ba | diff %t.expected -
// RUN: clang++ %t.a.o %t.c.o -o %t.ac && %t.ac | diff %t.expected -
// RUN: clang++ %t.c.o %t.a.o -o %t.ca && %t.ca | diff %t.expected -
extern "C" int printf(const char *, ...);
template <class F> int call(F f) {
  static int n;
  return f() + 1000 * n++;
}
struct Ref {
  int (*f)(void *);
  template <class T> static int get(void *p) { return (*static_cast<T *>(p))(); }
  template <class T> Ref(T &&t) : f(get<T>) {}
};
struct Two {
  int one(Ref r = [] { return 1; }) { return r.f(&r); }
  int two(Ref r = [] { return 2; }) { return r.f(&r); }
  int both() { return one() * 10 + two(); }
};
inline int inlined(Ref r = [] { return 3; }) { return r.f(&r); }
inline int twice() { return inlined() * 10 + inlined([] { return 4; }); }

#ifdef OTHER
static int before(Ref r = [] { return 7; }, Ref s = [] { return 8; }) { return r.f(&r) + s.f(&s); }
int other() { return before() * 10000 + Two().both() * 100 + twice(); }
#else
// The other file replaces it.
__attribute__((weak)) int other() { return 15 * 10000 + Two().both() * 100 + twice(); }

int function(int a = [] { static int n; return ++n; }()) { return a; }

struct Arguments {
  Arguments(int a = call([] { return 1; })) {}
  int several(int, int b = call([] { return 2; }), int c = call([] { return 3; }) + call([] { return 4; }), int d = 0) {
    return b + c;
  }
  static int nested(int a = call([] { return call([] { return 5; }); })) { return a; }
  template <class T> T member(T a = call([] { return sizeof(T); })) { return a; }
  int outside(int a = call([] { return 6; }));
  int later(int);
  int generic(int a = []<class T>(T t) { struct { T t; } s = {t}; return s.t; }(7)) { return a; }
  int capture(int a = [x = [] { static int n; return ++n; }] { return x() + 8; }()) { return a; }
  int own(int a = [](int b = [] { return 9; }()) { return b; }()) { return a; }
  bool same(int (*p)() = [] { return 0; }) { return last == p || !(last = p); }
  int (*last)() = nullptr;
  friend int befriended(Arguments, int a = call([] { return 10; })) { return a; }
};
int Arguments::outside(int a) { return a; }
int Arguments::later(int a = call([] { return 11; })) { return a; }
struct Derived : Arguments { using Arguments::Arguments; };

struct Members {
  int k = 3;
  int a = [this] { return k * 2; }();
  int b = [=, this] { return k + a; }() + [] { return 1; }();
  int c = [&] { static int n = 5; return n++ + b; }();
  int d = [x = k + 1] { return x; }();
  int e = [y = [this] { return k; }] { return y() + 1; }();
  int f = [&](auto z) { return z + k; }(1);
  int g = [*this] { return k; }();
  static inline int s = [y = [] { return 1; }] { return y() + 1; }();
  struct { int u; } u = {[] { return 6; }()};
  struct { int v; } v = {7};
  Members() {}
  Members(int k) : k(k) {}
  int sum() { return a + b * 3 + c * 5 + d * 7 + e * 11 + f * 13 + g * 17 + s * 19 + u.u * 23; }
};
template <class T> int size(T) { return sizeof(T); }
struct Aggregate {
  int k;
  int a = [&] { static int n; return ++n + k; }();
};

template <class... T> struct Template {
  int m = (call([] { return (int)sizeof(T); }) + ... + 0);
  int f(int a = (call([s = sizeof(T)] { return (int)s; }) + ... + 0)) { return a; }
  template <class U> int g(U, int a = call([] { return (int)sizeof(U); })) { return a; }
};
namespace {
struct Internal {
  int m = call([] { return 1; });
  int f(int a = call([] { return 2; })) { return a + m; }
};
} // namespace
inline int local() {
  struct Local {
    int m = call([] { return 1; });
    int f(int a = call([] { return 2; })) { return a + m; }
  };
  return Local().f() + Local{}.f();
}
struct Constant {
  static constexpr int f(int a = [](int x) { return x + 1; }(4)) { return a; }
};
static_assert(Constant::f() == 5 && Constant::f() == 5);

// A lambda-expression has one closure type, however often the alias is named.
template <auto L> struct OfClosure {
  static int count() {
    static int n = 0;
    return ++n;
  }
  using Self = OfClosure;
};
using InNamespace = OfClosure<[] { return 1; }>;
struct HasClosure : OfClosure<[] { return 2; }> {
  using InClass = OfClosure<[] { return 3; }>;
};
static_assert(__is_same(InNamespace, InNamespace::Self));
template <class T, auto L = [] { return sizeof(T); }> struct DefaultClosure : OfClosure<L> {};
using OfInt = DefaultClosure<int>;
static_assert(__is_same(OfInt::Self, OfInt::Self) && !__is_same(OfInt::Self, DefaultClosure<int>::Self));
// The base has the members that the class names.
struct DerivedOfClosure : OfClosure<[] { return 5; }> {
  Self *get() { return this; }
};
int countNamed() {
  using InBlock = OfClosure<[] { return 4; }>;
  static_assert(__is_same(InBlock, InBlock::Self));
  InBlock::Self *p = nullptr;
  InNamespace::count(), HasClosure::count(), HasClosure::InClass::count(), InBlock::count();
  return !p * 10000 + InNamespace::count() * 1000 + HasClosure::count() * 100 + HasClosure::InClass::count() * 10 + InBlock::count();
}

int main() {
  printf("%d %d %d\n", other(), Two().both(), twice());
  printf("%d %d\n", function(), function());
  Arguments a, b;
  printf("%d %d %d %d\n", a.several(1), a.several(1), a.nested(), a.nested());
  printf("%d %d %d\n", a.member<int>(), a.member<char>(), a.member<int>());
  printf("%d %d %d %d\n", a.outside(), a.outside(), a.later(), a.later());
  printf("%d %d %d %d\n", a.generic(), a.capture(), a.capture(), a.own());
  printf("%d %d %d\n", a.same(), a.same(), befriended(a) + befriended(b));
  Derived d, e;
  Members m, n(7), o(m);
  printf("%d %d %d %d %d\n", m.sum(), n.sum(), o.sum(), size(m.u), size(m.v));
  Aggregate p{1}, q{2};
  printf("%d %d\n", p.a, q.a);
  Template<char, int, char> t, u;
  printf("%d %d %d %d %d %d\n", t.m, u.m, t.f(), t.f(), t.g(1), t.g('a'));
  printf("%d %d\n", Internal().f(), local());
  printf("%d\n", countNamed());
}
#endif
