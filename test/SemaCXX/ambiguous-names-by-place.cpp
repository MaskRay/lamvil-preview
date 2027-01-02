// Names that two namespaces have, wherever a name can be
// RUN: %S/Inputs/verify.py %s -std=c++20
namespace A {
struct X {};
typedef int T;
typedef unsigned long size;
int v;
void fn(int);
template <class U> struct Tm {};
enum E { e1 };
namespace in {
int q;
}
extern "C" int ec;
template <class U> using Al = U;
template <class U> constexpr bool vt = true;
struct Same {};
extern "C" void cf();
namespace al = in;
struct st {};
void st();
int only_a;
} // namespace A
namespace B {
int X;
typedef long T;
typedef unsigned long size;
int v;
int fn;
template <class U> struct Tm {};
enum E2 { e1 };
namespace in {
int q;
}
extern "C" int ec;
template <class U> using Al = U;
template <class U> constexpr bool vt = true;
using A::Same;
extern "C" void cf();
namespace al = A::in;
struct st {};
void st(int);
} // namespace B
namespace D {
using namespace A;
using namespace B;
} // namespace D
using namespace A;
using namespace B;
X x1; // expected-error {{reference to 'X' is ambiguous}}
int x2 = X; // expected-error {{reference to 'X' is ambiguous}}
T t1; // expected-error {{reference to 'T' is ambiguous}}
size s1;
int v1 = v; // expected-error {{reference to 'v' is ambiguous}}
void f() {
  v = 1; // expected-error {{reference to 'v' is ambiguous}}
  v++; // expected-error {{reference to 'v' is ambiguous}}
  fn(1); // expected-error {{reference to 'fn' is ambiguous}}
  Tm<int> t; // expected-error {{reference to 'Tm' is ambiguous}}
  int q = in::q; // expected-error {{reference to 'in' is ambiguous}}
  int e = e1; // expected-error {{reference to 'e1' is ambiguous}}
  Al<int> al1; // expected-error {{reference to 'Al' is ambiguous}}
  Same same;
  cf();
  al::q = 1;
  (void)D::v; // expected-error {{reference to 'v' is ambiguous}}
  D::Same d2;
  D::Tm<int> d3; // expected-error {{reference to 'Tm' is ambiguous}}
  struct st s; // expected-error {{reference to 'st' is ambiguous}}
  st(1);
  st();
  only_a = X + v; // expected-error {{reference to 'X' is ambiguous}} // expected-error {{reference to 'v' is ambiguous}}
  decltype(v) z; // expected-error {{reference to 'v' is ambiguous}}
  T::x; // expected-error {{reference to 'T' is ambiguous}}
  v.x = 1; // expected-error {{reference to 'v' is ambiguous}}
  int w = v, w2 = 1; // expected-error {{reference to 'v' is ambiguous}}
  w2 = v ? 1 : 2; // expected-error {{reference to 'v' is ambiguous}}
  T y = 3; // expected-error {{reference to 'T' is ambiguous}}
#ifdef __lamvil__ // clang: use of undeclared identifier 'y'
  y = 4;
#endif
}
struct Der : X {};
struct Der2 : Tm<int> {}; // expected-error {{reference to 'Tm' is ambiguous}}
template <class U> struct K {
  X x; // expected-error {{reference to 'X' is ambiguous}}
  Tm<U> t; // expected-error {{reference to 'Tm' is ambiguous}}
  void g() {
    v = U(); // expected-error {{reference to 'v' is ambiguous}}
    in::q = 1; // expected-error {{reference to 'in' is ambiguous}}
  }
};
template <template <class> class P> struct Q {};
int v;
int g() { return v; } // expected-error {{reference to 'v' is ambiguous}}
int h() { return ::v; }
using A::v; // expected-error {{target of using declaration conflicts with declaration already in scope}}
using B::T;
T t5 = 1; // expected-error {{reference to 'T' is ambiguous}}
struct M {
  int v;
  int X;
  int f() { return v + X; }
};
void loc() {
  int v;
  v = 1;
  {
    using namespace A;
    v = 2;
  }
}
namespace F {
enum E : T {}; // expected-error {{reference to 'T' is ambiguous}}
struct K : Tm<int> {}; // expected-error {{reference to 'Tm' is ambiguous}}
template <T V> struct L {}; // expected-error {{reference to 'T' is ambiguous}}
template <class U = T> struct N {}; // expected-error {{reference to 'T' is ambiguous}}
T::x y; // expected-error {{reference to 'T' is ambiguous}}
auto l = [](size n) { return n; };
void g() try {
} catch (T t) { // expected-error {{reference to 'T' is ambiguous}}
}
} // namespace F
struct Friend {
  friend struct st; // expected-error {{reference to 'st' is ambiguous}}
  friend void st();
};
namespace Ms {
class Other {
  int i;
};
int v;
namespace in {
int q;
}
namespace Xs {
int x1;
}
} // namespace Ms
using namespace Ms;
namespace Other {
void other_foo();
namespace deep {
int dd;
}
} // namespace Other
namespace Xs {
int x2;
}
namespace M2 {
using namespace Other;
void f() { other_foo(); }
} // namespace M2
namespace M3 {
namespace O = Other;
void f() { O::other_foo(); }
using namespace O::deep;
int k = dd;
} // namespace M3
void loc2() {
  struct N {};
  int Other;
  using namespace Other;
  other_foo();
  {
    namespace Q = Other;
    Q::other_foo();
  }
}
using namespace Xs; // expected-error {{reference to 'Xs' is ambiguous}}
namespace XX = Xs; // expected-error {{reference to 'Xs' is ambiguous}}
