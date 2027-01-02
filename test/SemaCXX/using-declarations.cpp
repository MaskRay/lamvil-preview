// What a using-declaration can name, and what can stand beside it.
// RUN: %S/Inputs/verify.py %s -std=c++20
struct B { B(int); void f(); int m; static int s; enum E { e }; struct N {}; typedef int T; enum class K { k }; };
struct B2 { B2(char); };
template <class T> struct A { A(int); void f(); int m; typedef int I; };
struct B { void f(); void f(int); int m; static int s; struct N {}; typedef int T; enum E { e }; static void sf(); template <class T> void t(T); template <class T> struct C {}; template <class T> static int v; }; // expected-error {{redefinition of 'B'}}
namespace n0 { using B::B; } // expected-error {{using declaration cannot refer to class member}}
namespace n1 { using B::f; } // expected-error {{using declaration cannot refer to class member}}
namespace n2 { using B::m; } // expected-error {{using declaration cannot refer to class member}}
namespace n3 { using B::s; } // expected-error {{using declaration cannot refer to class member}}
namespace n4 { using B::e; }
namespace n5 { using B::N; } // expected-error {{using declaration cannot refer to class member}}
namespace n6 { using B::T; } // expected-error {{using declaration cannot refer to class member}}
namespace n7 { using B::E; } // expected-error {{using declaration cannot refer to class member}}
namespace n8 { using typename B::T; } // expected-error {{using declaration cannot refer to class member}}
namespace n9 { using A<int>::f; } // expected-error {{using declaration cannot refer to class member}}
namespace n10 { using A<int>::A; } // expected-error {{using declaration cannot refer to class member}}
namespace n11 { void g() { using B::f; } } // expected-error {{using declaration cannot refer to class member}}
namespace n12 { void g() { using B::e; } }
namespace n13 { void g() { using B::T; } } // expected-error {{using declaration cannot refer to class member}}
namespace n14 { void g() { using B::s; } } // expected-error {{using declaration cannot refer to class member}}
namespace n15 { void g() { using B::B; } } // expected-error {{using declaration cannot refer to class member}}
namespace n16 { struct D : B { void g() { using B::f; } }; } // expected-error {{using declaration cannot refer to class member}}
namespace n17 { struct D : B { using B::B; }; }
namespace n18 { struct D : B { using B::B; using B::B; }; } // expected-error {{redeclaration of using declaration}}
namespace n19 { struct D : B { using B::f; using B::f; }; } // expected-error {{redeclaration of using declaration}}
namespace n20 { struct D : B { using B::m; using B::m; }; } // expected-error {{redeclaration of using declaration}}
namespace n21 { struct D : B { using B::T; using B::T; }; } // expected-error {{redeclaration of using declaration}}
namespace n22 { struct D : B { using B::e; using B::e; }; } // expected-error {{redeclaration of using declaration}}
namespace n23 { struct D : B, B2 { using B::B; using B2::B2; }; }
namespace n24 { struct D : B { using B::B; }; struct D2 : D { using B::B; }; } // expected-error {{'B' is not a direct base of '}}
namespace n25 { struct D : B { using D::B::B; }; }
namespace n26 { struct D : B { using D::f; }; } // expected-error {{using declaration refers to its own class}}
namespace n27 { struct D : B { using D::D; }; } // expected-error {{using declaration refers to its own class}}
namespace n28 { struct D { using B::B; }; } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n29 { struct D { using B::f; }; } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n30 { struct D { using B::e; }; }
namespace n31 { struct D { using B::T; }; } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n33 { struct D : B2 { using B::f; }; } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n34 { struct D : B2 { using B::B; }; } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n35 { struct D : virtual B { using B::B; }; }
namespace n36 { typedef B BT; struct D : B { using BT::BT; }; }
namespace n37 { typedef B BT; struct D : B { using BT::B; }; }
namespace n38 { struct D : A<int> { using A<int>::A; }; }
namespace n39 { struct D : A<int> { using A<int>::A; using A<int>::A; }; } // expected-error {{redeclaration of using declaration}}
namespace n40 { struct D : A<int> { using A::A; }; }
namespace n41 { struct D : A<int> { using A<char>::A; }; } // expected-error {{using declaration refers into 'A<char>', which is not a base class of '}}
namespace n42 { struct D : A<int> { using A<char>::f; }; } // expected-error {{using declaration refers into 'A<char>', which is not a base class of '}}
namespace n43 { struct D : A<int> { using A<int>::f; using A<int>::f; }; } // expected-error {{redeclaration of using declaration}}
namespace n44 { template <class T> struct D : A<T> { using A<T>::A; };  D<int> d(1); }
namespace n45 { template <class T> struct D : A<T> { using A<T>::A; using A<T>::A; }; }
namespace n46 { template <class T> struct D : A<T> { using A<T>::f; using A<T>::f; }; } // expected-error {{redeclaration of using declaration}}
namespace n47 { template <class T> struct D : A<T> { using A<T>::f; using A<T>::f; }; D<int> d(1); } // expected-error {{redeclaration of using declaration}}
namespace n48 { template <class T> struct D : A<T> { using A<T>::m; using A<T>::m; }; } // expected-error {{redeclaration of using declaration}}
namespace n49 { template <class T> struct D : A<T> { using typename A<T>::I; using typename A<T>::I; }; } // expected-error {{redeclaration of using declaration}}
namespace n50 { template <class T> struct D : A<bool>, A<char> { using A<T>::A; }; D<bool> b(1); D<char> c(1); int d = sizeof(D<double>); } // expected-error 2 {{constructor inherited by '}} // expected-error {{using declaration refers into 'A<double>', which is not a base class of '}}
namespace n51 { template <class T> struct D : A<bool>, A<char> { using A<T>::A; }; D<double> *d; }
namespace n52 { template <class T> struct D : A<bool>, A<char> { using A<T>::f; }; int d = sizeof(D<double>); } // expected-error {{using declaration refers into 'A<double>', which is not a base class of '}}
namespace n53 { template <class T> struct D : A<T> { using A<bool>::A; }; D<bool> b(1); D<char> c(1); } // expected-error {{using declaration refers into 'A<bool>', which is not a base class of '}}
namespace n54 { template <class T> struct D : A<T> { using A<bool>::f; }; int d = sizeof(D<char>); } // expected-error {{using declaration refers into 'A<bool>', which is not a base class of '}}
namespace n55 { template <class T> struct D : A<T> {}; template <class T> struct E : D<T> { using A<bool>::A; }; E<bool> e(1); } // expected-error {{'A<bool>' is not a direct base of '}}
namespace n56 { template <class T> struct D : A<T> {}; template <class T> struct F : D<bool> { using A<T>::A; }; F<bool> f(1); } // expected-error {{'A<bool>' is not a direct base of '}}
namespace n57 { template <class T> struct G : T { using T::T; G(int &) : G(0) {} }; G<B> g(1); G<const B> g2(1); }
namespace n61 { template <class... T> struct D : T... { using T::T...; }; D<B, B2> d(1); } // expected-error {{constructor inherited by '}}
namespace n62 { template <class... T> struct D : T... { using T::f...; }; D<B, A<int>> *d; }
namespace n63 { template <class T> struct D { using T::T; }; int d = sizeof(D<B>); } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n64 { template <class T> struct D { using T::f; }; int d = sizeof(D<B>); } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n65 { template <class T> struct D { using T::f; }; int d = sizeof(D<int>); } // expected-error {{type 'int' cannot be used prior to '::' because it has no members}}
namespace n69 { namespace M { int x; void f(); struct S; template <class T> void t(T); } using M::x; using M::x; using M::f; using M::f; using M::S; using M::S; using M::t; using M::t; }
namespace n70 { namespace M { int x; } void g() { using M::x; using M::x; } }
namespace n71 { namespace M { int x; void f(); } void g() { using M::f; using M::f; { using M::x; } } }
namespace n72 { namespace M { int x; } struct D { using M::x; }; } // expected-error {{using declaration in class refers into '}}
namespace n73 { namespace M { int x; } struct D : B { using M::x; }; } // expected-error {{using declaration in class refers into '}}
namespace n74 { namespace M { struct S {}; } struct D { using M::S; }; } // expected-error {{using declaration in class refers into '}}
namespace n75 { namespace M { int x; } namespace Q { int x; } using M::x; using Q::x; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n76 { namespace M { int x; } int x; using M::x; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n77 { namespace M { int x; } using M::x; int x; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n78 { namespace M { void f(int); } void f(int); using M::f; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n79 { namespace M { void f(int); } using M::f; void f(int); } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n80 { namespace M { void f(int); } using M::f; void f(int) {} } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n81 { namespace M { typedef int t; } typedef int t; using M::t; }
namespace n83 { namespace M { struct t; } struct t; using M::t; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n84 { namespace M { struct t; } int t; using M::t; }
namespace n85 { namespace M { int t; } struct t; using M::t; }
namespace n86 { namespace M {} using M::x; } // expected-error {{no member named 'x' in namespace 'n86::M'}}
namespace n87 { namespace M { namespace N {} } using M::N; } // expected-error {{using declaration cannot refer to a namespace}}
namespace n88 { struct D : B { using B::f; void f(); }; }
namespace n89 { struct D : B { void f(); using B::f; }; }
namespace n90 { struct D : B { int f; using B::f; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n91 { struct D : B { using B::f; int f; }; }
namespace n92 { struct D : B { using B::m; int m; }; }
namespace n95 { struct D : B { using B::N; struct N {}; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n96 { struct D : B { using B::K; }; }
namespace n98 { struct D : B { using enum B::K; int k; }; }
namespace n99 { enum class K { k }; using enum K; using enum K; }
namespace n101 { enum class K { k }; using enum K; int k; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n102 { enum class K { k }; using K::k; using K::k; }
namespace n103 { enum class K { k }; struct D { using K::k; using K::k; }; } // expected-error {{redeclaration of using declaration}}
namespace n104 { enum K { k }; struct D { using K::k; }; }
namespace n105 { enum K { k }; using ::k; } // expected-error {{no member named 'k' in the global namespace}}
namespace n106 { enum K { k }; void g() { using K::k; int k; } } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n110 { using ::B; }
namespace n111 { struct D : B { using ::B; }; } // expected-error {{using declaration in class refers into '::', which is not a class}}
namespace n112 { struct D : B { using ::B2; }; } // expected-error {{using declaration in class refers into '::', which is not a class}}
namespace n113 { using namespace B; } // expected-error {{expected namespace name}}
namespace n114 { using A<int>; } // expected-error {{using declaration}}
namespace n115 { struct D : B { friend struct B; using B::f, B::m; }; }
namespace n116 { struct D : B { using B::f, B::f; }; } // expected-error {{redeclaration of using declaration}}
namespace n117 { struct D : B { using B::f; static int f; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n118 { struct D : B { using B::f; typedef int f; }; } // expected-error {{redefinition of 'f' as different kind of symbol}}
namespace n119 { struct D : B { using B::f; struct f {}; }; }
namespace n122 { struct D : B { using B::f; template <class T> void f(T); }; }
namespace n124 { struct D : B { using B::m; void m(); }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n125 { struct D : B { using B::m; static int m; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n126 { struct D : B { using B::m; typedef int m; }; } // expected-error {{redefinition of 'm' as different kind of symbol}}
namespace n127 { struct D : B { using B::m; struct m {}; }; }
namespace n131 { struct D : B { using B::s; int s; }; }
namespace n132 { struct D : B { using B::s; static int s; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n133 { struct D : B { using B::s; void s(); }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n134 { struct D : B { using B::T; int T; }; }
namespace n135 { struct D : B { using B::T; void T(); }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n138 { struct D : B { using B::T; struct T {}; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n139 { struct D : B { using B::N; int N; }; }
namespace n140 { struct D : B { using B::N; void N(); }; }
namespace n142 { struct D : B { using B::N; typedef B::N N; }; }
namespace n143 { struct D : B { using B::e; int e; }; }
namespace n144 { struct D : B { using B::e; void e(); }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n145 { struct D : B { using B::e; static int e; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n147 { struct D : B { using B::E; enum E { e }; }; } // expected-error {{declaration conflicts with target of using declaration already in scope}}
namespace n155 { struct D : B { static int f; using B::f; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n156 { struct D : B { typedef int f; using B::f; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n157 { struct D : B { struct f {}; using B::f; }; }
namespace n158 { struct D : B { enum { f }; using B::f; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n159 { struct D : B { template <class T> struct f {}; using B::f; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n160 { struct D : B { template <class T> void f(T); using B::f; }; }
namespace n161 { struct D : B { template <class T> static int f; using B::f; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n162 { struct D : B { int m; using B::m; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n163 { struct D : B { void m(); using B::m; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n164 { struct D : B { static int m; using B::m; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n165 { struct D : B { typedef int m; using B::m; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n166 { struct D : B { struct m {}; using B::m; }; }
namespace n167 { struct D : B { typedef int T; using B::T; }; }
namespace n168 { struct D : B { using T = int; using B::T; }; }
namespace n170 { struct D : B { int T; using B::T; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n171 { struct D : B { struct T {}; using B::T; }; }
namespace n172 { struct D : B { struct N {}; using B::N; }; } // expected-error {{target of using declaration conflicts with declaration already in scope}}
namespace n173 { struct D : B { typedef B::N N; using B::N; }; }
namespace n174 { struct D : B { typedef int N; using B::N; }; }
namespace n175 { struct D : B { int N; using B::N; }; }
namespace n179 { struct D : B { using B::f; union { int f; }; }; }
namespace n180 { struct D : B { using B::m; union { int m; }; }; }
namespace n181 { struct D : B { using B::m; union { int x; }; int g() { return m; } }; }
namespace n187 { template <class X> struct D : X { using X::m; void m(); }; }
namespace n190 { template <class X> struct D : X { using X::f; int f; }; int g = sizeof(D<B>); }
namespace n191 { template <class X> struct D : X { using typename X::T; typedef char T; }; }
namespace n193 { template <class X> struct D : X { using typename X::T; using X::T; }; }
namespace n196 { template <class X> struct D : B { using B::f; using X::f; }; }
namespace n203 { template <class X> void g() { using typename X::a; } } // expected-error {{using declaration cannot refer to class member}}
namespace n206 { namespace M { using B::f; } } // expected-error {{using declaration cannot refer to class member}}
namespace n207 { struct P { void f(); }; struct Q : P { using B::f; }; } // expected-error {{using declaration refers into 'B', which is not a base class of '}}
namespace n209 { template <class X> struct Q : X { using B::f; }; }
namespace n214 { struct L { L() {} L(int) {} }; struct R { R() {} R(int) {} }; struct D : L, R { using L::L; using R::R; D(int); }; D d(1); }
namespace n215 { struct L { L() {} L(int) {} }; struct R { R() {} R(char *) {} }; struct D : L, R { using L::L; using R::R; }; D d(1), e((char *)0); }
namespace n216 { struct L { L(int) {} }; struct R { R(int) {} }; struct D : L, R { using L::L; }; D d(1); } // expected-error {{constructor inherited by '}}
namespace n218 { struct L { L(int) {} }; struct D : L { using L::L; const int x; }; D d(1); } // expected-error {{constructor inherited by '}}
namespace n219 { struct L { L(int) {} }; struct D : L { using L::L; int &x; }; D d(1); } // expected-error {{constructor inherited by '}}
namespace conversions {
template <class T> struct A { operator T(); operator T *(); };
template <class... T> struct D : A<T>... { using A<T>::operator T...; using A<T>::operator T *...; };
long *p = D<long, char>();
template <class T> struct E : A<T> { using A<T>::operator T; using A<T>::operator T; }; // expected-error {{redeclaration of using declaration}}
template struct E<int>;
}
namespace dependent_enum { template <class T> void f() { using enum T::E; } } // expected-error {{using-enum cannot name a dependent type}}

// Without "using"
namespace access_declarations {
struct A { int x, y; void f(); struct I {}; };
template <class T> struct Z : A {};
struct B : private A {
  A::x; // expected-error {{ISO C++11 does not allow access declarations; use using declarations instead}}
  A::f; // expected-error {{ISO C++11 does not allow access declarations; use using declarations instead}}
  using A::y;
  A::I i;
};
template <class T> struct C : private T {
  T::x; // expected-error {{ISO C++11 does not allow access declarations; use using declarations instead}}
};
C<A> c;
} // namespace access_declarations

namespace bad_alias_names {
template <class T> using A = T;
using operator+ = int; // expected-error {{name defined in alias declaration must be an identifier}}
using operator int = int; // expected-error {{name defined in alias declaration must be an identifier}}
using ::T = int; // expected-error {{name defined in alias declaration must be an identifier}}
using typename U = int; // expected-error {{name defined in alias declaration must be an identifier}}
using A<int> = int; // expected-error {{name defined in alias declaration must be an identifier}}
} // namespace bad_alias_names

namespace typename_using {
struct A {
  operator int();
  int operator+(int);
  using X = int;
};
struct B : A {
  using typename A::operator int; // expected-error {{typename is allowed for identifiers only}}
  using typename A::operator+; // expected-error {{typename is allowed for identifiers only}}
  using typename A::A; // expected-error {{typename is allowed for identifiers only}}
  using typename A::~A; // expected-error {{typename is allowed for identifiers only}} expected-error {{using declaration cannot refer to a destructor}}
  using typename A::X;
};
template <class T> struct C : T {
  using typename T::operator int; // expected-error {{typename is allowed for identifiers only}}
  using typename T::X;
};
namespace N { struct N {}; }
using typename N::N;
} // namespace typename_using

// A using-declaration can name another one, whose target is a member of an instance.
namespace using_of_using {
template <class T> struct A {
  struct c { T i; };
  using t = T;
  template <class U> struct p { T t; U u; };
  enum { e = sizeof(T) };
  static constexpr int s = sizeof(T);
  T f;
  static T g(T);
};
struct B : A<int> {
  using A<int>::c; using A<int>::t; using A<int>::p; using A<int>::e; using A<int>::s; using A<int>::f; using A<int>::g;
};
struct C : B {
  using B::c; using B::t; using B::p; using B::e; using B::s; using B::f; using B::g;
  t i;
};
template <class T> struct D : C {
  using C::c; using C::e;
  c i;
  int h() { return e; }
};
static_assert(sizeof(C::c) == 4 && sizeof(C::t) == 4 && sizeof(C::p<int>) == 8 && C::e == 4 && C::s == 4 &&
              sizeof(C::f) == 4 && sizeof(C::g(1)) == 4 && sizeof(C().i) == 4);
static_assert(sizeof(typename D<char>::c) == 4 && sizeof(D<char>().i) == 4 && D<char>::e == 4);
int i = D<char>().h();
} // namespace using_of_using

// A class in front of "::" can come from a using-declaration, too.
namespace using_as_scope {
template <class T> struct A {
  struct N {
    using t = T;
    T f;
  };
};
struct B : A<int> {
  using A<int>::N;
  struct M : N { using N::f; using N::t; };
};
struct C : B::N { using B::N::f; using B::N::t; };
static_assert(sizeof(C::f) == 4 && sizeof(C::t) == 4 && sizeof(B::M::f) == 4 && sizeof(B::M::t) == 4);
} // namespace using_as_scope

// The enumerators are those of the enumeration in the instance.
namespace using_enum_of_instance {
template <class T> struct A {
  enum E { x = sizeof(T) };
  enum class K : T { k = sizeof(T) };
};
using enum A<short>::E;
static_assert(x == 2);
struct B : A<int> {
  using enum A<int>::K;
  using A<int>::E;
};
struct C : B {
  using B::k;
  using enum B::E;
  static constexpr int f(K e) {
    switch (e) {
    case k: return x;
    }
    return 0;
  }
};
static_assert(int(B::k) == 4 && C::x == 4 && __is_same(decltype(C::k), A<int>::K) && C::f(C::k) == 4);
template <class T> constexpr int g() {
  using enum A<long>::K;
  return int(k) + sizeof(T);
}
static_assert(g<char>() == 9);
namespace n { using using_enum_of_instance::x; }
static_assert(n::x == 2);
} // namespace using_enum_of_instance

// One enumerator, found in two ways.
namespace n200 { enum E { a }; inline namespace i { using enum E; } int x = a; }
namespace n201 { enum E { a }; namespace i { using enum E; } namespace k { using n201::a; } namespace l { using namespace i; using namespace k; } int x = l::a; }
namespace n202 { enum E { a }; namespace i { enum F { a }; } namespace k { using enum i::F; } using namespace k; int x = a; } // expected-error {{reference to 'a' is ambiguous}}

// Arguments of a template that only the arguments of the call find, behind a function of a using-declaration.
namespace template_found_by_arguments {
namespace n { struct C {}; template <class T> constexpr int f(T) { return 1; } }
namespace m { constexpr int f(int) { return 2; } }
template <class T> constexpr int inBlock() { using m::f; return f<T>(T()); }
static_assert(inBlock<n::C>() == 1);
namespace k { using m::f; static_assert(f<n::C>(n::C()) == 1); }
using namespace k;
static_assert(f<n::C>(n::C()) == 1);
} // namespace template_found_by_arguments

// The implicit ::operator new beside a declared one.
void *operator new(decltype(sizeof(0)), B *p) { return p; }
using ::operator new;
namespace implicit_functions { using ::operator new; using ::operator delete; }
