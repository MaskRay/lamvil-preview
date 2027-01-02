// What the brackets of a lambda have, and the names and specifiers behind them.
// RUN: %S/Inputs/verify.py %s -std=c++23
struct A { virtual void foo(); virtual void bar(); int m; }; int gl; static int sg;
int gl; // expected-error {{redefinition of 'gl'}}
namespace n0 { void f() { int x = 0; auto g = [x](int x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n1 { void f() { int x = 0; auto g = [&x](int x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n2 { void f() { int x = 0; auto g = [=](int x) { return x; }; } }
namespace n3 { void f() { int x = 0; auto g = [y = x](int y) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n4 { void f() { int x = 0; auto g = [x] { int x; }; } }
namespace n5 { void f() { int x = 0; auto g = [y = 0] { int y; }; } } // expected-error {{redefinition of 'y'}}
namespace n6 { void f() { int x = 0; auto g = [x](int y) { int y; }; } } // expected-error {{redefinition of 'y'}}
namespace n7 { void f() { int x = 0, z = 0; auto g = [x, z](int y, int z, int x) { return 0; }; } } // expected-error 2 {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n8 { void f() { int x = 0; auto g = [x](auto x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n9 { void f() { int x = 0; auto g = [x]<class T>(T x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n10 { void f() { int x = 0; auto g = [x]<class x>() { return 0; }; } } // expected-error {{declaration of 'x' shadows template parameter}}
namespace n11 { void f() { int x = 0; auto g = [y = 0]<class y>() { return 0; }; } } // expected-error {{declaration of 'y' shadows template parameter}}
namespace n12 { void f() { int x = 0; auto g = [y = 0]<class y>(y) { return 0; }; } } // expected-error {{declaration of 'y' shadows template parameter}}
namespace n13 { void f() { int x = 0; auto g = [y = 0]<int y>() { return 0; }; } } // expected-error {{declaration of 'y' shadows template parameter}}
namespace n14 { void f() { int x = 0; auto g = [y = 0]<template <class> class y>() { return 0; }; } } // expected-error {{declaration of 'y' shadows template parameter}}
namespace n15 { template <class... T> void f(T... x) { auto g = [x...](T... x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n16 { template <class... T> void f(T... x) { auto g = [...y = x](T... y) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n17 { template <class T> void f(T x) { auto g = [x](T x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n18 { void f() { int x = 0; auto g = [x](int (*p)(int x)) { return 0; }; } }
namespace n19 { void f() { int x = 0; auto g = [x](int y = x) { return 0; }; } } // expected-error {{default argument references local variable 'x' of enclosing function}}
namespace n20 { void f() { int x = 0; auto g = [x, x] { return 0; }; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n21 { void f() { int x = 0; auto g = [x, &x] { return 0; }; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n22 { void f() { int x = 0; auto g = [x, x = 1] { return 0; }; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n23 { void f() { int x = 0; auto g = [y = 0, y = 1] { return 0; }; } } // expected-error {{'y' can appear only once in a capture list}}
namespace n24 { void f() { int x = 0; auto g = [=, x] { return 0; }; } } // expected-error {{'&' must precede a capture when the capture default is '='}}
namespace n25 { void f() { int x = 0; auto g = [=, &x] { return 0; }; } }
namespace n26 { void f() { int x = 0; auto g = [&, x] { return 0; }; } }
namespace n27 { void f() { int x = 0; auto g = [&, &x] { return 0; }; } } // expected-error {{'&' cannot precede a capture when the capture default is '&'}}
namespace n28 { void f() { int x = 0; auto g = [&, x = 1] { return 0; }; } }
namespace n29 { void f() { int x = 0; auto g = [gl] { return 0; }; } } // expected-error {{'gl' cannot be captured because it does not have automatic storage duration}}
namespace n30 { void f() { static int x = 0; auto g = [x] { return 0; }; } } // expected-error {{'x' cannot be captured because it does not have automatic storage duration}}
namespace n31 { void f() { static int x = 0; auto g = [&x] { return 0; }; } } // expected-error {{'x' cannot be captured because it does not have automatic storage duration}}
namespace n32 { void f() { auto g = [f] { return 0; }; } } // expected-error {{'f' in capture list does not name a variable}}
namespace n33 { void f() { auto g = [A] { return 0; }; } } // expected-error {{'A' in capture list does not name a variable}}
namespace n34 { void f() { auto g = [this] { return 0; }; } } // expected-error {{'this' cannot be captured in this context}}
namespace n35 { struct B { int m; void f() { auto g = [this] { return 0; }; } }; }
namespace n36 { struct B { int m; void f() { auto g = [this, this] { return 0; }; } }; } // expected-error {{'this' can appear only once in a capture list}}
namespace n37 { struct B { int m; void f() { auto g = [this, *this] { return 0; }; } }; } // expected-error {{'this' can appear only once in a capture list}}
namespace n38 { struct B { int m; void f() { auto g = [=, this] { return 0; }; } }; }
namespace n39 { struct B { int m; void f() { auto g = [&, this] { return 0; }; } }; }
namespace n40 { struct B { int m; void f() { auto g = [=, *this] { return 0; }; } }; }
namespace n41 { struct B { int m; void f() { auto g = [m] { return 0; }; } }; } // expected-error {{class member 'm' cannot appear in capture list as it is not a variable}}
namespace n42 { struct B { int m; void f() { auto g = [&this] { return 0; }; } }; } // expected-error {{'this' cannot be captured by reference}}
namespace n43 { struct B { int m; static void f() { auto g = [this] { return 0; }; } }; } // expected-error {{'this' cannot be captured in this context}}
namespace n44 { struct B { int m; int n = [this] { return m; }(); }; }
namespace n45 { struct B { int m; int n = [=] { return m; }(); }; }
namespace n46 { int y = [=] { return 0; }(); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n47 { int y = [&] { return 0; }(); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n48 { int y = [gl] { return 0; }(); } // expected-error {{'gl' cannot be captured because it does not have automatic storage duration}}
namespace n49 { int y = [x = 0] { return 0; }(); }
namespace n50 { void f() { auto [a, b] = (int[2]){1, 2}; auto g = [a] { return 0; }; } }
namespace n51 { void f() { int x; auto g = [x()] { return 0; }; } } // expected-error {{expected expression}}
namespace n52 { void f() { int x; auto g = [x{}] { return 0; }; } } // expected-error {{initializer missing for lambda capture 'x'}}
namespace n53 { void f() { int x; auto g = [x{1, 2}] { return 0; }; } } // expected-error {{initializer for lambda capture 'x' contains multiple expressions}}
namespace n54 { void f() { int x; auto g = [x(1, 2)] { return 0; }; } } // expected-error {{initializer for lambda capture 'x' contains multiple expressions}}
namespace n60 { void f() { int x; auto g = [x] (int a, int a) { return 0; }; } } // expected-error {{redefinition of parameter 'a'}}
namespace n61 { void f() { auto g = [] mutable mutable {}; } } // expected-error {{'mutable' cannot appear multiple times in a lambda declarator}}
namespace n62 { void f() { auto g = []() mutable mutable {}; } } // expected-error {{'mutable' cannot appear multiple times in a lambda declarator}}
namespace n63 { void f() { auto g = []() constexpr constexpr {}; } } // expected-error {{'constexpr' cannot appear multiple times in a lambda declarator}}
namespace n64 { void f() { auto g = []() consteval consteval {}; } } // expected-error {{'consteval' cannot appear multiple times in a lambda declarator}}
namespace n65 { void f() { auto g = []() consteval constexpr {}; } } // expected-error {{cannot combine with previous 'constexpr' declaration specifier}}
namespace n66 { void f() { auto g = []() static static {}; } } // expected-error {{'static' cannot appear multiple times in a lambda declarator}}
namespace n67 { void f() { auto g = []() static mutable {}; } } // expected-error {{lambda cannot be both mutable and static}}
namespace n68 { void f() { auto g = []() mutable static {}; } } // expected-error {{lambda cannot be both mutable and static}}
namespace n69 { void f() { int x = 0; auto g = [x]() static {}; } } // expected-error {{a static lambda cannot have any captures}}
namespace n70 { void f() { int x = 0; auto g = [=]() static {}; } } // expected-error {{a static lambda cannot have any captures}}
namespace n71 { void f() { int x = 0; auto g = [&]() static { return 0; }; } } // expected-error {{a static lambda cannot have any captures}}
namespace n72 { void f() { auto g = []<>() {}; } } // expected-error {{lambda template parameter list cannot be empty}}
namespace n73 { void f() { auto g = []<>(int) {}; } } // expected-error {{lambda template parameter list cannot be empty}}
namespace n74 { void f() { auto g = [](this auto) mutable {}; } } // expected-error {{a lambda with an explicit object parameter cannot be mutable}}
namespace n75 { void f() { auto g = [](this auto) static {}; } } // expected-error {{an explicit object parameter cannot appear in a static lambda}}
namespace n76 { void f() { auto g = []() virtual {}; } } // expected-error {{expected body of lambda expression}}
namespace n77 { void f() { auto g = []() inline {}; } } // expected-error {{expected body of lambda expression}}
namespace n78 { void f() { auto g = []() const {}; } } // expected-error {{expected body of lambda expression}}
namespace n79 { void f() { auto g = [](); } } // expected-error {{expected body of lambda expression}}
namespace n80 { void f() { auto g = []; } } // expected-error {{expected body of lambda expression}}
namespace n81 { void f() { int x; auto g = [x y] {}; } } // expected-error {{expected ',' or ']' in lambda capture list}}
namespace n82 { void f() { int x; auto g = [x=] {}; } } // expected-error {{expected expression}}
namespace n83 { void f() { int x; auto g = [*x] {}; } } // expected-error {{expected 'this' following '*' in lambda capture list}}
namespace n84 { void f() { int x; auto g = [*] {}; } } // expected-error {{expected 'this' following '*' in lambda capture list}}
namespace n85 { void f() { int x; auto g = [&&x] {}; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n86 { void f() { int x; auto g = [&, &] {}; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n87 { void f() { int x; auto g = [=, =] {}; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n88 { void f() { int x; auto g = [&, =] {}; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n89 { void f() { int x; auto g = [this, &] {}; } } // expected-error {{capture default must be first}}
namespace n91 { void f() { int x; auto g = [::gl] {}; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n92 { void f() { int x; auto g = [3] {}; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n93 { void f() { int x; auto g = [_ = 1, _ = 2] {}; } }
namespace n94 { void f() { int _; auto g = [_, _ = 2] {}; } }
namespace n95 { void f() { int _ = 0; auto g = [_, _] {}; } } // expected-error {{'_' can appear only once in a capture list}}
namespace n96 { void f() { int x = 0; auto g = [x, x, x] {}; } } // expected-error 2 {{'x' can appear only once in a capture list}}
namespace n97 { void f() { int x = 0; auto g = [&x = x, x] {}; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n98 { void f() { int x = 0; auto g = [=, x = x, &x] {}; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n99 { void f() { int x = 0; auto g = [=, x = x] {}; } }
namespace n100 { void f() { int x = 0; auto g = [=, &x, &x] {}; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n101 { void f() { int x = 0; auto g = [y = x, z = y] {}; } } // expected-error {{use of undeclared identifier 'y'}}
namespace n102 { void f() { int x = 0; auto g = [x = x, z = x] {}; } }
namespace n103 { void f() { int x = 0; auto g = [y = x](int z = y) {}; } } // expected-error {{default argument references local variable 'y' of enclosing function}}
namespace n104 { void f() { int x = 0; auto g = [y = x]() -> decltype(y) { return y; }; } }
namespace n105 { void f() { int x = 0; auto g = [y = x] { { int y = 1; } for (int y = 0;;) {} if (int y = 1) {} auto h = [](int y) {}; }; } }
namespace n106 { void f() { int x = 0; auto g = [y = x] { using y = int; }; } } // expected-error {{redefinition of 'y' as different kind of symbol}}
namespace n107 { void f() { int x = 0; auto g = [y = x] { struct y {}; }; } }
namespace n108 { void f() { int x = 0; auto g = [y = x] { struct { int y; } s; enum { z }; }; } }
namespace n109 { void f() { int x = 0; auto g = [y = x] { enum { y }; }; } } // expected-error {{redefinition of 'y'}}
namespace n110 { void f() { int x = 0; auto g = [y = x](int a) { int y = a; return y; }; } } // expected-error {{redefinition of 'y'}}
namespace n111 { void f() { int x = 0; auto g = [y = x](auto a) { int y = a; return y; }; } } // expected-error {{redefinition of 'y'}}
namespace n112 { template <class T> void f(T x) { auto g = [y = x] { int y; }; } } // expected-error {{redefinition of 'y'}}
namespace n113 { template <class T> void f(T x) { auto g = [x, x] { }; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n114 { template <class T> void f(T x) { auto g = [=, x] { }; } } // expected-error {{'&' must precede a capture when the capture default is '='}}
namespace n115 { template <class T> void f(T x) { auto g = [&, &x] { }; } } // expected-error {{'&' cannot precede a capture when the capture default is '&'}}
namespace n117 { template <class T> void f(T x) { auto g = [f] { }; } } // expected-error {{'f' in capture list does not name a variable}}
namespace n118 { template <class T> void f(T x) { auto g = [T] { }; } } // expected-error {{'T' in capture list does not name a variable}}
namespace n119 { template <class T> void f(T x) { auto g = [gl] { }; } } // expected-error {{'gl' cannot be captured because it does not have automatic storage duration}}
namespace n120 { template <class T> void f(T x) { auto g = [&this] { }; } } // expected-error {{'this' cannot be captured by reference}}
namespace n121 { template <class... T> void f(T... x) { auto g = [x..., x...] { }; } } // expected-error {{'x' can appear only once in a capture list}}
namespace n122 { template <class... T> void f(T... x) { auto g = [&x..., y = 1] { }; } }
namespace n123 { template <class... T> void f(T... x) { auto g = [...x = x] { return sizeof...(x); }; } }
namespace n124 { template <class... T> void f(T... x) { auto g = [...x = x](auto... x) { }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n125 { int y = [x = [=] { return 0; }()] { return x; }(); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n126 { int y = [] { return [=] { return 0; }(); }(); }
namespace n128 { int f(int z = [=] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n129 { int f(int z = [&] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n130 { int f(int z = [] { return 0; }()); }
namespace n133 { void f() { int g(int z = [=] { return 0; }()); } }
namespace n135 { void f() { struct L { int m = [=] { return 0; }(); static int g(int z = [] { return 0; }()); }; } }
namespace n136 { void f() { static int m = [=] { return 0; }(); } }
namespace n137 { struct S { static inline int m = [=] { return 0; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n138 { struct S { static constexpr int m = [&] { return 0; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n139 { struct S { int m = [&] { return 0; }(); }; }
namespace n140 { struct S { int m : [=] { return 3; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n141 { struct S { int m; S() : m([=] { return 3; }()) {} }; }
namespace n142 { struct S { int m; S(); }; S::S() : m([=] { return 3; }()) {} }
namespace n143 { template <class T> int v = [=] { return 0; }(); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n144 { template <class T> struct S { static inline int m = [=] { return 0; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n145 { template <class T> struct S { int m = [=] { return 0; }(); }; }
namespace n147 { template <class T> int f(int z = [=] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n149 { decltype([] {}) d; }
namespace n150 { enum E { a = [=] { return 1; }() }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n151 { enum E { a = [] { return 1; }() }; }
namespace n155 { template <int N> struct I {}; I<[=] { return 1; }()> i; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n156 { template <int N = [=] { return 1; }()> struct I {}; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n157 { static_assert([=] { return true; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n158 { void f() { static_assert([=] { return true; }()); } }
namespace n159 { auto f() -> decltype([=] { return 1; }()) { return 1; } } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n160 { auto f() noexcept([=] { return true; }()) { return 1; } } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n161 { struct S { int k; auto f() -> decltype([=] { return 1; }()) { return 1; } }; }
namespace n162 { struct S { int k; auto f() noexcept([=] { return true; }()) { return 1; } }; }
namespace n163 { struct S { int k; [[no_unique_address]] int m = [this] { return 1; }(); }; }
namespace n164 { template <class T> concept C = requires { [=] { return 1; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n165 { template <class T> concept C = requires { [] { return 1; }(); }; }
namespace n167 { struct S { union { int u; }; void f() { auto g = [u] { return 1; }; } }; } // expected-error {{'u' in capture list does not name a variable}}
namespace n168 { struct S { int m; void f() { auto g = [&m] { return 1; }; } }; } // expected-error {{class member 'm' cannot appear in capture list as it is not a variable}}
namespace n169 { struct S { static int m; void f() { auto g = [m] { return 1; }; } }; } // expected-error {{'m' cannot be captured because it does not have automatic storage duration}}
namespace n170 { struct S { void m(); void f() { auto g = [m] { return 1; }; } }; } // expected-error {{'m' in capture list does not name a variable}}
namespace n171 { struct S { typedef int m; void f() { auto g = [m] { return 1; }; } }; } // expected-error {{'m' in capture list does not name a variable}}
namespace n172 { struct S { enum { m }; void f() { auto g = [m] { return 1; }; } }; } // expected-error {{'m' in capture list does not name a variable}}
namespace n173 { template <class T> struct S { int m; void f() { auto g = [m] { return 1; }; } }; } // expected-error {{class member 'm' cannot appear in capture list as it is not a variable}}
namespace n174 { void f() { enum { m }; auto g = [m] { return 1; }; } } // expected-error {{'m' in capture list does not name a variable}}
namespace n175 { void f() { thread_local int m; auto g = [m] { return 1; }; } } // expected-error {{'m' cannot be captured because it does not have automatic storage duration}}
namespace n176 { void f() { extern int m; auto g = [m] { return 1; }; } } // expected-error {{'m' cannot be captured because it does not have automatic storage duration}}
namespace n177 { void f() { int m = 0; auto g = [m] { auto h = [m] { return m; }; return h(); }; } }
namespace n179 { void f() { int m = 0; auto g = [] { auto h = [=] { return m; }; return h(); }; } } // expected-error {{variable 'm' cannot be implicitly captured in a lambda with no capture-default specified}}
namespace n180 { void f() { int m = 0; auto g = [=] { auto h = [] { return m; }; return h(); }; } } // expected-error {{variable 'm' cannot be implicitly captured in a lambda with no capture-default specified}}
namespace n181 { void f() { int m = 0; auto g = [m] { auto h = [&, m] { return m; }; return h(); }; } }
namespace n183 { void f() { int m = 0; struct L { void h() { auto g = [=] { return m; }; } }; } } // expected-error {{reference to local variable 'm' declared in enclosing function}}
namespace n184 { void f(int a[2]) { auto g = [a] { return a[0]; }; } }
namespace n185 { void f() { int a[2]{}; auto g = [a, &b = a, c = a] { return a[0] + b[0] + c[0]; }; } }
namespace n186 { void f() { auto g = [x{1}, y(2), z = 3, &w = gl] { return x + y + z + w; }; } }
namespace n187 { void f() { auto g = [x = {1}] { }; } } // expected-error {{cannot deduce type of initializer list because std::initializer_list was not found; include <initializer_list>}}
namespace n188 { void f() { auto g = [x = {}] { }; } } // expected-error {{cannot deduce type for lambda capture 'x' from initializer list}}
namespace n189 { void f() { auto g = [x{{1}}] { }; } } // expected-error {{cannot deduce type for lambda capture 'x' from nested initializer list}}
namespace n190 { void f() { auto g = [x({1})] { }; } } // expected-error {{cannot deduce type for lambda capture 'x' from parenthesized initializer list}}
namespace n191 { void f() { auto g = [x({1}, 2)] { }; } } // expected-error {{initializer for lambda capture 'x' contains multiple expressions}}
namespace n192 { void f() { auto g = [x = f] { x(); }; } }
namespace n193 { void h() { auto g = [x = nope] { }; } } // expected-error {{use of undeclared identifier 'nope'}}
namespace n196 { void h() { auto g = [&x = 1] { }; } } // expected-error {{non-const lvalue reference to type 'int' cannot bind to a temporary of type 'int'}}
namespace n197 { void h() { auto g = [&x = h] { }; } }
namespace n198 { void h() { auto g = [x = 1, 2] { }; } } // expected-error {{expected variable name or 'this' in lambda capture list}}
namespace n199 { void h() { auto g = [x(1, 2, 3)] { }; } } // expected-error {{initializer for lambda capture 'x' contains multiple expressions}}
namespace n200 { void h() { auto g = [&x{1, 2}] { }; } } // expected-error {{initializer for lambda capture 'x' contains multiple expressions}}
namespace n201 { void h() { auto g = [&x()] { }; } } // expected-error {{expected expression}}
namespace n202 { void h() { auto g = [&x{}] { }; } } // expected-error {{initializer missing for lambda capture 'x'}}
namespace n203 { template <class T> void h(T t) { auto g = [x{}, y(t, t), z{t, t}] { }; } } // expected-error {{initializer for lambda capture 'y' contains multiple expressions}} // expected-error {{initializer for lambda capture 'z' contains multiple expressions}} // expected-error {{initializer missing for lambda capture 'x'}}
namespace n204 { template <class T> void h(T t) { auto g = [x{t}, y(t), z = t, &w = t] { }; } }
namespace n205 { template <class... T> void h(T... t) { auto g = [x(t...)] { return x; }; } template void h(int); }
namespace n206 { template <class... T> void h(T... t) { auto g = [x(t...)] { return x; }; } template void h(int, int); } // expected-error {{initializer for}}
namespace n207 { template <class... T> void h(T... t) { auto g = [x(t...)] { return x; }; } template void h(); } // expected-error {{initializer}}
namespace n208 { template <class... T> void h(T... t) { auto g = [x{t...}] { return x; }; } template void h(int); }
namespace n210 { void f() { int x = 0; auto g = [x](int, int y, void (*q)(int x), auto z) { return x; }; } }
namespace n211 { void f() { int x = 0; auto g = [x]<class T, int N, template <class> class TT>(T, T y) { return x; }; } }
namespace n212 { void f() { int x = 0; auto g = [x]<class T, class x>(T, T y) { return 0; }; } } // expected-error {{declaration of 'x' shadows template parameter}}
namespace n213 { void f() { int x = 0; auto g = [&x]<class T, class x>(T, T y) { return 0; }; } } // expected-error {{declaration of 'x' shadows template parameter}}
namespace n214 { void f() { int x = 0; auto g = [x](this auto x) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n215 { void f() { int x = 0; auto g = [x](int x...) { return 0; }; } } // expected-error {{a lambda parameter cannot shadow an explicitly captured entity}}
namespace n217 { void f() { int x = 0; auto g = [&](int x) { return x; }; } }
namespace n218 { void f() { auto g = [](void) {}; auto h = [](void x) {}; } } // expected-error {{argument may not have 'void' type}}
namespace n219 { void f() { auto g = []() -> int { }; auto h = []() requires true {}; } } // expected-error {{non-templated function cannot have a requires clause}}
namespace n220 { void f() { auto g = [](auto a) requires true {}; g(1); } }
namespace n221 { void f(int x, decltype([&] { return 0; }) y); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n222 { void f(int x, decltype([&](decltype(x)) { return 0; }) y); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n223 { void f(decltype([&] { return 0; }) y); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n224 { void f(int x, int z = [&] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n225 { void f(int x, int (*z)[([&] { return 1; }())]); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n226 { template <class T> void f(T x, decltype([&] { return 0; }) y); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n227 { template <class T> void f(T x, T z = [&] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n228 { auto f(int x) -> decltype([&] { return 0; }); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n229 { auto f(int x) -> decltype([=] { return x; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n230 { auto f() -> decltype([=] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n231 { template <class T> auto f(T x) -> decltype([&] { return 0; }); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n232 { template <class T> auto f(T x) -> decltype([=] { return x; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n233 { template <class T> auto f() -> decltype([&] { return 0; }); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n234 { void f(int x) noexcept([&] { return true; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n236 { template <class T> void f(T x) noexcept([&] { return true; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n237 { template <class T> void f(T x) requires ([&] { return true; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n238 { template <class T> requires ([&] { return true; }()) void f(T x); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n239 { template <class T, int N = [&] { return 1; }()> void f(T x); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n240 { template <class T, class U = decltype([&] { return 1; }())> void f(T x); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n241 { template <class T> concept C = requires (T t) { [&] { return 1; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n242 { template <class T> concept C = [&] { return 1; }() == 1; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n243 { template <class T> void f(T x) requires requires { [&] { return true; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n245 { auto l = [](int x) -> decltype([&] { return 0; }()) { return 1; }; }
namespace n246 { auto l = [](int x) noexcept([&] { return true; }()) { return 1; }; }
namespace n249 { auto l = [x = 1]() -> decltype([&] { return x; }()) { return x; }; }
namespace n250 { auto l = [x = 1]() noexcept([&] { return true; }()) { return x; }; }
namespace n251 { auto l = [](int x) { return [&] { return x; }(); }; }
namespace n253 { auto l = [](auto x) requires ([&] { return true; }()) { }; }
namespace n255 { struct S { auto f(int x) -> decltype([&] { return 0; }); }; }
namespace n256 { struct S { void f(int x) noexcept([&] { return true; }()); }; }
namespace n257 { struct S { static void f(int x) noexcept([&] { return true; }()); }; }
namespace n258 { struct S { static auto f(int x) -> decltype([&] { return 0; }); }; }
namespace n259 { struct S { static auto f() -> decltype([&] { return 0; }); }; }
namespace n262 { struct S { decltype([&] { return 0; }) m; }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n263 { struct S { static_assert([&] { return true; }()); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n264 { struct S { using T = decltype([&] { return 0; }); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n266 { template <class T> struct S { static_assert([&] { return true; }()); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n267 { template <class T> struct S { using U = decltype([&] { return 0; }); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n268 { using T = decltype([&] { return 0; }); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n269 { template <class T> using U = decltype([&] { return T(); }); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n270 { alignas([&] { return 8; }()) int v; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n271 { int v[([&] { return 8; }())]; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n272 { bool b = requires { [&] { return 0; }(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n273 { int i = sizeof([&] { return 0; }); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n274 { int i = sizeof([&] { return 0; }()); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n275 { extern int e; int e = [&] { return 0; }(); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n276 { struct S { static int s; }; int S::s = [&] { return 0; }(); } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n277 { struct S { int f(); }; int S::f() { return [&] { return 0; }(); } }
namespace n278 { struct S { int f() noexcept([&] { return true; }()); }; int S::f() noexcept([&] { return true; }()) { return 0; } }
namespace n279 { struct S { static int f(); }; int S::f() { return [&] { return 0; }(); } }
namespace n280 { struct S { int f(int); }; auto S::f(int x) -> decltype([&] { return 0; }()) { return 0; } }
namespace n281 { struct S { static int f(int); }; auto S::f(int x) -> decltype([&] { return 0; }()) { return 0; } }
namespace n282 { void f(int n) { extern void g(int x, decltype([&] { return 0; }) y); } }
namespace n283 { struct S { operator decltype([&] { return 0; })*(); }; } // expected-error {{non-local lambda expression cannot have a capture-default}}
namespace n286 { struct S { S(); int m; }; S::S() : m([&] { return m; }()) {} }
namespace n287 { struct S { S(); int m; }; S::S() try : m([&] { return m; }()) {} catch (...) {} }
namespace n288 { void f(int n) { int a[n]; [a] {}; [&a] {}; [=] { return a[0]; }; } } // expected-error 2 {{variable-sized object may not be initialized}}
namespace n289 { void f(int n) { int a[n]; [] { return a[0]; }; } } // expected-error {{variable 'a' cannot be implicitly captured in a lambda with no capture-default specified}}
namespace n290 { struct S { int k = 3; int f = [&](auto z) { return z + k; }(1); }; }
namespace n291 { struct S { int k = 3; int f = [&](auto z) { return z + k; }(1); }; int g() { S s{1}; return s.f; } }

// decltype(auto) takes the declared type of a name, also of a reference to an object with static storage.
namespace declared_types_of_references {
struct S {} object;
void f() {
  S &lvalue = object;
  S &&rvalue = static_cast<S &&>(object);
  [=] { decltype(auto) r = lvalue; }(); // expected-error {{drops 'const' qualifier}}
  [=]() -> decltype(auto) { return lvalue; }(); // expected-error {{drops 'const' qualifier}}
  [&] { decltype(auto) r = rvalue; }(); // expected-error {{cannot bind to lvalue}}
  [=]() mutable { decltype(auto) r = lvalue; static_assert(__is_same(decltype(r), S &)); }();
  [=] { decltype(auto) r = (lvalue); static_assert(__is_same(decltype(r), const S &)); }();
}
} // namespace declared_types_of_references

// A structured binding is only a local entity if its variable is one.
namespace bindings {
struct P {
  int a, b;
};
P p();
auto [global, other] = p();
void f() {
  static auto [a, b] = p();
  auto [c, d] = p();
  auto l1 = [a] { return a; }; // expected-error {{'a' cannot be captured because it does not have automatic storage duration}}
  auto l2 = [&b] { return b; }; // expected-error {{'b' cannot be captured because it does not have automatic storage duration}}
  auto l3 = [global] { return global; }; // expected-error {{'global' cannot be captured because it does not have automatic storage duration}}
  auto l4 = [c, &d, x = a] { return a + c + d + x; };
}
} // namespace bindings

// A capture-default anywhere within a default member initializer, also in a template argument.
namespace member_initializers {
template <int N> struct Num { static constexpr int value = N; };
struct A {
  static constexpr int c = 2;
  int a = Num<[&] { return c; }()>::value, b = Num<[=] { return 3; }()>::value;
  static inline int d = Num<[&] { return 4; }()>::value; // expected-error {{non-local lambda expression cannot have a capture-default}}
};
static_assert(A().a == 2 && A().b == 3);
} // namespace member_initializers

// The types of aliases and the values of enumerators in a lambda are those of its copies.
namespace aliases_of_copies {
struct S {
  int member;
  void get();
  int get() const;
  void f() {
    [*this] {
      typedef decltype((member)) Member;
      static_assert(__is_same(Member, const int &));
      using Result = decltype(get());
      static_assert(__is_same(Result, int));
#ifdef __lamvil__ // clang takes the member of the S around the lambda.
      enum { is_const = __is_same(decltype((member)), const int &) };
      static_assert(is_const);
#endif
      [*this] mutable {
        typedef decltype((member)) Member;
        static_assert(__is_same(Member, int &));
      }();
    }();
  }
};
void f(int copy) {
  [copy] {
    [&] {
      typedef decltype((copy)) Copy;
      static_assert(__is_same(Copy, const int &));
    }();
    [&](auto) {
      using Copy = decltype((copy));
      static_assert(__is_same(Copy, const int &));
    }(1);
  }();
}
} // namespace aliases_of_copies
