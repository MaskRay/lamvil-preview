// RUN: %S/Inputs/verify.py %s -std=c++20
// What the arguments of template template parameters have to be.
template <class T>
concept C = sizeof(T) > 1;
template <class T>
concept D = C<T> && sizeof(T) > 2;
template <template <class> class P> struct S1 {}; // expected-error {{template argument for non-type template parameter must be an expression}}
template <template <int> class P> struct S2 {}; // expected-error {{template argument for template type parameter must be a type}}
template <template <class, class> class P> struct S3 {};
template <template <C> class P> struct S5 {};
template <template <class T>
            requires C<T>
          class P>
struct S6 {};
template <template <auto> class P> struct S7 {};
template <template <int...> class P> struct S8 {};
template <template <template <class> class> class P> struct S9 {}; // expected-error {{use of template template parameter 'template-parameter-0-0' requires template arguments}}
template <template <class T, T> class P> struct S10 {}; // expected-error {{template argument for template type parameter must be a type}}
template <class> struct A1 {};
template <int> struct A2 {};
template <class, class = int> struct A3 {};
template <class, class> struct A4 {};
template <class...> struct A5 {};
template <D> struct A6 {};
template <C> struct A7 {};
template <auto> struct A8 {};
template <long> struct A9 {};
template <template <class> class> struct A10 {};
template <template <int> class> struct A11 {}; // expected-error {{template argument for template type parameter must be a type}}
template <class T, T> struct A12 {};
template <class T> using L1 = T *;
template <int...> struct A13 {};
template <class T>
  requires D<T>
struct A14 {};
S1<A1> a1;
S1<A2> a2;
S1<A3> a3;
S1<A4> a4; // expected-error {{too few template arguments for class template 'A4}}
S1<A5> a5;
S1<A6> a6;
S1<A7> a7;
S1<L1> a8;
S2<A1> b1;
S2<A2> b2;
S2<A8> b3;
S2<A9> b4;
S2<A13> b5;
S3<A1> c1; // expected-error {{too many template arguments for class template 'A1}}
S3<A3> c2;
S3<A4> c3;
S3<A5> c4;
S5<A1> e1;
S5<A6> e2; // expected-error {{template template argument 'A6' is more constrained than template template parameter 'P}}
S5<A7> e3;
S5<A14> e4; // expected-error {{template template argument 'A14' is more constrained than template template parameter 'P}}
S6<A1> f1;
S6<A6> f2; // expected-error {{template template argument 'A6' is more constrained than template template parameter 'P}}
S6<A7> f3;
S6<A14> f4; // expected-error {{template template argument 'A14' is more constrained than template template parameter 'P}}
S7<A2> g1;
S7<A8> g2;
S8<A2> h1;
S8<A13> h2;
S8<A8> h3;
S9<A10> i1;
S9<A11> i2;
S9<A1> i3;
S10<A12> j1;
S10<A4> j2;
template <template <class> class P> void f(P<int>);
template <template <class> class P> void g();
void t() {
  f(A1<int>());
  f(A3<int>());
  f(A2<1>()); // expected-error {{no matching function for call to 'f}}
  g<A1>();
  g<A2>(); // expected-error {{no matching function for call to 'g}}
  g<A4>(); // expected-error {{no matching function for call to 'g}}
}
// A member of a nested class of the current instantiation.
template <template <class> class P> struct Apply { using type = P<int>; };
template <class T> struct Outer {
  struct Inner {
    template <class U> using Alias = U *;
    template <class U> struct Class {};
    struct Deep { template <class U> using Alias = T; };
  };
  using A = typename Apply<Inner::template Alias>::type;
  using C = typename Apply<Outer::Inner::template Class>::type;
  using D = typename Apply<Inner::Deep::template Alias>::type;
};
Outer<char>::A outer_alias = (int *)nullptr;
Outer<char>::C outer_class = Outer<char>::Inner::Class<int>();
Outer<char *>::D outer_deep = (char *)nullptr;
