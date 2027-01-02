// Names, most of them qualified, that nothing declares
// RUN: %S/Inputs/verify.py %s -std=c++20
namespace n {
int v;
struct M {
  struct I {};
};
template <class T> struct TT {};
} // namespace n
template <class T> struct S {
  struct In {};
};
// The first part of the name that nothing declares, and what is in front of it.
n::Apple<int> a1; // expected-error {{no template named 'Apple' in namespace 'n'}}
n::M::Birch<int> a2; // expected-error {{no template named 'Birch' in 'n::M'}}
S<int>::Cedar<int> a3; // expected-error {{no template named 'Cedar' in 'S<int>'}}
n::Daisy a4; // expected-error {{no type named 'Daisy' in namespace 'n'}}
n::M::Elmwood a5; // expected-error {{no type named 'Elmwood' in 'n::M'}}
n::M::I::Falcon a6; // expected-error {{no type named 'Falcon' in 'n::M::I'}}
::Garnet a7; // expected-error {{no type named 'Garnet' in the global namespace}}
::Hazel<int> a8; // expected-error {{no template named 'Hazel' in the global namespace}}
n::v::type a9; // expected-error {{'v' is not a class, namespace, or enumeration}}
n::Indigo::type b1; // expected-error {{no member named 'Indigo' in namespace 'n'}}
typedef n::Jasmin<int> b2; // expected-error {{no template named 'Jasmin' in namespace 'n'}}
struct Kestrel : n::Lemon<int> {}; // expected-error {{unknown template name 'Lemon'}}
S<n::Mango> b3; // expected-error {{no member named 'Mango' in namespace 'n'}}
S<Nectar> b4; // expected-error {{use of undeclared identifier 'Nectar'}}
S<Opal<int>::type> b5; // expected-error {{no template named 'Opal'}}
template <class T> struct U {
  n::Pepper<T> a; // expected-error {{no template named 'Pepper' in namespace 'n'}}
  Quartz<T> b; // expected-error {{no template named 'Quartz'}}
  Raven<T>::type c; // expected-error {{no template named 'Raven'}}
  typename Saffron<T>::type d; // expected-error {{no template named 'Saffron'}}
};
void f() {
  n::Tulip::g(); // expected-error {{no member named 'Tulip' in namespace 'n'}}
  n::v::g(); // expected-error {{'v' is not a class, namespace, or enumeration}}
  n::Umbra x; // expected-error {{no type named 'Umbra' in namespace 'n'}}
  ::Velvet::g(); // expected-error {{no member named 'Velvet' in the global namespace}}
  ::Walnut(); // expected-error {{no member named 'Walnut' in the global namespace}}
  int i = n::Xenon; // expected-error {{no member named 'Xenon' in namespace 'n'}}
}
void n::Yarrow::g() {} // expected-error {{no member named 'Yarrow' in namespace 'n'}}
template <class T> void S<T>::Zephyr::g() {} // expected-error {{no member named 'Zephyr' in 'S<T>'}}
template <class T> int S<T>::Amber::x = 1; // expected-error {{no member named 'Amber' in 'S<T>'}}
template <class T> S<T>::Basil::Basil() {} // expected-error {{no member named 'Basil' in 'S<T>'}}
template <class T> auto Coral<T>::g() -> int {} // expected-error {{no template named 'Coral'}}
template <class T> template <class U> void Dahlia<T>::g(U) {} // expected-error {{no template named 'Dahlia'}}
template <class T> Ember<T>::operator int() { return 1; } // expected-error {{no template named 'Ember'}}
// Heads of classes.
struct Fennel<int> *c1; // expected-error {{explicit specialization of undeclared template struct 'Fennel'}}
struct Ginger<int>; // expected-error {{explicit specialization of undeclared template struct 'Ginger'}}
class Hickory<int> {}; // expected-error {{explicit specialization of undeclared template class 'Hickory'}}
struct n::Iris<int> *c2; // expected-error {{explicit specialization of non-template struct 'Iris'}} // expected-error {{no struct named 'Iris' in namespace 'n'}}
template <class T> struct Juniper<T> *c3; // expected-error {{explicit specialization of undeclared template struct 'Juniper'}}
template <> struct Koala<int>; // expected-error {{explicit specialization of undeclared template struct 'Koala'}}
struct Lilac<int>::K *c4; // expected-error {{no template named 'Lilac'}}
struct n::Maple *c5; // expected-error {{no struct named 'Maple' in namespace 'n'}}
union n::Nutmeg {}; // expected-error {{no union named 'Nutmeg' in namespace 'n'}}
template <class T> struct S<T>::Olive {}; // expected-error {{no struct named 'Olive' in 'S<T>'}}
// An alias whose type has an error is not declared.
using d1 = Poppy<int>; // expected-error {{no template named 'Poppy'}}
d1 d2; // expected-error {{unknown type name 'd1'}}
template <class T> using d3 = n::Quince<T>; // expected-error {{no template named 'Quince' in namespace 'n'}}
d3<int> d4; // expected-error {{no template named 'd3'}}
// What other declarations with errors name can still be reported.
struct n::Rowan::K {}; // expected-error {{no member named 'Rowan' in namespace 'n'}}
n::Sequoia<int> e1; // expected-error {{no template named 'Sequoia' in namespace 'n'}}
template <class T> void Teak<T>::g() {} // expected-error {{no template named 'Teak'}}
template <class T> void S<T>::Willow::g() {} // expected-error {{no member named 'Willow' in 'S<T>'}}
int after() { return n::v; }
// The types of the arguments do not find a qualified name.
template <class T> concept Ylang = requires (T t) { n::Yarrow(t); }; // expected-error {{no member named 'Yarrow' in namespace 'n'}}
template <class T> auto y1(T t) -> decltype(::Yew(t)); // expected-error {{no member named 'Yew' in the global namespace}}
template <class T> constexpr bool y2 = sizeof(n::M::Yucca(T())) == 1; // expected-error {{no member named 'Yucca' in 'n::M'}}
template <class T> concept Zinnia = requires (T t) { zest(t); };

// A class without a definition has no members to look for.
template <class T> struct Undefined;
template <class T> struct Undefined<T *> {};
struct Incomplete;
using AliasOfUndefined = Undefined<int>;
int undefined1 = Undefined<int>::value; // expected-error {{implicit instantiation of undefined template 'Undefined<int>'}}
int undefined2 = AliasOfUndefined::value; // expected-error {{implicit instantiation of undefined template 'Undefined<int>'}}
int undefined3 = sizeof(typename Undefined<char>::type); // expected-error {{implicit instantiation of undefined template 'Undefined<char>'}}
int undefined4 = Incomplete::value; // expected-error {{incomplete type 'Incomplete' named in nested name specifier}}
int defined = Undefined<int *>::value; // expected-error {{no member named 'value' in 'Undefined<int *>'}}
template <class T> int inTemplate(T) {
  Incomplete::f(); // expected-error {{incomplete type 'Incomplete' named in nested name specifier}}
  Undefined<T>::f(); // expected-error {{implicit instantiation of undefined template 'Undefined<long>'}}
  return Undefined<int>::f(); // expected-error {{implicit instantiation of undefined template 'Undefined<int>'}}
}
int instance = inTemplate(1L); // expected-note {{in instantiation of function template specialization 'inTemplate<long>' requested here}}
struct Unfinished {
  int i = Unfinished::value; // expected-error {{no member named 'value' in 'Unfinished'}}
};
template <class T> char noMember(...);
template <class T> int noMember(typename Undefined<T>::type *);
static_assert(sizeof(noMember<int>(0)) == 1);
// Nothing is found in Typing<int> while the type of its member is computed, which is no error.
template <class...> using Void = void;
template <class T, class = void> struct Pick { using type = char; };
template <class T> struct Pick<T, Void<typename T::later>> { using type = long; };
template <class T> struct Typing {
  using type = typename Pick<Typing>::type;
  static_assert(sizeof(type) == 1);
  int i;
};
Typing<int>::type typing;
template <class T> auto has(int) -> decltype(T::nope, 1L) { return 1; }
template <class T> char has(...) { return 2; }
template <class T> struct TypingFunction {
  template <class U = TypingFunction> static auto f() -> decltype(has<U>(0)) { return 0; }
  int array[sizeof(f())];
  using type = decltype(f());
};
TypingFunction<int>::type typing_function;
