// Operands, conversions and calls.
// RUN: %S/Inputs/verify.py %s -std=c++20
struct S {
  int x;
  void m();
  static void sm();
  int b : 3;
  ~S();
};
struct I;
enum E { A1 };
enum class F { B1 };
typedef int (*FP)(int);
int ri(int);
void pointers(int *p, char *c, S s, void *v, const int *cp, I *inc, int i, double d, E e, F f, FP fp, _Complex float cf) {
  __builtin_clear_padding(p), __builtin_clear_padding(&s);
  __builtin_clear_padding(cp); // expected-error {{read-only variable is not assignable}}
  __builtin_clear_padding((S *)v); // expected-error {{argument to __builtin_clear_padding must be a pointer to a trivially-copyable type ('S *' invalid)}}
  __builtin_prefetch(p, i); // expected-error {{argument to '__builtin_prefetch' must be a constant integer}}
  __builtin_prefetch(p, 2); // expected-error {{argument value 2 is outside the valid range [0, 1]}}
  __builtin_prefetch(p, 1, -1); // expected-error {{argument value -1 is outside the valid range [0, 3]}}
  __builtin_prefetch(p, 0, 3, 4); // expected-error {{too many arguments}}
  __builtin_prefetch(p, p); // expected-error {{cannot initialize a parameter of type 'int' with}}
  p > 0; // expected-error {{ordered comparison between pointer and zero ('int *' and 'int')}}
  p == 1; // expected-error {{comparison between pointer and integer ('int *' and 'int')}}
  p < c; // expected-error {{comparison of distinct pointer types ('int *' and 'char *')}}
  p == c; // expected-error {{comparison of distinct pointer types ('int *' and 'char *')}}
  p = cp; // expected-error {{assigning to 'int *' from 'const int *' discards qualifiers}}
  p = v; // expected-error {{assigning to 'int *' from incompatible type 'void *'}}
  p = c; // expected-error {{incompatible pointer types assigning to 'int *' from 'char *'}}
  i = p; // expected-error {{incompatible pointer to integer conversion assigning to 'int' from 'int *'}}
  p = i; // expected-error {{incompatible integer to pointer conversion assigning to 'int *' from 'int'}}
  c = "abc";
  char *t = "abc";
  float fl = cf; // expected-error {{implicit conversion from '_Complex float' to 'float' is not permitted in C++}}
  p + p; // expected-error {{invalid operands to binary expression ('int *' and 'int *')}}
  p * 2; // expected-error {{invalid operands to binary expression ('int *' and 'int')}}
  v + 1; // expected-error {{arithmetic on a pointer to void}}
  inc + 1; // expected-error {{arithmetic on a pointer to an incomplete type 'I'}}
  inc->x; // expected-error {{member access into incomplete type 'I'}}
  *v; // expected-error {{indirection not permitted on operand of type 'void *'}}
  *i; // expected-error {{indirection requires pointer operand ('int' invalid)}}
  &3; // expected-error {{cannot take the address of an rvalue of type 'int'}}
  &s.b; // expected-error {{address of bit-field requested}}
  !s; // expected-error {{invalid argument type 'S' to unary expression}}
  -s; // expected-error {{invalid argument type 'S' to unary expression}}
  ~d; // expected-error {{invalid argument type 'double' to unary expression}}
  d % 2; // expected-error {{invalid operands to binary expression ('double' and 'int')}}
  d << 1; // expected-error {{invalid operands to binary expression ('double' and 'int')}}
  i << d; // expected-error {{invalid operands to binary expression ('int' and 'double')}}
  s + 1; // expected-error {{invalid operands to binary expression ('S' and 'int')}}
  s == s; // expected-error {{invalid operands to binary expression ('S' and 'S')}}
  f + 1; // expected-error {{invalid operands to binary expression ('F' and 'int')}}
  f == 1; // expected-error {{invalid operands to binary expression ('F' and 'int')}}
  e = 1; // expected-error {{assigning to 'E' from incompatible type 'int'}}
  f = e; // expected-error {{assigning to 'F' from incompatible type 'E'}}
  i = f; // expected-error {{assigning to 'int' from incompatible type 'F'}}
  s(); // expected-error {{type 'S' does not provide a call operator}}
  i(); // expected-error {{called object type 'int' is not a function or function pointer}}
  s.y; // expected-error {{no member named 'y' in 'S'}}
  s->x; // expected-error {{member reference type 'S' is not a pointer; did you mean to use '.'?}}
  p.x; // expected-error {{member reference base type 'int *' is not a structure or union}}
  p->x; // expected-error {{member reference base type 'int' is not a structure or union}}
  i = {1, 2}; // expected-error {{excess elements in scalar initializer}}
  i = {1.5}; // expected-error {{in initializer list}}
  int j{1.5}; // expected-error {{in initializer list}}
  int k = {i, i}; // expected-error {{excess elements in scalar initializer}}
  3 = i; // expected-error {{expression is not assignable}}
  i + 1 = 2; // expected-error {{expression is not assignable}}
  cp[0] = 1; // expected-error {{read-only variable is not assignable}}
  ++3; // expected-error {{expression is not assignable}}
  ++s; // expected-error {{cannot increment value of type 'S'}}
  ++f; // expected-error {{cannot increment expression of enum type 'F'}}
  sizeof(void()); // expected-error {{invalid application of 'sizeof' to a function type}}
  sizeof(I); // expected-error {{invalid application of 'sizeof' to an incomplete type 'I'}}
  sizeof(s.b); // expected-error {{invalid application of 'sizeof' to bit-field}}
  alignof(I); // expected-error {{invalid application of 'alignof' to an incomplete type 'I'}}
  delete i; // expected-error {{cannot delete expression of type 'int'}}
  delete s; // expected-error {{cannot delete expression of type 'S'}}
  delete[] inc;
  new I; // expected-error {{incomplete type 'I'}}
  new int[d];
  new int(1, 2); // expected-error {{excess elements in scalar initializer}}
  new S(1);
  throw inc; // expected-error {{cannot throw pointer to object of incomplete type 'I'}}
  throw *inc; // expected-error {{cannot throw object of incomplete type 'I'}}
  s.m; // expected-error {{reference to non-static member function must be called}}
  (s.m); // expected-error {{reference to non-static member function must be called}}
  S::x; // expected-error {{invalid use of non-static data member 'x'}}
  &S::nope; // expected-error {{no member named 'nope' in 'S'}}
  ri(); // expected-error {{no matching function for call to 'ri'}}
  ri(1, 2); // expected-error {{no matching function for call to 'ri'}}
  ri(p); // expected-error {{no matching function for call to 'ri'}}
  fp(p); // expected-error {{cannot initialize a parameter of type 'int' with an lvalue of type 'int *'}}
  static_cast<int *>(c); // expected-error {{static_cast from 'char *' to 'int *' is not allowed}}
  static_cast<S>(1);
  reinterpret_cast<double>(i); // expected-error {{reinterpret_cast from 'int' to 'double' is not allowed}}
  reinterpret_cast<char>(p); // expected-error {{cast from pointer to smaller type 'char' loses information}}
  const_cast<int>(i); // expected-error {{const_cast to 'int', which is not a reference, pointer-to-object, or pointer-to-data-member}}
  const_cast<char *>(cp); // expected-error {{const_cast from 'const int *' to 'char *' is not allowed}}
  dynamic_cast<S &>(s);
  static_cast<int *>(cp); // expected-error {{static_cast from 'const int *' to 'int *' is not allowed}}
  reinterpret_cast<int *>(cp); // expected-error {{reinterpret_cast from 'const int *' to 'int *' casts away qualifiers}}
  // The qualifiers of an array are those of its elements.
  static_cast<const int (*)[2]>(static_cast<const void *>(cp));
  static_cast<int (*)[2]>(static_cast<const int (*)[2]>(nullptr)); // expected-error {{static_cast from 'const int (*)[2]' to 'int (*)[2]' is not allowed}}
  (S)1;
  int (i); // expected-error {{redefinition of 'i'}}
  i ? s : 1; // expected-error {{incompatible operand types ('S' and 'int')}}
  i ? p : c; // expected-error {{incompatible operand types ('int *' and 'char *')}}
  s ? 1 : 2; // expected-error {{value of type 'S' is not contextually convertible to 'bool'}}
  true ? ri : 3; // expected-error {{incompatible operand types ('int (*)(int)' and 'int')}}
  typeid(int); // expected-error {{you need to include <typeinfo>}}
  this; // expected-error {{invalid use of 'this' outside of a non-static member function}}
  noexcept(undefined); // expected-error {{use of undeclared identifier 'undefined'}}
  s, undefined2; // expected-error {{use of undeclared identifier 'undefined2'}}
  v == fp;
  p - c; // expected-error {{'int *' and 'char *' are not pointers to compatible types}}
  v - v; // expected-error {{arithmetic on}}
  inc - inc; // expected-error {{arithmetic on a pointer to an incomplete type 'I'}}
  i[i]; // expected-error {{subscripted value is not an array, pointer, or vector}}
  p[p]; // expected-error {{array subscript is not an integer}}
  p[d]; // expected-error {{array subscript is not an integer}}
  s[1]; // expected-error {{type 'S' does not provide a subscript operator}}
  int &r1 = 3; // expected-error {{non-const lvalue reference to type 'int' cannot bind to a temporary of type 'int'}}
  int &r2 = d; // expected-error {{non-const lvalue reference to type 'int' cannot bind to a value of unrelated type 'double'}}
  int &&r3 = i; // expected-error {{rvalue reference to type 'int' cannot bind to lvalue of type 'int'}}
  const int &r4; // expected-error {{declaration of reference variable 'r4' requires an initializer}}
  int &r5 = cp[0]; // expected-error {{binding reference of type 'int' to value of type 'const int' drops 'const' qualifier}}
  double &r6 = i; // expected-error {{non-const lvalue reference to type 'double' cannot bind to a value of unrelated type 'int'}}
  auto a1; // expected-error {{declaration of variable 'a1' with deduced type 'auto' requires an initializer}}
  auto a2 = {1, 2.0}; // expected-error {{deduced conflicting types ('int' vs 'double') for initializer list element type}}
  auto &&a6 = {1, 2.0}; // expected-error {{deduced conflicting types ('int' vs 'double') for initializer list element type}}
  for (int a7 : {0, 7L}) {} // expected-error {{deduced conflicting types ('int' vs 'long') for initializer list element type}}
  auto a8 = {{}, {}}; // expected-error {{cannot deduce actual type for variable}}
  auto a3 = ri, a4 = 1; // expected-error {{'auto' deduced as 'int (*)(int)' in declaration of 'a3' and deduced as 'int' in declaration of 'a4'}}
  auto *a5 = i; // expected-error {{variable 'a5' with type 'auto *' has incompatible initializer of type 'int'}}
  void vv; // expected-error {{variable has incomplete type 'void'}}
  I ii; // expected-error {{incomplete type 'I'}}
  S as[2] = {1, 2, 3};
  int ai[2] = {1, 2, 3}; // expected-error {{excess elements in array initializer}}
  int an[-1]; // expected-error {{declared as an array with a negative size}}
  int az[i];
  char ca[2] = "abc"; // expected-error {{initializer-string for char array is too long, array size is 2 but initializer has size 4 (including the null terminating character)}}
  extern int ae[];
  sizeof(ae); // expected-error {{invalid application of 'sizeof' to an incomplete type 'int[]'}}
}

struct Members {
  void f();
  int i;
};
auto cast_f = (void (Members::*)())&Members::f;
auto cast_i = const_cast<const int Members::*>(&Members::i);
auto cast_f2 = const_cast<void (Members::*)()>(&Members::f); // expected-error {{const_cast to 'void (Members::*)()', which is not a reference, pointer-to-object, or pointer-to-data-member}}
namespace bound_functions {
struct M { int f(); };
struct Any { template <class T> Any(T); };
void take(...);
void t(M m) {
  (m.*&M::f)();
  Any a = m.*&M::f; // expected-error {{reference to non-static member function must be called}}
  bool b = m.*&M::f; // expected-error {{reference to non-static member function must be called}}
  take(m.*&M::f); // expected-error {{reference to non-static member function must be called}}
  decltype(m.*&M::f) *c; // expected-error {{reference to non-static member function must be called}}
}
} // namespace bound_functions
namespace incomplete_diagnostics {
struct Inc;
Inc inc_fn();
void inc_param(Inc x) {} // expected-error {{variable has incomplete type}}
Inc inc_def() {} // expected-error {{incomplete result type}}
void use_inc() { inc_fn(); } // expected-error {{calling 'inc_fn' with incomplete return type}}
struct Complete {};
Complete ok_fn();
Complete ok_def(Complete x) { return ok_fn(); }
} // namespace incomplete_diagnostics
// Class arguments for "..." need a trivial copy constructor, move constructor and destructor; deleted ones can be trivial.
namespace variadic {
struct Copied {
  Copied(const Copied &);
};
struct Destroyed {
  ~Destroyed();
};
struct Deleted {
  template <class T> Deleted(const T &);
  Deleted(Deleted &) = delete;
};
struct AllDeleted {
  AllDeleted(const AllDeleted &) = delete;
};
struct Part {
  Copied c;
  Part(Part &&) = delete;
};
int take(int, ...);
template <class T> T make();
template <class T> T &object();
int a = take(1, make<Deleted>(), object<const Deleted>(), make<AllDeleted>());
int a2 = take(1, make<Part>());        // expected-error {{cannot pass object of non-trivial type 'variadic::Part' through variadic function}}
int b = take(1, object<Deleted>());   // expected-error {{call to deleted constructor of 'variadic::Deleted'}}
int c = take(1, object<Copied>());    // expected-error {{cannot pass object of non-trivial type 'variadic::Copied' through variadic function}}
int d = take(1, make<Destroyed>());   // expected-error {{cannot pass object of non-trivial type 'variadic::Destroyed' through variadic function}}
int e = take(1, object<AllDeleted>()); // expected-error {{call to deleted constructor of 'variadic::AllDeleted'}}
} // namespace variadic

// [expr.const.cast]/3: the bounds of arrays have to be the same, also if one is unknown.
namespace const_casts {
int a[2];
const int (&unbounded)[] = a;
auto b = const_cast<const int (*)[2]>(&a);
auto c = const_cast<int (*)[]>(&unbounded);
auto d = const_cast<int (*)[2]>(&unbounded); // expected-error {{is not allowed}}
auto &e = const_cast<const int (&)[]>(a);    // expected-error {{is not allowed}}
auto f = (int (*)[2])&unbounded;
template <class T, class U> concept Casts = requires(U u) { const_cast<T>(u); };
static_assert(Casts<int (*)[2], const int (*)[2]> && !Casts<int (*)[2], const int (*)[]>);
} // namespace const_casts
// Only a call and &A::f can name a non-static member function, also in decltype.
struct NamedFunctions { void f(); static void g(); };
decltype(NamedFunctions::f) *named_f; // expected-error {{non-static member function}}
decltype(NamedFunctions().f) *accessed_f; // expected-error {{non-static member function}}
decltype(NamedFunctions::g) *named_g = NamedFunctions::g;
decltype(&NamedFunctions::f) pointer_to_f = &NamedFunctions::f;
template <class T> long namesFunction(decltype(T::f) *);
template <class T> char namesFunction(...);
static_assert(sizeof(namesFunction<NamedFunctions>(nullptr)) == 1);
