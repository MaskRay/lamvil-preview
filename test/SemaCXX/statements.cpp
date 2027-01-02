// Statements.
// RUN: %S/Inputs/verify.py %s -std=c++20
struct S {
  int x;
  static int si;
  static void sm() {
    this->x; // expected-error {{invalid use of 'this' outside of a non-static member function}}
  }
};
struct NC {
  NC();
  NC(const NC &) = delete;
};
void v() { return 1; } // expected-error {{void function 'v' should not return a value}}
int i0() { return; } // expected-error {{non-void function 'i0' should return a value}}
void v2() { return v(); }
struct Ctor {
  Ctor() { return 1; } // expected-error {{constructor 'Ctor' should not return a value}}
  ~Ctor() { return 1; } // expected-error {{destructor '~Ctor' should not return a value}}
};
struct VoidCtor {
  VoidCtor() { return v(); } // expected-error {{constructor 'VoidCtor' must not return void expression}}
  VoidCtor(int) { return; }
};
template <class T> struct VoidDtor {
  ~VoidDtor() { return T(); } // expected-error {{destructor '~VoidDtor' must not return void expression}}
};
VoidDtor<void> void_dtor;
void sw(int i, long l, S s, double d, bool b) {
  switch (i) {
  case 1:
  case 1: // expected-error {{duplicate case value '1}}
    break;
  }
  switch (i) {
  default:
  default: // expected-error {{multiple default labels in one switch}}
    break;
  }
  switch (i) {
  case 1 ... 5: // expected-error {{duplicate case value '3}}
  case 3:
    break;
  }

  switch (d) {} // expected-error {{statement requires expression of integer type ('double' invalid)}}
  switch (i) {
  case i: // expected-error {{case value is not a constant expression}}
    break;
  }
  switch (i) {
  case 1.5: // expected-error {{conversion from 'double' to 'int' is not allowed in a converted constant expression}}
    break;
  }
  switch ((char)i) {
  case 1000:
    break;
  }
case 3:; // expected-error {{'case' statement not in switch statement}}
default:; // expected-error {{'default' statement not in switch statement}}
  break; // expected-error {{'break' statement not in loop or switch statement}}
  continue; // expected-error {{'continue' statement not in loop statement}}
  while (s) { // expected-error {{value of type 'S' is not contextually convertible to 'bool}}
  }
  for (; s;) { // expected-error {{value of type 'S' is not contextually convertible to 'bool}}
  }
  if (s) { // expected-error {{value of type 'S' is not contextually convertible to 'bool}}
  }
  if (int k = i; s) { // expected-error {{value of type 'S' is not contextually convertible to 'bool}}
  }
  do {
  } while (s); // expected-error {{value of type 'S' is not contextually convertible to 'bool}}
  goto nowhere; // expected-error {{use of undeclared label 'nowhere}}
lab:;
lab:; // expected-error {{redefinition of label 'lab}}
  switch (i) {
    int j = 2;
  case 1: // expected-error {{cannot jump from switch statement to this case label}}
    break;
  }
  switch (i) {
  case 0:
    S s2;
    break;
  case 1:
    int k = 3;
  case 2: // expected-error {{cannot jump from switch statement to this case label}}
    break;
  }
  goto over; // expected-error {{cannot jump from this goto statement to its label}}
  int z = 3;
over:;
  goto over2; // expected-error {{cannot jump from this goto statement to its label}}
  NC nc;
over2:;
  goto in; // expected-error {{cannot jump from this goto statement to its label}}
  try {
  in:;
  } catch (...) {
  }
  try {
    goto out;
  } catch (int) {
  out2:;
  }
  goto out2; // expected-error {{cannot jump from this goto statement to its label}}
out:;
  for (int q : i); // expected-error {{invalid range expression of type 'int'; no viable 'begin' function available}}

  int arr[3];
  for (double *q : arr); // expected-error {{cannot initialize a variable of type 'double *' with an lvalue of type 'int}}
  for (int &q : {1, 2}); // expected-error {{cannot deduce type of initializer list because std::initializer_list was not found; include <initializer_list>}}
  try {
  } catch (int) {
  } catch (int &) {
  }
  try {
  } catch (...) { // expected-error {{catch-all handler must come last}}
  } catch (int) {
  }
  try {
  } catch (int &&) { // expected-error {{cannot catch exceptions by rvalue reference}}
  }
  try {
  } catch (struct Inc) { // expected-error {{cannot catch incomplete type 'struct Inc}}
  }
  static_assert(false, "msg"); // expected-error {{static assertion failed: msg}}
  static_assert(i); // expected-error {{static assertion expression is not an integral constant expression}}
  return i; // expected-error {{void function 'sw' should not return a value}}
}
int dup(int a, int a); // expected-error {{redefinition of parameter 'a}}
void redecl() {
  int x;
  long x; // expected-error {{redefinition of 'x}}
  extern int si;
}
int g = v(); // expected-error {{cannot initialize a variable of type 'int' with an rvalue of type 'void}}
int noret() {
  if (int a = 1) {
    int a; // expected-error {{redefinition of 'a}}
  } else {
    int a; // expected-error {{redefinition of 'a}}
  }
  for (int b = 0;;) {
    int b; // expected-error {{redefinition of 'b}}
  }
  while (int c = 1) {
    int c; // expected-error {{redefinition of 'c}}
  }
}
  static int s;
constexpr int cv = g; // expected-error {{constexpr variable 'cv' must be initialized by a constant expression}}
const int cc; // expected-error {{default initialization of an object of const type 'const int}}
constexpr int cx; // expected-error {{constexpr variable 'cx' must be initialized by a constant expression}}
extern int ex = 3;
void loc() {
  extern int ex2 = 3; // expected-error {{declaration of block scope identifier with linkage cannot have an initializer}}
  static_assert(sizeof(int) == 3); // expected-error {{static assertion failed}}
  struct Text { constexpr const char *data() const { return ""; } constexpr int size() const { return 0; } } text; static_assert(true, text);
  struct NoData { int size() const; } message; static_assert(true, message); // expected-error {{'data()'}}
  thread_local int t;
  register int r; // expected-error {{ISO C++17 does not allow 'register' storage class specifier}}
  constexpr int q; // expected-error {{constexpr variable 'q' must be initialized by a constant expression}}
  const int w; // expected-error {{default initialization of an object of const type 'const int}}
  int &ref; // expected-error {{declaration of reference variable 'ref' requires an initializer}}
  auto a; // expected-error {{declaration of variable 'a' with deduced type 'auto' requires an initializer}}
  inline int in; // expected-error {{inline declaration of 'in' not allowed in block scope}}
  virtual int vi; // expected-error {{'virtual' can only appear on non-static member functions}}
  friend int fi; // expected-error {{'friend' used outside of class}}
  mutable int mu; // expected-error {{'mutable' can only be applied to member variables}}
  explicit int e; // expected-error {{'explicit' can only appear on non-static member functions}}
}
// Classes that a block only names.
void names() {
  struct Later *p;
  static_assert(sizeof(struct Never *) == 8);
  struct Later { int x; } l;
  p = &l;
  p->x = 1;
}
struct CtorTry {
  CtorTry() try {
    return;
  } catch (...) {
    auto f = [] { return 1; };
    struct L { void g() { return; } };
    try {} catch (...) { return; } // expected-error {{return in the catch of a function try block of a constructor is illegal}}
    return; // expected-error {{return in the catch of a function try block of a constructor is illegal}}
  }
  CtorTry(int) {
    try {} catch (...) { return; }
  }
  CtorTry(double);
  ~CtorTry() try {} catch (...) { return; }
};
CtorTry::CtorTry(double) try {} catch (...) {
  return; // expected-error {{return in the catch of a function try block of a constructor is illegal}}
}
template <class T> struct TmplCtorTry {
  TmplCtorTry() try {} catch (...) {
    return; // expected-error {{return in the catch of a function try block of a constructor is illegal}}
  }
};
namespace InitStmt {
int i;
enum class E {};
} // namespace InitStmt
void init_statements() {
  if (using T = int; T x = 1)
    ;
  for (using T = int; false;)
    ;
  if (using InitStmt::i; false) {} // expected-error {{expected '='}}
  if (using enum InitStmt::E; false) {} // expected-error {{expected '='}}
  for (using InitStmt::i; false;) {} // expected-error {{expected '='}}
  switch (using InitStmt::i; 0) { default: break; } // expected-error {{expected '='}}
}
void asm_strings() {
  asm(L""); // expected-error {{cannot use wide string literal in 'asm'}}
  asm(u8""); // expected-error {{cannot use unicode string literal in 'asm'}}
  asm("x"_s); // expected-error {{string literal with user-defined suffix cannot be used here}}
}
struct Incomplete;
extern Incomplete incomplete;
void asm_operands() {
  asm("" : : "m"(asm_strings));
  asm("" : : "m"(incomplete)); // expected-error {{dereference of pointer to incomplete type 'Incomplete'}}
}
void condition_types() {
  int a[2] = {1, 2};
  typedef int (&ref)[2];
  if (ref r = a) {}
  typedef int arr[2];
  if (arr x = {1, 2}) {} // expected-error {{an array type is not allowed here}}
  typedef void fn();
  if (fn cfn = 0) {} // expected-error {{a function type is not allowed here}}
  while (int cfn2() = 0) {} // expected-error {{a function type is not allowed here}}
}
int vla_len();
int local_vla_alias() {
  using A = int[vla_len()];
  typedef int B[vla_len()];
  A a;
  B b;
  auto f = [&] { return sizeof(A) + sizeof(B); };
  return sizeof(a) + sizeof(b) + f();
}
void vla_members(int n) {
  using A = int[n];
  struct S {
    A a;  // expected-error {{fields must have a constant size}}
    A *p; // expected-error {{fields must have a constant size}}
    A &r; // expected-error {{fields must have a constant size}}
  };
}
int local_vla_n;
void local_vla_in_class() {
  typedef int X[local_vla_n];
  struct Z {
    void g(X); // expected-error {{variably modified type}}
    X *h(); // expected-error {{function declaration cannot have variably modified type}}
    typedef X Y; // expected-error {{variably modified type}}
    int i = sizeof(X);
    void m() {
      X x; // expected-error {{variably modified type}}
      (void)sizeof(X); // expected-error {{variably modified type}}
      decltype(sizeof(X)) k = alignof(X);
      (void)k;
    }
  };
  X *fp(); // expected-error {{function declaration cannot have variably modified type}}
}

// The parameters of a function are not in its body, unless a body is around them.
namespace statement_expressions_in_headers {
void bound(int (&a)[({ 1; })]); // expected-error {{statement expression not allowed at file scope}}
void type(__typeof__(({ 1; })) x); // expected-error {{statement expression not allowed at file scope}}
void spec() noexcept(({ true; })); // expected-error {{statement expression not allowed at file scope}}
auto lambda = [](int a[({ 1; })]) {}; // expected-error {{statement expression not allowed at file scope}}
struct S {
  int v;
  S() : v(({ 1; })) {}
};
void local(int n) {
  void inner(int (&)[({ 1; })]);
}
} // namespace statement_expressions_in_headers

// Handlers.
struct OnlyDeclared;
void catchPointers() {
  try {
  } catch (OnlyDeclared *) { // expected-error {{cannot catch pointer to incomplete type 'OnlyDeclared'}}
  }
  try {
  } catch (OnlyDeclared (*)[2]) { // expected-error {{cannot catch pointer to incomplete type 'OnlyDeclared[2]'}}
  }
  try {
  } catch (OnlyDeclared **) {
  } catch (const void *) {
  }
}
// [basic.scope.block]/2
void tried(int i, int j, int k) try { // expected-note 3 {{previous definition is here}}
} catch (int j) { // expected-error {{redefinition of 'j'}}
} catch (char) {
  int i; // expected-error {{redefinition of 'i'}}
  { int k; }
} catch (...) {
  using k = int; // expected-error {{redefinition of 'k' as different kind of symbol}}
  for (int i = 0;;) { int j; }
}
void inner(int i) {
  try {
  } catch (...) {
    int i;
  }
}
// A local class of a function template, which is complete only in an instance.
template <class T> int catchLocal(T f) {
  struct Local { int i; };
  struct Thrower { void operator()() const { throw Local{1}; } };
  try {
    f(Thrower());
  } catch (const Local &l) {
    return l.i;
  } catch (Local *p) {
    return p->i;
  } catch (Local l) {
    return l.i;
  }
  return 0;
}
