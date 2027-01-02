// RUN: %S/Inputs/verify.py %s -std=c++20
// Variables whose type depends on no parameter of the template are checked before it is instantiated.
struct A { int i; void f(); };
template <class T> void members(int A::*pi, float A::*pf, void (A::*f)(), int (A::*g)(), int T::*open, A a) {
  pi = pf; // expected-error {{assigning to 'int A::*' from incompatible type 'float A::*'}}
  f = g; // expected-error {{assigning to 'void (A::*)()' from incompatible type 'int (A::*)()'}}
  int *p = a.*pi; // expected-error {{cannot initialize a variable of type 'int *'}}
  pi = &A::i, f = &A::f, pf = nullptr;
  open = pi, pi = open;
  int i = a.*pi;
  int T::*local = pi;
}
template <class T> void functions(void (*f)(int), int (*g)(), T (*open)(), void (*other)(T), int (&r)(int)) {
  f = g; // expected-error {{incompatible}}
  int *p = g(); // expected-error {{cannot initialize a variable of type 'int *'}}
  open = g, g = open, other = f, f = other;
  int i = g() + r(1);
}
template <class T, int N> void arrays(int (*a)[3], int (*b)[4], int (*open)[N]) {
  a = b; // expected-error {{incompatible}}
  int local[3], own[N];
  int *p = a; // expected-error {{cannot initialize a variable of type 'int *'}}
  a = &local, a = open, a = &own;
}
template <class T> int value() {
  int A::*const p = &A::i;
  int a[] = {1, 2, sizeof(T)};
  static_assert(sizeof(a) == 3 * sizeof(int));
  return A{1}.*p + a[2];
}
int instance = value<int>();

// Members of the class that the function is in.
struct B {
  int k;
  void f();
  void c() const;
  template <class U> U get();
};
struct Converts { operator int() const; };
template <class T> struct Members {
  B b, *pb, &rb;
  const int constant;
  mutable int changes;
  int n, array[3], bits : 3, (*function)(int), B::*pointer;
  Converts converts;
  T t, *pt;
  void wrong() {
    b.none; // expected-error {{no member named 'none' in 'B'}}
  }
  void wrong_reference() { rb.none; } // expected-error {{no member named 'none' in 'B'}}
  void wrong_conversion() { pb = 1.0; } // expected-error {{assigning to 'B *' from incompatible type 'double'}}
  void wrong_operand() { b + 1; } // expected-error {{invalid operands to binary expression}}
  void wrong_switch() { switch (b) {} } // expected-error {{statement requires expression of integer type ('B' invalid)}}
  void wrong_constant() { constant = 1; } // expected-error {{cannot assign}}
  void wrong_in_const() const { n = 1; } // expected-error {{cannot assign}}
  B wrong_result() { return n; } // expected-error {{no viable conversion}}
  void wrong_outside();
  static void wrong_static() { n = 1; } // expected-error {{invalid use of member 'n' in static member function}}
  struct Nested {
    B own;
    void wrong() { own.none; } // expected-error {{no member named 'none' in 'B'}}
  };
  Members(B &r) : b(), pb(&b), rb(r), constant(n), n(1) {}
  void right() const {
    static_assert(__is_same(decltype((n)), const int &) && __is_same(decltype((changes)), int &));
    changes = 1, pb->k = 2, rb.f(), b.c(), pb->get<T>();
  }
  int right() {
    static_assert(__is_same(decltype((n)), int &) && __is_same(decltype(b), B));
    b.f(), b.get<int>(), n = t, t = n, pt = &t, bits = n, function(array[1]);
    switch (converts) { case 1:; }
    [this] { b.f(), n++; }();
    [*this]() mutable { b.f(), n++; }();
    [&](auto x) { n += x; }(1);
    b.*pointer = constant;
    int n = this->n;
    return n;
  }
  friend int other(Members &x) { return x.n + x.b.k; }
};
template <class T> void Members<T>::wrong_outside() { b.none; } // expected-error {{no member named 'none' in 'B'}}
int use(B &b) {
  Members<int> m(b);
  static_cast<const Members<int> &>(m).right();
  return m.right() + other(m);
}

// - and ~ have no meaning for any T *.
template <class T> void unary(T *p, T **pp, T &r, T a[3], T *&rp, int T::*m, T (*f)(int), T t) {
  -p; // expected-error {{invalid argument type 'T *' to unary expression}}
  ~pp; // expected-error {{invalid argument type 'T **' to unary expression}}
  -(a); // expected-error {{invalid argument type 'T *' to unary expression}}
  -rp; // expected-error {{invalid argument type 'T *' to unary expression}}
  -m; // expected-error {{invalid argument type 'int T::*' to unary expression}}
  -f; // expected-error {{invalid argument type 'T (*)(int)' to unary expression}}
  -*pp; // expected-error {{invalid argument type 'T *' to unary expression}}
  -*p, ~**pp, -r, -a[1], +p, !p, -(p - p), -(long)p, -t, ~t, -f(1), -(t.*m);
}
template <class T> concept Negates = requires(T *p) { -p; }; // expected-error {{invalid argument type 'T *' to unary expression}}
template <class T> void unary_in_lambda() {
  [](auto *p) { ~p; }; // expected-error {{invalid argument type 'auto *' to unary expression}}
}
struct TwoIntegers {
  operator int();
  operator long();
};
void two_integers(TwoIntegers x) {
  switch (x) {} // expected-error {{multiple conversions from switch condition type 'TwoIntegers' to an integral or enumeration type}}
}

// The type of the condition is not known here, so nothing is converted to it.
template <class T> void unknownCondition(T x) {
  switch (x.f()) { case -1ul: case 1ul << 40: case 2.5: ; }
  switch (*x) { case -1ul: ; }
}
template <class T> void knownCondition(T x) {
  switch (x) { case -1ul: ; } // expected-error {{which cannot be narrowed to type 'int'}}
}
template void knownCondition(unsigned long);
template void knownCondition(int); // expected-note {{}}

// Functions of a system header that are not used, without the header.
inline __float128 absolute(__float128 x) { return __builtin_fabsf128(x); }
struct Limits { static constexpr __float128 signalingNaN() { return __builtin_nansf128(""); } };
static_assert(__builtin_fabsf128(-1) == 1 && Limits::signalingNaN() != 0);

// A member typedef of a type that depends on no parameter is that type in the template, also as a template argument.
template <class T> struct Holder { struct Inner { int i; }; };
template <class T> struct Typedefs {
  using N = double;
  using H = Holder<N>;
  struct Nested {
    template <class U> void f(U) {
      Holder<N>::Inner x{1};
      H::Inner y = x;
    }
  };
};
void typedefs(Typedefs<int>::Nested n) { n.f(0); }
// A class with a faulty argument has no second error for its members.
struct Operand {};
template <class T> struct Id {
  using type = Id;
  static int f();
  static int v;
};
template <class T> int faultyArguments(T) {
  Id<decltype(undeclared(Operand()))>::f(); // expected-error {{use of undeclared identifier 'undeclared'}}
  Id<decltype(Operand().absent)>::v = 1; // expected-error {{no member named 'absent' in 'Operand'}}
  Id<decltype(Operand() + 1)>::type::f(); // expected-error {{invalid operands to binary expression ('Operand' and 'int')}}
  return Id<Operand>::none; // expected-error {{no member named 'none' in 'Id<Operand>'}}
}
