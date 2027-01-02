// The parser goes on behind an error, and what follows from one has no message of its own.
// RUN: %S/Inputs/verify.py %s -std=c++20
Unknown a; // expected-error {{unknown type name 'Unknown'}}
int use_a = a + a.b + f(a);
int f(int, Unknown u) { return u.x; } // expected-error {{unknown type name 'Unknown'}}
int second = undeclared; // expected-error {{use of undeclared identifier 'undeclared'}}
int third = second;

int statements(int n) {
  int x = first(n); // expected-error {{use of undeclared identifier 'first'}}
  x += n;
  auto y = missing; // expected-error {{use of undeclared identifier 'missing'}}
  y.z();
  for (auto e : y)
    e.f();
  if (y > 1)
    return gone; // expected-error {{use of undeclared identifier 'gone'}}
  x = n + // the operand is behind this
      absent; // expected-error {{use of undeclared identifier 'absent'}}
  n = 1 // expected-error {{expected ';'}}
  return x
} // expected-error@-1 {{expected ';'}}

struct NoSemicolon {
  int m;
} // expected-error {{expected ';' after struct}}
static int behind;
enum Colors { red } // expected-error {{expected ';' after enum}}
Colors color = red;
struct Declares {} static no_error;
struct NewLine {}
typedef Named;
Named named;
namespace qualified_after_tag {
struct Tag {
  Tag(int);
};
struct ValidQualified;
namespace inner {
extern ValidQualified val;
}
int arg;
enum MissingBeforeGlobal {} // expected-error {{expected ';' after enum}}
::NoSemicolon after_enum;
struct ValidQualified {
  ValidQualified(int);
}
inner::val(arg);
struct InClass {
  struct Inner1 {} // expected-error {{expected ';' after struct}}
  static Tag ms1;
  struct Inner2 {}
  static Inner1;
  struct Inner3 {} // expected-error {{expected ';' after struct}}
  static Tag *p;
};
} // namespace qualified_after_tag

struct Members {
  Unknown m; // expected-error {{unknown type name 'Unknown'}}
  int Members(int); // expected-error {{constructor cannot have a return type}}
  volatile Members(long); // expected-error {{constructor cannot have a return type}}
  int ~Members(); // expected-error {{destructor cannot have a return type}}
  *&Members(char); // expected-error {{invalid constructor declaration}}
  void g() { nothing(); } // expected-error {{use of undeclared identifier 'nothing'}}
  int h() { return m + k; }
  int k = never; // expected-error {{use of undeclared identifier 'never'}}
};
int use_members(Members &s) { return s.m + s.k; }
int use_missing(Members &s) { return s.other; } // expected-error {{no member named 'other' in 'Members'}}

struct Own : Own {}; // expected-error {{base class has incomplete type}}
template <class T> struct Bases {
  struct B : B {};          // expected-error {{base class has incomplete type}}
  template <class U> struct C : C<U> {}; // expected-error {{base class has incomplete type}}
  struct D : Bases {};      // expected-error {{base class has incomplete type}}
  struct E;
  struct F : E {};
  struct E : F {};
};

template <class T> int in_template(T t) {
  auto x = lost; // expected-error {{use of undeclared identifier 'lost'}}
  t.f(x);
  T::g(x + t);
  return wrong; // expected-error {{use of undeclared identifier 'wrong'}}
}
template <class... T> void no_pack(T... t) {
  (1 + ...); // expected-error {{pack expansion does not contain any unexpanded parameter packs}}
  ([] {}(), ...); // expected-error {{pack expansion does not contain any unexpanded parameter packs}}
}
int instances = in_template(1) + in_template(second);

void nested() {
  namespace n { int i; } // expected-error {{namespaces can only be defined in global or namespace scope}}
  behind = 1;
  behind = last; // expected-error {{use of undeclared identifier 'last'}}
}

void take(void (*)(int));
Unknown overloaded(int); // expected-error {{unknown type name 'Unknown'}}
void overloaded(int);
void take_overloaded() { take(overloaded); }

struct NotPure {
  virtual void f() = ]; // expected-error {{expected expression}}
  virtual void g() = ; // expected-error {{expected expression}}
  virtual void h() = 1; // expected-error {{initializer on function does not look like a pure-specifier}}
};

// What a declaration with an error declares, and where the next one begins.
void in_block() {
  int inner() { return 1; } // expected-error {{function definition is not allowed here}}
  inner(); // expected-error {{use of undeclared identifier 'inner'}}
  template <class T> struct Q {}; // expected-error {{templates can only be declared in namespace or class scope}}
  Q<int> q; // expected-error {{no template named 'Q'}}
  Unknown u; // expected-error {{unknown type name 'Unknown'}}
  Unknown<int> w = 1; // expected-error {{no template named 'Unknown'}}
  u.x(), w, q;
  static i = 4; // expected-error {{a type specifier is required for all declarations}}
  i++;
}
auto no_body() // expected-error@+1 {{expected function body after function declarator}}
  return 1;
int no_semicolon(int) // expected-error {{expected ';' after top level declarator}}
int behind_it;
static no_type = 3; // expected-error {{a type specifier is required for all declarations}}
no_result(int x) { return x; } // expected-error {{a type specifier is required for all declarations}}
int uses = behind_it + no_type + no_result(1);

struct Semicolons {
  int a{} // expected-error {{expected ';' at end of declaration list}}
  int b[2]{};
  int m() // expected-error {{expected ';'}}
    return 1;
  public int c; // expected-error {{expected ':'}}
};
int members = Semicolons().b[0] + Semicolons().m() + Semicolons().c;

// Only annotations can stand behind an access specifier.
struct Annotated {
  public __attribute__((annotate("qt_signal"), __annotate__("y"))): int a;
  protected __attribute__((unused)): int b; // expected-error {{access specifier can only have annotation attributes}}
};
int annotated = Annotated().a;

int not_closed(int a; // expected-error {{expected ')'}}
void brackets(int x) {
  int i = not_closed(x; // expected-error {{expected ')'}}
  int j = not_closed(x y); // expected-error {{expected ')'}}
  if (x { i = j; } // expected-error {{expected ')'}}
    i = 2;
  int q[3; // expected-error {{expected ']'}}
  q[1] = not_closed(i));  // expected-error {{extraneous ')' before ';'}}
  i = (x + 1; // expected-error {{expected ')'}}
  i = not_closed(i + ), missing; // expected-error {{expected expression}} expected-error {{use of undeclared identifier 'missing'}}
}

template <typename int, class U> struct Params1 { U u; }; // expected-error {{expected a qualified name after 'typename'}} expected-error {{expected ',' or '>' in template-parameter-list}} expected-error {{expected unqualified-id}}
Params1<int, int> params1; // expected-error {{no template named 'Params1'}}
template <typename T,, typename U> struct Params2 { T t; U u; }; // expected-error {{expected template parameter}}
Params2<int, int> params2;
template <typename T typename U> struct Params3 { T t; }; // expected-error {{expected ',' or '>' in template-parameter-list}}
Params3<int> params3;
template <class T, int 3> struct Params4 { // expected-error {{expected ',' or '>' in template-parameter-list}}
  T t[P]; // expected-error {{use of undeclared identifier 'P'}}
};

using NoTemplate = typename Unknown<int>::type; // expected-error {{no template named 'Unknown'}}
int v __attribute__((("x", 1))) = 2; // expected-error {{expected ')'}}
struct [[gnu::aligned(unknown)]] Aligned { int i; }; // expected-error {{use of undeclared identifier 'unknown'}}
int attributes = v + Aligned().i;

namespace cut {
struct A { // expected-error {{missing '}' at end of definition of '}}
  int i;
  void f() {}
namespace {
struct C { int k; };
}
int u = A().i + C().k;
} // namespace cut
} // expected-error {{extraneous closing brace ('}')}}
int last_one = never_declared; // expected-error {{use of undeclared identifier 'never_declared'}}

enum Values {
  value1 = none1, // expected-error {{use of undeclared identifier 'none1'}}
  value2
  value3, // expected-error@-1 {{missing ',' between enumerators}}
  value4
};
int values[value4 + value3 + value2];
int by_keyword(int *int, int k) { // expected-error {{invalid parameter name: 'int' is a keyword}}
  return k + none2;                // expected-error {{use of undeclared identifier 'none2'}}
}
struct NoBody // expected-error {{expected ';' after struct}}
extern int behind_no_body;
int use_behind = behind_no_body;
template <> struct Undeclared<int> { // expected-error {{explicit specialization of undeclared template struct 'Undeclared'}}
  none3 m;                           // expected-error {{unknown type name 'none3'}}
};
template <class T> struct Pair3 { T t; };
Pair3<none4> pair3; // expected-error {{use of undeclared identifier 'none4'}}
int use_pair3 = Pair3<int>().t + none6; // expected-error {{use of undeclared identifier 'none6'}}

struct WithMember { int m; };
// What a function with an error uses is checked, too.
template <class T> int instance(T t) {
  typename T::type x = t.m; // expected-error {{no type named 'type' in 'WithMember'}}
  x.f();
  return x + t.k;
}
template <class T> int other_instance(T t) {
  t.f(); // expected-error {{member reference base type 'int' is not a structure or union}}
  return t.g(); // expected-error {{member reference base type 'int' is not a structure or union}}
}
int use_instances() {
  instance(WithMember()); // expected-note {{in instantiation}}
  other_instance(1); // expected-note {{in instantiation}}
  return none7;      // expected-error {{use of undeclared identifier 'none7'}}
}

// A class with an error in a member can be used wrongly, too.
struct OneBad {
  none8 m; // expected-error {{unknown type name 'none8'}}
  int k;
};
int use_one_bad(OneBad b, OneBad *p) {
  b + 1;       // expected-error {{invalid operands to binary expression ('OneBad' and 'int')}}
  b[0] = 1;    // expected-error {{type 'OneBad' does not provide a subscript operator}}
  int i = p;   // expected-error {{cannot initialize a variable of type 'int' with an}}
  p->no = 1;   // expected-error {{no member named 'no' in 'OneBad'}}
  return p->m + b.k;
}

// Each member of a constructor can have an error, and then the body.
struct NeedsInt { NeedsInt(int); };
struct Deleted { Deleted() = delete; }; // expected-note {{explicitly marked deleted here}}
struct ManyMembers : NeedsInt, Deleted {
  int *p, *q;
  const int c;
  ManyMembers() // expected-error {{call to deleted constructor of 'Deleted'}} expected-error {{must explicitly initialize the const member 'c'}}
      : NeedsInt(1), p(1.5), // expected-error {{'int *' with an rvalue of type 'double'}}
        q(2.5) { // expected-error {{'int *' with an rvalue of type 'double'}}
    int *t = 3.5; // expected-error {{cannot initialize a variable of type 'int *'}}
  }
  // What else has no initializer is not known.
  ManyMembers(int)
      : none9(1), // expected-error {{member initializer 'none9' does not name a non-static data member or base class}}
        q(1.5) {} // expected-error {{'int *' with an rvalue of type 'double'}}
  ManyMembers(char)
      : p(none10) {} // expected-error {{use of undeclared identifier 'none10'}}
};
int value_of_statements(int f) {
  if (({ f = 0; if (f) break; })) // expected-error {{'break' statement not in loop or switch statement}}
    return 2;
  return 1;
}

// A function template can have the name of a class, but a concept cannot.
struct Shared {
  static int i;
};
template <class T> int Shared() { return Shared::i; }
template <class T> concept Shared = true; // expected-error {{redefinition of 'Shared'}}

// Calls in templates that nothing instantiates. The type of an argument can have a friend with the name.
struct WithFriend {
  friend void hidden(WithFriend);
};
template <class T> struct Calls {
  int in_base();
  void f(T t, int n, WithFriend w) {
    none11(); // expected-error {{use of undeclared identifier 'none11'}}
    none12(1, -n, nullptr, sizeof(T)); // expected-error {{use of undeclared identifier 'none12'}}
    unknown(t);
    unknown(T());
    hidden(w);
    later();
  }
  void later();
};
template <class T> struct DerivedCalls : Calls<T> {
  int f() { return in_base(); } // expected-error {{use of undeclared identifier 'in_base'}}
  int g() { return this->in_base(); }
};
namespace braced_recovery {
struct S { int a[2]; };
template <S s> int f() { return s.a[0]; }
int g() {
  return f<S{{1}}>() + f<S{{1,, 2}}>(); // expected-error {{expected expression}}
}
int h() {
  return S{1}.a[0] + S{2}.a[0] + ; // expected-error {{expected expression}}
}
} // namespace braced_recovery
namespace variadic_operators {
struct E {
  int operator()(int, ...) const { return 1; }
  friend int operator-(E, E) { return 2; }
};
void operator+(E, ...) {} // expected-error {{overloaded 'operator+' cannot be variadic}}
bool operator==(E, E, ...); // expected-error {{overloaded 'operator==' cannot be variadic}}
int use(E a, E b) {
  a + b;
  (void)(a == b);
  return a(1, 2) + (a - b);
}
} // namespace variadic_operators
namespace switch_colons {
int f(int x) {
  switch (x) {
  case 0:
    return 0;
  case 1 // expected-error {{expected ':' after 'case'}}
    return 1;
  case 2; // expected-error {{expected ':' after 'case'}}
    return 2;
  case 3 // expected-error {{expected ':' after 'case'}}
  case 3: // expected-error {{duplicate case value '3'}}
    return 3;
  default // expected-error {{expected ':' after 'default'}}
    return 4;
  }
}
int ok(int x) {
  switch (x) {
  case 0:
  case 1:
    return x;
  default:
    return -1;
  }
}
void broken_conditions() {
  switch (1 + ) // expected-error {{expected expression}}
    case bad_case: ; // expected-error {{use of undeclared identifier 'bad_case'}}
  if (1 + ) // expected-error {{expected expression}}
    bad_if(); // expected-error {{use of undeclared identifier 'bad_if'}}
  while (1 + ) // expected-error {{expected expression}}
    bad_while(); // expected-error {{use of undeclared identifier 'bad_while'}}
  switch (int x = 1) {
  case 1:
    break;
  }
  if (int x = 1)
    (void)x;
  while (int x = 0)
    (void)x;
}
void stacked_cases(int n) {
  switch (n) {
  case (int)4.4e9: // expected-error {{case value is not a constant expression}}
  case 1:
  case 1: // expected-error {{duplicate case value '1'}}
  case 2:
  case 2: // expected-error {{duplicate case value '2'}}
  case (int)(float)1e300: // expected-error {{case value is not a constant expression}}
  case missing_case: // expected-error {{use of undeclared identifier 'missing_case'}}
  default:
  default: // expected-error {{multiple default labels in one switch}}
    break;
  }
  switch (n) {
  case 0:
  case 1:
  default:
    break;
  }
}
} // namespace switch_colons
namespace unknown_type_declarator {
UnknownPtr (*p)[]; // expected-error {{unknown type name 'UnknownPtr'}}
extern UnknownRef (&r)[2]; // expected-error {{unknown type name 'UnknownRef'}}
static missing_ret(4); // expected-error {{a type specifier is required for all declarations}}
int (*ok_ptr)[2];
void bad_qualified() {
  ::; // expected-error {{expected unqualified-id}}
}
struct AnonBitFieldTail {
  int s : 3 = 1, : 0 = 2, ; // expected-error {{anonymous bit-field cannot have a default member initializer}} expected-error {{expected}}
};
} // namespace unknown_type_declarator
void *operator new(unsigned long) noexcept(false);
void operator delete(void *) noexcept(noexcept(missing_del_noexcept)); // expected-error {{use of undeclared identifier 'missing_del_noexcept'}}
namespace member_kind_mismatch {
template <class T> struct U {
  struct M {
    enum E : int;
    struct E {}; // expected-error {{use of 'E' with tag type that does not match previous declaration}}
  };
};
template struct U<int>::M;
} // namespace member_kind_mismatch

// A variable of a type that is not declared is declared, also if clang takes the statement for an expression.
#ifdef __lamvil__
namespace qualified {
template <class T> struct Known {};
int variables(int n) {
  qualified::Absent simple; // expected-error {{no type named 'Absent' in namespace 'qualified'}}
  qualified::Absent2<int> of_template; // expected-error {{no member named 'Absent2' in namespace 'qualified'}}
  qualified::Absent3<int> *pointer = &n; // expected-error {{no member named 'Absent3' in namespace 'qualified'}}
  qualified::Known<int>::Absent4 initialized(n); // expected-error {{no type named 'Absent4' in 'qualified::Known<int>'}}
  return simple + of_template.size() + *pointer + initialized;
}
} // namespace qualified
namespace constants {
constexpr int faulty(int i) { return i + nowhere; } // expected-error {{use of undeclared identifier 'nowhere'}}
constexpr int caller(int i) { return faulty(i); }
static_assert(caller(1) == 1);
constexpr int constant = faulty(2);
int array[faulty(3)];
enum { enumerator = faulty(4) };
template <class T> requires (faulty(5) == 5) void constrained(T);
static_assert(1 == 2); // expected-error {{static assertion failed}}
} // namespace constants
#endif

// In a list without a comma, the number of arguments is not known.
namespace lists {
struct S { S(int, int); int m(int, int); int operator()(int, int); };
int g(int, int, int);
template <class T> T t(T, T);
int a, b;
int calls(S s) {
  g(a b, a); // expected-error {{expected ')'}}
  s.m(a 1); // expected-error {{expected ')'}}
  s(a b); // expected-error {{expected ')'}}
  t(a b); // expected-error {{expected ')'}}
  g(a, g(a b), a); // expected-error {{expected ')'}}
  S braces{a b}; // expected-error {{expected '}'}}
  return braces.m(a, b);
}
} // namespace lists

// Behind a member template, "<" begins its arguments. clang reports what follows, too.
#ifdef __lamvil__
namespace member_templates {
struct A { template <class T> void f(); };
struct B { int f; B &self(); };
bool calls(A a, A *p, B b) {
  a.f<A(); // expected-error {{expected '>'}}
  p->f<1; // expected-error {{expected '>'}}
  return b.f < A(); // expected-error {{invalid operands to binary expression}}
}
bool compares(B b, int i) { return b.f < i && b.self().f < i; }
bool comparesResult(B b) { return [&] { return b; }().f < 1; }
} // namespace member_templates
#endif
