// RUN: %S/Inputs/verify.py %s -std=c++17
// A private name in front of "::", or in the arguments of a template there.
class A {
  struct X {
    typedef int T;
  };
  enum E { a };
};
template <class T> struct B {
  static const int v = 1;
};
template <int> struct C {
  typedef int T;
};
A::X::T x;          // expected-error {{'X' is a private member of 'A'}}
int y = B<A::E>::v; // expected-error {{'E' is a private member of 'A'}}
C<A::a>::T z;       // expected-error {{'a' is a private member of 'A'}}

// A default argument has nothing of the block around.
void f() {
  int x = 0;
  void g(int = x);                     // expected-error {{default argument references local variable 'x'}}
  auto l = [](int = x) { return 0; }; // expected-error {{default argument references local variable 'x'}}
}

// The declaration of a specialization or an explicit instantiation may name anything.
class P {
  struct X {};
  typedef int I;
  template <int> struct N {
    typedef int T;
    T f();
  };
};
template <class T> struct Q {
  static int v;
};
template <> struct Q<P::X> {};
template <> int Q<P::I>::v = 1;
template <class T> void h(T) {}
template <> void h(P::X) {}
template void h(P::I);
template <int i> typename P::N<i>::T P::N<i>::f() { return 1; }
template struct P::N<2>;

// The class that uses an alias template can name its own members with it.
template <class T> using Bar = typename T::Type;
class Own {
  typedef int Type;
  Bar<Own> x;
};

// The friend is a member template of a partial specialization.
template <class T, class = void> struct Policy;
template <class T> struct Policy<T, void> {
  template <class U> class Table {
    template <class> friend class Table;
    struct Private {};
    template <class V> struct Inner {
      using type = typename Table<V>::Private;
    };

  public:
    using type = typename Inner<char>::type;
  };
};
Policy<int>::Table<int>::type of_friend_table;
