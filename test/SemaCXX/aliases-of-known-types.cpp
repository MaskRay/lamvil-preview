// An alias template that has the same type for all arguments: its members are known without typename.
// RUN: %S/Inputs/verify.py %s -std=c++17
struct A { using type = int; static int v; static int f(); enum E { e }; template <class U> struct In { using type = U; }; };
template <class T, class U> struct Pair { using type = U; };
template <class T> using Same = A;
template <class T> using Deep = Same<T *>;
template <class T> using Known = Pair<int, long>;
template <class T> using Second = Pair<T, T>;

template <class T> void of_call(decltype(Same<T *>::type(), 1)) {}
template void of_call<int>(int);
template <class T> int body(T x) {
  Same<T>::type(), Deep<T>::type(), Known<T>::type();
  typename Same<T>::type a = Same<T>::v;
  Deep<T>::f();
  return Same<T>::e + a + typename Second<T>::type(x);
}
template int body<int>(int);
template <class T> int fails_in_body(T x) { return Same<T>::none; } // expected-error {{no member named 'none' in 'A'}}
template int fails_in_body<int>(int);

// The arguments count for substitution all the same.
template <class T> char fails(decltype(Same<typename T::none>::type(), 1));
template <class T> int fails(...);
static_assert(sizeof(fails<int>(1)) == sizeof(int) && sizeof(fails<A>(1)) == sizeof(int));
template <class T> using Checked = Same<typename T::type>;
template <class T> char passes(decltype(Checked<T>::type(), 1));
template <class T> int passes(...);
static_assert(sizeof(passes<A>(1)) == 1 && sizeof(passes<int>(1)) == sizeof(int));

// Pointers to members of other classes in a member function: the type is known without typename.
struct Hook { int member; };
template <class T, int T::*P> struct MemberHook { using iterator = T; };
template <class T, unsigned long> struct Sized { using iterator = T; };
template <class T> struct WithoutBase {
  static int f() {
    using Known = MemberHook<Hook, &Hook::member>;
    return sizeof(Known::iterator) + sizeof(Sized<Hook, sizeof(Hook::member)>::iterator);
  }
};
template <class T> struct WithBase : T {
  int f() {
    using Known = MemberHook<Hook, &Hook::member>;
    Hook::member = 1;
    return sizeof(Known::iterator) + *&(Hook::member);
  }
};
int of_hooks = WithoutBase<int>::f() + WithBase<Hook>().f();

// In a specialization of a member, the members of the class are those of the instance.
template <class T> struct Identity { using type = T; };
template <int> struct Number { using type = int; };
template <class T> struct Special {
  using Value = T;
  template <class U> struct Inner { using type = U; };
  enum { size = sizeof(T) };
  enum class Scoped { one = 1 };
  T member;
  int f();
};
template <> int Special<int>::f() {
  using A = Identity<Value>::type;
  using B = Identity<Inner<Value>::type>::type;
  using C = Number<size>::type;
  using D = Number<int(Scoped::one)>::type;
  using E = Identity<Special>::type;
  return sizeof(A) + sizeof(B) + sizeof(C) + sizeof(D) + E().member;
}

// A variable of the function around a local class.
template <unsigned long> struct WithTemplate {
  template <int> struct Inner { using type = char; };
};
int around() {
  int variable = 0;
  struct Local {
    static int f() { return sizeof(WithTemplate<sizeof(variable)>::Inner<0>::type); }
  };
  return Local::f();
}

// An explicit specialization is declared before its full name is used in it.
namespace named {
template <class T> struct Own { using Other = T; };
template <> struct Own<void> {
  struct Type {
    int member;
  };
  named::Own<void>::Type f() { return {1}; }
  template <class T> named::Own<void>::Type g(T t) { return {t}; }
  named::Own<char>::Other other;
};
int of_own = Own<void>().f().member + Own<void>().g(2).member;
} // namespace named

// A local typedef with attributes.
template <class T> struct SizeOfVector { static constexpr int value = 1; };
template <> struct SizeOfVector<float __attribute__((vector_size(8)))> { static constexpr int value = 2; };
void local_vectors() {
  typedef float Vector __attribute__((vector_size(8)));
  static_assert(SizeOfVector<Vector>::value == 2);
}

// A member is const in a const member function, also in a template.
template <class T> struct IsConst { static constexpr bool value = false; };
template <class T> struct IsConst<const T &> { static constexpr bool value = true; };
template <class T> struct ConstMember {
  int member;
  void f() const {
    auto &r = member;
    auto &q = this->member;
    static_assert(IsConst<decltype(r)>::value && IsConst<decltype(q)>::value);
    [&] {
      auto &s = member;
      static_assert(IsConst<decltype(s)>::value);
    }();
  }
  void g() {
    auto &r = member;
    static_assert(!IsConst<decltype(r)>::value);
  }
};
template struct ConstMember<int>;
struct ConstMemberTemplate {
  int member;
  template <class T> void f(T) const {
    auto &r = member;
    static_assert(IsConst<decltype(r)>::value);
  }
};
template void ConstMemberTemplate::f(int) const;
