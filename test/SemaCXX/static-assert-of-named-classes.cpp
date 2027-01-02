// The name of a member of a base completes the class, which checks the static_assert.
// RUN: %S/Inputs/verify.py %s -std=c++17
struct Base { static constexpr int value = 1; };
template <class T> struct Checked : Base {
  static_assert(sizeof(T) == 1); // expected-error {{static assertion failed}}
};
template <class T> struct CheckedBase : Base {
  static_assert(sizeof(T) == 1); // expected-error {{static assertion failed}}
};
template <class T> struct Derived : CheckedBase<T> {}; // expected-note {{requested here}}
int a = Checked<char>::value + Checked<int>::value; // expected-note {{requested here}}
int b = Derived<char>::value + Derived<long>::value; // expected-note {{requested here}}
Checked<short> *not_completed;
