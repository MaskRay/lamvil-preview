// RUN: %S/Inputs/verify.py %s -std=c++20
// "a<b> * c;" is an expression if a<b> is a value.
template <class T> struct X {
  static int v;
};
template <class T> concept C = true;
template <class T> constexpr int z = 1;
extern int n;

void values() {
  z<int> * n;
  z<int> & n;
  z<int> && n;
  X<int>::v * n;
  C<int> && n;
  for (z<int> & n; n;)
    ;
}
template <class T> void valuesInTemplate() {
  z<T> * n;
  X<T>::v & n;
  C<T> && n;
}
template void valuesInTemplate<int>();
void types() {
  X<int> *n;
  X<int> &r = *n;
  r.v = 1;
}
void unknown() {
  X<int>::q *p; // expected-error {{no type named 'q' in 'X<int>'}}
}
// Names without a declaration are values, so these are no functions.
int *null(__null);
constexpr int absolute(__builtin_abs(-3)), is_class(__is_class(X<int>));
static_assert(absolute == 3 && is_class == 1 && sizeof(null) == sizeof(int *));
