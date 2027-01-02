// RUN: %S/Inputs/compare.sh %s %t
struct A { virtual int a() { return 1; } long x = 5; };
struct B { virtual int b() { return n; } int n = 7; };
struct D { virtual B *get() { return nullptr; } virtual B &ref() = 0; virtual int last() { return 1; } };

// The class of the result is around the function, and where its base is becomes known behind that.
struct Second : A, B {
  struct I : D { Second *get() override; Second &ref() override; };
  struct J : I { Second *get() override; int last() override { return 2; } };
  struct K : virtual J { int last() override { return 3; } };
} second;
struct Virtual : virtual A, virtual B {
  struct I : D { Virtual *get() override; Virtual &ref() override; } inner;
  struct J : I { int last() override { return 2; } } other;
} with_virtual;
// Its own pointer to a table is in front of the base.
struct Plain { int n = 3; };
struct P { virtual Plain *get() = 0; };
struct Later : Plain {
  struct I : P { Later *get() override; } inner;
  virtual int own() { return n; }
} later;
struct Single : B {
  struct I : D { Single *get() override; Single &ref() override; } inner;
} single;
template <class T> struct X : A, T {
  struct I : D { X *get() override; X &ref() override; } inner;
};
X<B> instance;
struct Local : A, B {
  bool check() {
    struct I : D {
      Local *l;
      Local *get() override { return l; }
      Local &ref() override { return *l; }
    } i;
    i.l = this;
    D *volatile d = &i;
    return d->get() == static_cast<B *>(this) && &d->ref() == static_cast<B *>(this) && i.get() == this;
  }
} local;

Second *Second::I::get() { return &second; }
Second &Second::I::ref() { return second; }
Second *Second::J::get() { return &second; }
Virtual *Virtual::I::get() { return &with_virtual; }
Virtual &Virtual::I::ref() { return with_virtual; }
Later *Later::I::get() { return &later; }
Single *Single::I::get() { return &single; }
Single &Single::I::ref() { return single; }
// Behind the first use of the table.
template <class T> X<T> *X<T>::I::get() { return &instance; }
template <class T> X<T> &X<T>::I::ref() { return instance; }

namespace two_paths {
struct Base : virtual A, virtual B { virtual Base *clone() { return this; } };
struct Left : virtual B, Base { Left *clone() override { return this; } };
struct Right : Base, virtual B { Right *clone() override { return this; } };
struct Both : virtual Left, virtual Right { Both *clone() override { return this; } };
template <class T> bool clones(T *object) {
  T *volatile p = object;
  return p->clone() == object;
}
static bool check() {
  Both both;
  Left *left = &both;
  Right *right = &both;
  return clones(&both) && clones(left) && clones(right) && clones<Base>(left) && clones<Base>(right);
}
} // namespace two_paths

static bool check(D &d, B *b, int n, int last) {
  D *volatile p = &d;
  return p->get() == b && &p->ref() == b && p->get()->b() == n && p->ref().n == n && p->last() == last;
}

int main() {
  Second::I i;
  Second::J j;
  Second::K k;
  Second::I *volatile as_i = &k;
  if (!check(i, &second, 7, 1) || !check(j, &second, 7, 2) || !check(k, &second, 7, 3) || as_i->get() != &second)
    return 1;
  with_virtual.n = 8;
  Virtual::I *volatile v = &with_virtual.other;
  if (!check(with_virtual.inner, &with_virtual, 8, 1) || !check(with_virtual.other, &with_virtual, 8, 2) ||
      v->get() != &with_virtual)
    return 2;
  P *volatile p = &later.inner;
  if (p->get() != &later || p->get()->n != 3)
    return 3;
  if (!check(single.inner, &single, 7, 1) || !check(instance.inner, &instance, 7, 1) || !local.check())
    return 4;
  const bool converts = two_paths::check();
#ifdef __lamvil__ // clang converts the result for Right to Left.
  if (!converts)
    return 5;
#endif
  return 0;
}
