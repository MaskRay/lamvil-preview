// An array that is too large, or has fewer elements than the initializer, is not allocated: the allocation function gets
// the size -1. [expr.new]/8 wants std::bad_array_new_length, which costs too much code.
// RUN: lamvil++ -fno-clang -std=c++20 %s -o %t && %t | FileCheck %s
// RUN: lamvil++ -fno-clang -std=c++20 -O2 %s -o %t && %t | FileCheck %s
// RUN: not lamvil++ -fno-clang -std=c++20 -ferror-limit=0 -fsyntax-only -DERRORS %s 2>&1 | FileCheck %s --check-prefix=ERRORS --implicit-check-not=error:
#include <cstdio>
#include <cstdlib>
#include <new>
struct Temp { int i; Temp(int i) : i(i) { printf("+%d ", i); } ~Temp() { printf("-%d ", i); } operator int() const { return i; } };
struct Pool { long v[2]; static void *operator new[](size_t n) { printf("pool%zd ", n); if (n == -1ul) throw std::bad_alloc(); return malloc(n); } static void operator delete[](void *p) { free(p); } };
// The size of an array of Quiet is stored in front of it.
struct Quiet { ~Quiet() {} int i = 1; static void *operator new[](size_t n, int k) noexcept { printf("quiet%zd,%d ", n, k); return k ? malloc(n) : nullptr; } static void operator delete[](void *p) { free(p); } };
alignas(16) char buffer[64];
int *plain(int n) { return new int[n]; }
#ifndef ERRORS
template <class F> void run(const char *name, F f) {
  printf("%s: ", name);
  try { printf(f() ? "object\n" : "null\n"); } catch (std::bad_alloc &) { printf("no memory\n"); }
}
void all(int n) {
  printf("%d\n", n);
  run("int", [&] { int *volatile p = plain(n); delete[] p; return true; });
  run("list", [&] { char *volatile p = new char[n]{'a', 'b', 'c'}; delete[] p; return true; });
  run("pool", [&] { Pool *volatile p = new Pool[n]; delete[] p; return true; });
  run("quiet", [&] { Quiet *volatile p = new (Temp(n > 2)) Quiet[n]; delete[] p; return p != nullptr; });
  run("temporary", [&] { Temp t(1); int *volatile p = new int[Temp(n)]{Temp(5)}; delete[] p; return true; });
}
struct Count {};
void *operator new[](size_t n, Count) { printf("%zu\n", n / sizeof(long)); return buffer; }
constexpr int capacity() { return __builtin_is_constant_evaluated() ? 2 : 3; }
struct Length { int n; constexpr operator int() const { return __builtin_is_constant_evaluated() ? 1 : n; } };
// The instances are made while a constant expression is evaluated.
constexpr int changing() { return __builtin_is_constant_evaluated() ? -1 : 16; }
template <class T> constexpr int inInstance(T n) {
  if (__builtin_is_constant_evaluated())
    return n;
  delete[] new T[changing()];
  return n + 1;
}
template <int N> int value() { return N; }
const double two = 2.5;
template <class T> constexpr int withArray(T n) { int a[(3, 4)] = {}; return n + a[0]; }
// The cast of `two` is no constant expression for clang and lamvil, so that the initializer is dynamic.
int dynamic = __builtin_is_constant_evaluated() * 100 + withArray(1) + (int)two;
// CWG2392: an unevaluated length instantiates no function.
template <class T = void> constexpr int noObject() { T t; return 1; }
using Pointer = decltype(new int[noObject()]);
int calls;
int call() { return ++calls; }
int main() {
  all(-1); all(0); all(4);
  // Lowering knows these lengths.
  run("known", [&] { int *volatile p = new int[(call(), -1)]; delete[] p; return true; });
  run("large", [&] { long *volatile p = new long[(call(), (1L << 61) + 1)]; delete[] p; return true; });
  run("short", [&] { int *volatile p = new int[(call(), 1)]{1, 2, 3}; delete[] p; return true; });
  run("valid", [&] { int *volatile p = new int[(call(), 3)]{1, 2, 3}; delete[] p; return true; });
  run("null", [&] { Quiet *volatile p = new (1) Quiet[(call(), -1)]; delete[] p; return p != nullptr; });
  printf("%d calls\n", calls);
  // The length is not evaluated as a constant expression.
  long *volatile p = new (Count{}) long[capacity()];
  p = new (Count{}) long[capacity()]{1, 2, 3};
  p = new (Count{}) long[__builtin_is_constant_evaluated() ? -1 : 4];
  p = new (Count{}) long[Length{5}];
  printf("%d %d\n", value<inInstance(7)>(), dynamic);
}
#endif
#ifdef ERRORS
// If the length is a constant expression, the program is ill-formed.
int n;
struct Negative { constexpr operator int() const { return -1; } };
template <int N> int *dependent() { return new int[N]{1, 2, 3}; }
void errors() {
  // ERRORS: [[#@LINE+1]]:{{.*}} error: array size is negative
  new int[(n, -1)];
  // ERRORS: [[#@LINE+1]]:{{.*}} error: the array is too large
  new int[1L << 62];
  // ERRORS: [[#@LINE+1]]:{{.*}} error: the array is too large
  new long[(n, (1L << 61) + 1)];
  // ERRORS: [[#@LINE+1]]:{{.*}} error: excess elements in array initializer
  new int[(n, 1)]{1, 2, 3};
  // ERRORS: [[#@LINE+1]]:{{.*}} error: excess elements in array initializer
  new char[(n, 2)]{"abc"};
  new int[(n, 3)]{1, 2, 3};
  // ERRORS: [[#@LINE+1]]:{{.*}} error: the array is too large
  new int[Negative()];
  // ERRORS: [[#@LINE-15]]:{{.*}} error: excess elements in array initializer
  dependent<2>();
}
#endif
// CHECK:      -1
// CHECK-NEXT: int: no memory
// CHECK-NEXT: list: no memory
// CHECK-NEXT: pool: pool-1 no memory
// CHECK-NEXT: quiet: +0 quiet-1,0 -0 null
// CHECK-NEXT: temporary: +1 +-1 --1 -1 no memory
// CHECK-NEXT: 0
// CHECK-NEXT: int: object
// CHECK-NEXT: list: no memory
// CHECK-NEXT: pool: pool0 object
// CHECK-NEXT: quiet: +0 quiet8,0 -0 null
// CHECK-NEXT: temporary: +1 +0 -0 -1 no memory
// CHECK-NEXT: 4
// CHECK-NEXT: int: object
// CHECK-NEXT: list: object
// CHECK-NEXT: pool: pool64 object
// CHECK-NEXT: quiet: +1 quiet24,1 -1 object
// CHECK-NEXT: temporary: +1 +4 +5 -5 -4 -1 object
// CHECK-NEXT: known: no memory
// CHECK-NEXT: large: no memory
// CHECK-NEXT: short: no memory
// CHECK-NEXT: valid: object
// CHECK-NEXT: null: quiet-1,1 null
// CHECK-NEXT: 5 calls
// CHECK-NEXT: 3
// CHECK-NEXT: 3
// CHECK-NEXT: 4
// CHECK-NEXT: 5
// CHECK-NEXT: 7 3
