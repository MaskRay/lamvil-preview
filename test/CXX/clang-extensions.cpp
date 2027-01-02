// What clang has and libc++ uses.
// RUN: env CXXFLAGS="-std=c++20 -Wno-error=narrowing" %S/Inputs/compare.sh %s %t output
extern "C" int printf(const char *, ...);

// A number of elements that a parameter says; those of bool are bits.
template <class T, unsigned long N> using V __attribute__((ext_vector_type(N))) = T;
template <class T, unsigned long N> int count(V<T, N>) { return N; }
template <class T, unsigned long N> bool any(V<T, N> v) {
  return __builtin_reduce_or(__builtin_convertvector(v, V<bool, N>));
}
template <class T> int mask(T v) { return __builtin_bit_cast(unsigned char, __builtin_convertvector(v, V<bool, 8>)); }
static_assert(sizeof(V<bool, 4>) == 1 && sizeof(V<bool, 17>) == 4 && sizeof(V<const int, 4>) == 16);
static_assert(__is_same(decltype(V<const int, 4>{}), V<const int, 4>));

// Functions that differ in enable_if are overloads, and one with a condition that holds is better.
extern "C" void *pick(const void *, int);
__attribute__((enable_if(true, ""))) inline const void *pick(const void *p, int) { return p; }
__attribute__((enable_if(true, ""))) inline void *pick(void *p, int) { return p; }
static_assert(__is_same(decltype(pick((const char *)0, 1)), const void *));
static_assert(__is_same(decltype(pick((char *)0, 1)), void *));
// All conditions of a function have to hold, and one with more of them is better.
#define ENABLE(c) __attribute__((enable_if(c, "")))
char digit(int);
short digit(int n) ENABLE(n >= 0);
int digit(int n) ENABLE(n >= 0) ENABLE(n < 10);
static_assert(sizeof(digit(5)) == sizeof(int) && sizeof(digit(-1)) == 1 && sizeof(digit(10)) == sizeof(short));
// A condition that does not need an argument holds whatever that is, and only such a function has an address.
int sized(int n) ENABLE(sizeof(n) == 4);
int variable;
static_assert(sizeof(sized(variable)) == 4);
char addressed(int);
template <class T> char addressed(T) ENABLE(true);
template <class T> char addressed(T n) ENABLE(true) ENABLE(n > 0);
template <auto *> constexpr int is_plain = 0;
template <> constexpr int is_plain<static_cast<char (*)(int)>(addressed)> = 1;
static_assert(is_plain<&addressed<int>> == 1);
char only(int);
long only(char n) ENABLE(n);
static_assert(__is_same(decltype(&only), char (*)(int)));
// An argument that is no constant may allocate before that shows, which leaves nothing behind.
constexpr bool allocates(const int &v) { int *p = new int(1); const bool equal = *p == v; delete p; return equal; }
char constant_or_not(bool b) ENABLE(__builtin_constant_p(b));
long constant_or_not(bool b) ENABLE(!__builtin_constant_p(b));
int source() { return 1; }
void pass_one() { const int n = source(); static_assert(sizeof(constant_or_not(allocates(n))) == sizeof(long)); }

// Attributes before a deduction guide, with a common prefix, and between the parameters and noexcept.
template <class T> struct Box {
  Box(...) {}
};
template <class... T> [[maybe_unused]] Box(T...) -> Box<char[sizeof...(T)]>;
[[maybe_unused]] Box(int, int) -> Box<int>;
static_assert(__is_same(decltype(Box(1, 2)), Box<int>) && __is_same(decltype(Box(1, 2, 3)), Box<char[3]>));
[[using gnu: noinline, returns_nonnull]] int *same(int *p) { return p; }
auto twice = [](int x) __attribute__((always_inline)) noexcept { return 2 * x; };
static_assert(noexcept(twice(1)));

#define ADD __builtin_elementwise_add_sat
#define SUB __builtin_elementwise_sub_sat
constexpr int max = 0x7fffffff, min = -max - 1;
static_assert(ADD(max, 1) == max && ADD(-max, -5) == min && ADD(5, -7) == -2 && ADD(3, 0) == 3);
static_assert(SUB(-max, 5) == min && SUB(max, -5) == max && SUB(5, 7) == -2 && SUB(-3, 0) == -3);
static_assert(ADD(~0u, 1u) == ~0u && ADD(3u, 4u) == 7 && SUB(3u, 4u) == 0 && SUB(4u, 3u) == 1);
static_assert(ADD((signed char)100, (signed char)100) == 127);
static_assert(ADD(~(unsigned __int128)0, (unsigned __int128)2) == ~(unsigned __int128)0);
static_assert(__builtin_elementwise_max(-1, 1) == 1 && __builtin_elementwise_min(-1, 1) == -1);
static_assert(__builtin_elementwise_max(~0u, 1u) == ~0u && __builtin_elementwise_abs(-5) == 5);
template <class T, class U> concept HasFma = requires(T a, U b) { __builtin_elementwise_fma(a, b, a); };
static_assert(HasFma<double, double> && HasFma<V<float, 4>, V<float, 4>>);
static_assert(!HasFma<int, int> && !HasFma<V<float, 4>, float> && !HasFma<double, float>);
static_assert(__is_same(decltype(__builtin_elementwise_fma(1.f, 2.f, 3.f)), float));

template <class T> [[gnu::noinline]] void printMinMax(T a, T b) {
  printf("%lld %lld\n", (long long)__builtin_elementwise_min(a, b), (long long)__builtin_elementwise_max(a, b));
}

int narrow(unsigned x) {
  unsigned char c{x};
  switch (x) {
  case (int)0x80004001L:
    return c;
  }
  return 0;
}

// The bits that are left have values in them.
template <class T> void showValues() {
  alignas(T) unsigned char bytes[sizeof(T) + 1];
  __builtin_memset(bytes, 255, sizeof(bytes));
  __builtin_clear_padding(reinterpret_cast<T *>(bytes));
  for (unsigned char b : bytes)
    printf("%x ", b);
  printf("\n");
}
struct Plain {
  char c;
  int &i;
  short s;
};
struct Bits {
  unsigned a : 3;
  int : 4;
  unsigned b : 6;
  int : 0;
  bool c : 1;
};
union Union {
  Bits b;
  short s[3];
};
struct Empty {};
struct Derived : Empty, Plain {
  _Atomic(Union) a[2];
  char c;
};
struct Numbers {
  V<int, 3> v;
  V<bool, 5> b;
  _Complex long double c;
};
struct Virtual : virtual Bits {
  char c;
};

int main() {
  printMinMax<signed char>(-3, 5), printMinMax<unsigned char>(-3, 5), printMinMax<long>(-3, 5);
  printMinMax<__int128>(-3, 5), printMinMax<unsigned __int128>(-3, 5);
  V<short, 8> a, b;
  int first = 0;
  for (int i = 0; i < 8; ++i)
    a[i] = i, b[i] = i % 3 ? i : -1;
  printf("%d %d %d %#x %#x\n", count(a), any(a == b), any(a - a), mask(a == b), mask(a - a));
  auto c = static_cast<V<short, 4>>(7);
  printf("%d %d %g %d\n", __builtin_reduce_add(c), __builtin_reduce_xor(V<int, 4>{1, 2, 4, 8}),
         ::__builtin_copysignf(2.5f, 1.f), *same(&first) + twice(4));
  printf("%d\n", narrow(0x80004001));
  showValues<Bits>();
  showValues<Union[2]>();
  showValues<Empty>();
  showValues<Derived>();
  showValues<Numbers>();
  Virtual v;
  auto *bytes = reinterpret_cast<unsigned char *>(&v);
  __builtin_memset(bytes, 255, sizeof(v));
  __builtin_clear_padding(&v);
  for (unsigned i = 0; i != sizeof(v); ++i)
    printf("%x ", bytes[i]);
}
