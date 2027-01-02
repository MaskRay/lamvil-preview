// Declarations of a header wait until something names them; the program must not notice.
// RUN: lamvil++ -fno-clang -I %S/Inputs -DUSER_HEADER %s -o %t && %t | FileCheck %s --check-prefixes=CHECK,USER
// Only declarations of system headers wait.
// RUN: lamvil++ -fno-clang -isystem %S/Inputs %s -o %t && %t | FileCheck %s
// RUN: lamvil++ -fno-clang -g -isystem %S/Inputs -c %s -o /dev/null
// RUN: env CPATH=/none:%S/Inputs lamvil++ -fno-clang -DTEMPLATE -c %s -o /dev/null
extern "C" int printf(const char *, ...);
#include <waiting.h>
namespace n {
using namespace nominated_later;
}
static_assert(sizeof(n::WithKind) == 2);
static_assert(aliased_value == 4 && sizeof(AliasedClass) == sizeof(ConstClass));
NamedByAlias *by_alias;
static_assert(braced_value == 2);
static_assert(sizeof(TypedefDerived) == 8 && sizeof(TypedefFinal) == 12);
static_assert(sizeof(Referring<HoldsReferring>) == 8);
static_assert(sizeof(Base<Owner<HoldsOwners>>) == 1);
static_assert(sizeof(NamesLater) == 16);
static_assert(sizeof(DerivesBeforeItsUser) == 8);
static_assert(sizeof(((NodeItem *)nullptr)->erase()) == 8);
long eraseEntry(Entry *e) { return e->erase(); }
long Entry::erase() { return 0; }
// TODO: in a system header the member alias of Iter waits, and is not seen.
#ifdef USER_HEADER
static_assert(sizeof(Iter<Json<int>>) == 4);
#endif
#ifdef TEMPLATE
template <template <class> class A> struct OfInt {
  A<int> a;
};
static_assert(sizeof(OfInt<n::Array>) == 16);
#endif
static_assert(sizeof(n::Array<int>) == 16);
using ::doubled;
int useDoubled(int n) {
  int sum = 0;
  for (int i = 0; i != n; ++i)
    sum += doubled(i);
  return sum;
}
int overwriteBody(int n) {
  long a = n, b = n + 1, c = n + 2, d = n + 3;
  return int(a * b + c * d);
}
int main() {
  // CHECK: 6 26 8 782
  printf("%d %d %d %d\n", useDoubled(3), overwriteBody(2), doubled(4L), doubled(short(60)));
  // CHECK: 4 9
  printf("%d %d\n", num_objects, n::thrown(8));
  // CHECK: 21 41
  printf("%d %d\n", n::Order<int>().compute(7), ++n::Order<char>::counter);
  n::Shared<void> s;
  n::Future<void> f;
  n::Late l;
  // CHECK: 2 7 1 12
  printf("%d %d %d %d\n", s.more, s.state, f.more, measure(&l));
  // CHECK: 3 10 20 2 8 4
  printf("%d %d %d %d %d %d\n", n::Elsewhere<char>::get(), n::chosen(1), n::chosen(5), n::Proxy<int>().get(),
         n::sizeOfFormatted(0), int(n::format(1).sized<4>()));
  // CHECK: 1 2 42 6
  printf("%d %d %d %d\n", n::pickEarly(), n::pick(0), n::Twice().value, 3_twice);
  int i = 5;
  n::Box box(i);
  // CHECK: 0 1 2 5 9 7 8
  printf("%d %d %d %d %d %d %d\n", n::Size<int>::value, n::Size<long>::value, n::Size<int *>::value, *box.value,
         n::Outer().get(), n::Text().size(), n::linesOf(nullptr) + n::LineColumn().size(nullptr));
  n::Job job;
  job.set(n::Job::Stage::Done);
  n::Module module{6};
  // CHECK: 5 1 8 1 6 4
  printf("%d %d %d %d %d %d\n", int(job.stage()), int(sizeof(n::Sizes<int>(n::Four{}))),
         int(n::Sizes<int>::Sized<n::Four>::value), n::Angle().negated(), n::Linker().size(&module),
         n::areaOf(n::Square()));
  {
    n::Members<int> m(5);
    m += 2;
    const n::Members<int> &c = m;
    const n::Plain p(5);
    // CHECK: 7 9 1 16 15 6 8 7 2.5
    printf("%d %d %d %d %d %ld %d %d %g\n", c.get(), m.get(2), bool(m), m.as(2), p.scaled(), long(p), n::Name(p).length, p.get(),
           p.as<double>());
  }
  struct n::status status;
  // CHECK: 104 11 2 12 13 14 15 16 17
  printf("%d %d %d %d %d %d %d %d %d\n", num_objects, n::declared()->value, int(sizeof(n::Defaulted<int>)),
         n::Mentioned<char>::value, n::Mentioned<int>::value, n::Special<int *>::value, n::Special<int>::value,
         n::Special<char>::value, status.value);
}
long use(Finder &f) { return f.find(3, 4).address; }
Read *getRead();
int caught() {
  try {
    throw static_cast<Read *>(nullptr);
  } catch (Unread *) {
    return 1;
  } catch (...) {
    return 2;
  }
}
template struct n::Chars<char>;
PlaneAngle::type angle;
static_assert(CheckDimension<LineLength>::value == 1, "");
struct HasRowVector { RowVector<Row::Entry> entries; };
static_assert(sizeof(HasRowVector) == 2 * sizeof(void *), "");
int elsewhere() __asm__("_ZN1n9ElsewhereIcE3getEv");
int elsewhere() { return 3; }
Symbol Manager::find(int a, int b) { return Symbol(10 * a + b + first); }
Symbol Manager::findOther(int a, int b) { return Symbol(a - b + first); }
int mangled(int) __asm__("_Z7unknowni");
int mangled(int a) { return a + 13; }
int number_of_c __asm__("read_last") = 3;
int start();
struct Final {
  ~Final() {
    Manager m;
    // CHECK: 35 1 313 12
    printf("%ld %d %d %ld\n", use(m), caught(), start(), callWith(3, 4, 5));
    // CHECK-NEXT: 45
    printf("%d%d\n", named<&operator+<int>>(), named<&operator> <int>>());
    // Bodies of system headers that nothing uses are not read.
    // USER-NEXT: {{^}}1{{$}}
    printf("%d\n", registrations);
  }
} last;
int start() { return callUnknownFrom(1) + read_last * 100; }
