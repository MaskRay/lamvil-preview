// A switch that selects addresses loads their distance from the table, so that the dynamic linker has nothing to do.
// RUN: lamvil -fno-clang -verify -O2 -fcf-protection=branch -c %s -o %t.o
// RUN: llvm-readelf -rW %t.o | FileCheck %s --check-prefix=RELOC
// RUN: llvm-objdump -d --no-show-raw-insn --no-leading-addr %t.o | FileCheck %s
// RUN: lamvil -fno-clang %t.o -o %t && %t
// RUN: lamvil -fno-clang -verify -O1 -fno-pie -no-pie %s -o %t1 && %t1
// RUN: lamvil -fno-clang -O2 -ffunction-sections -fdata-sections -S %s -o %t.s && lamvil -fno-clang %t.s -o %t2 && %t2
// RUN: lamvil -fno-clang -O2 -S -emit-llvm %s -o %t.ll && llc -relocation-model=pic -filetype=obj %t.ll -o %t3.o
// RUN: lamvil -fno-clang %t3.o -o %t3 && %t3
// RUN: lamvil -fno-clang -O2 -fPIC -S %s -o - | FileCheck %s --check-prefix=PIC

// The addend of entry i has 4 * i more, as the relocation counts from the entry.
// RELOC:      '.rela.rodata'
// RELOC:      R_X86_64_PC32 {{.*}} + 0
// RELOC-NEXT: R_X86_64_PC32 {{.*}} + 4
// RELOC-NEXT: R_X86_64_PC32 {{.*}} + 8

// CHECK-LABEL: <name>:
// CHECK:         movslq (%r{{.*}},%r{{.*}},4), %r
// PIC-LABEL:   external:
// PIC-NOT:       .Lconst
// PIC:         .size external
__attribute__((noinline)) const char *name(int x) {
  switch (x) {
  case 0: return "zero";
  case 1: return "one";
  case 2: return "two";
  case 3: return "three";
  }
  return "many";
}
int a = 1, b = 2, c = 3;
// The dynamic linker may bind a, b and c to another module's.
__attribute__((noinline)) int *external(int x) {
  switch (x) {
  case 0: return &a;
  case 1: return &b;
  case 2: return &c;
  }
  return 0;
}
static int numbers[4] = {1, 2, 3, 4};
__attribute__((noinline)) int *end_or_null(int x) {
  switch (x) {
  case 0: return numbers + 4;
  case 1: return numbers + 1;
  case 2: return numbers + 2;
  }
  return 0;
}
// Only the table has the addresses of these functions, and each needs its endbr64.
// CHECK-LABEL: <one>:
// CHECK-NEXT:    endbr64
static int one(void) { return 1; }
static int two(void) { return 2; }
static int three(void) { return 3; }
__attribute__((noinline)) int (*function(int x))(void) {
  switch (x) {
  case 5: return one;
  case 6: return two;
  case 7: return three;
  }
  return 0;
}
int main(void) {
  const char *expected[] = {"many", "zero", "one", "two", "three", "many"};
  for (int i = -1; i != 5; ++i)
    if (__builtin_strcmp(name(i), expected[i + 1]))
      return 1;
  if (*external(1) != 2 || external(3) || end_or_null(0) != numbers + 4 || *end_or_null(2) != 3 || end_or_null(-1))
    return 2;
  return function(5)() != 1 || function(7)() != 3 || function(8);
}
