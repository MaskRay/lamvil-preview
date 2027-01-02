// A switch that only selects constants loads them from an array, which has no relocation through the GOT.
// RUN: lamvil -fno-clang -verify -O2 -fPIC -S %s -o - | FileCheck %s
// RUN: lamvil -fno-clang -O2 -fno-jump-tables -S %s -o - | FileCheck %s --check-prefix=NONE
// RUN: lamvil -fno-clang -verify -O2 --target=arm64-apple-macosx15 -c %s -o %t.arm.o
// RUN: llvm-readobj -r %t.arm.o | FileCheck %s --check-prefix=ARM
// RUN: lamvil -fno-clang -verify -O1 %s -o %t1 && %t1
// RUN: lamvil -fno-clang -verify -O2 -fPIC %s -o %t2 && %t2
// NONE-NOT: .Lconst

// CHECK-LABEL: residue:
// CHECK:         cmp edi, 29
// CHECK:         lea [[TABLE:r[a-z0-9]+]], [rip + ".Lconst[[N:[0-9]+]]"]
// CHECK-NEXT:    movzx eax, byte ptr {{\[}}[[TABLE]] + rdi]
// CHECK:       .Lconst[[N]]:
// ARM:           ARM64_RELOC_PAGE21
__attribute__((noinline)) int residue(unsigned r) {
  switch (r) {
  case 7: return 0;
  case 11: return 1;
  case 13: return 2;
  case 17: return 3;
  case 19: return 4;
  case 23: return 5;
  case 29: return 6;
  case 1: return 7;
  }
  return 255;
}
#ifndef __APPLE__
int main(void) {
  static const unsigned char residues[] = {7, 11, 13, 17, 19, 23, 29, 1};
  for (unsigned r = -3u; r != 99; ++r) {
    int expected = 255;
    for (int i = 0; i != 8; ++i)
      if (residues[i] == r)
        expected = i;
    if (residue(r) != expected)
      return 1;
  }
  return 0;
}
#endif
