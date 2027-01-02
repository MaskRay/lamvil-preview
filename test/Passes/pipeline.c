// Which passes run on which functions.
// RUN: lamvil -fno-clang -O0 -print-bisect -c %s -o %t.o 2>&1 | FileCheck %s --check-prefix=O0 --implicit-check-not=bisect
// RUN: lamvil -fno-clang -O2 -print-bisect -c %s -o %t.o 2>&1 | FileCheck %s --check-prefix=O2

__attribute__((always_inline)) static inline int twice(int x) { return 2 * x; }
// O0: bisect 1: inline on inlines
int inlines(int x) { return twice(x); }
int calls(int x) { return inlines(x); }

// The first group runs before the callers, the second after all functions.
// O2:      lower-expect on inlines
// O2-NEXT: inline on inlines
// O2-NEXT: sroa on inlines
// O2-NEXT: simplifycfg on inlines
// O2-NEXT: tail-recursion on inlines
// O2-NEXT: loop-rotate on inlines
// O2-NEXT: loop-unroll on inlines
// O2-NEXT: sroa on inlines
// O2-NEXT: instcombine on inlines
// O2-NEXT: narrow-floats on inlines
// O2-NEXT: expand-strcmp on inlines
// O2-NEXT: jump-threading on inlines
// O2-NEXT: gvn on inlines
// O2-NEXT: licm on inlines
// O2-NEXT: register-promotion on inlines
// O2-NEXT: jump-threading on inlines
// O2-NEXT: indvar-widen on inlines
// O2-NEXT: simplifycfg on inlines
// O2-NEXT: dead-stores on inlines
// O2-NEXT: loop-deletion on inlines
// O2-NEXT: lower-expect on calls
// O2:      switch-to-lookup on inlines
// O2-NEXT: lower-vectors on inlines
// O2-NEXT: loop-vectorize on inlines
// O2-NEXT: strength-reduction on inlines
// O2-NEXT: reassociate on inlines
// O2-NEXT: argument-records on inlines
// O2-NEXT: split-copies on inlines
// O2-NEXT: merge-accesses on inlines
// O2-NEXT: lower-calls on inlines
// O2-NEXT: merge-blocks on inlines
// O2-NEXT: convert-selects on inlines
// O2-NEXT: memory-records on inlines
// O2-NEXT: switch-to-lookup on calls
// O2-NEXT: lower-vectors on calls
// O2-NEXT: loop-vectorize on calls
