#!/bin/sh
# compare.sh SOURCE TEMP: the output at -O0 and -O2 is as by clang, and at -O0 the
# symbols, without those that only exceptions need. With a third argument: only the output.
# Both compilers get the options in CXXFLAGS, and lamvil those in LAMVILFLAGS.
set -e
symbols() {
  nm "$1" | awk '{print $NF, $(NF-1)}' | sort |
    grep -v 'C5E[^ ]* n$\|^\.L\|GCC_except_table\|DW\.ref\|__clang_call_terminate\|__cxx_global\|_ZT[HW]\|$_[0-9]\|__gxx_personality_v0\|__cxa_begin_catch\|_ZSt9terminatev\|^mem[a-z]* U'
}
clang++ $CXXFLAGS -w -c "$1" -o "$2.ref.o"
clang++ "$2.ref.o" -o "$2.ref"
"$2.ref" > "$2.expected"
for o in -O0 -O2; do
  lamvil $CXXFLAGS $LAMVILFLAGS -w -fno-clang -verify $o -c "$1" -o "$2$o.o"
  clang++ "$2$o.o" -o "$2$o"
  "$2$o" | diff "$2.expected" -
done
[ -z "$3" ] || exit 0
symbols "$2.ref.o" > "$2.names"
symbols "$2-O0.o" > "$2.own"
# The compilers differ in these, which other files do not notice:
# - Whether C1 and D1 call C2 and D2 or have the same code, also in inherited constructors.
# - clang has thunks that no table needs, lamvil the tables of bases that only have code with a VTT.
# - Functions with always_inline are only inlined at -O2.
# - Lambdas in constants need no code.
# - Constants of the file that only functions use as values.
# - The number of functions that initialize variables.
# - clang does not check the length of new T[n].
only_clang='[CD]2E[^ ]* W$\|CI2[^ ]* W$\|_ZTv0_.* W$\|_GLOBAL__sub_I'
only_lamvil='[CD]2E[^ ]* W$\|CI2[^ ]* W$\|is_constant_evaluatedv W$\|_ZT[CTV][^ ]* V$\|U[lt][^ ]*_cl[EI][^ ]* [tW]$\|7VirtualC1Ei\|_ZN*[^ ]*L[0-9][^ ]* [dr]$\|_GLOBAL__sub_I\|__tls_init\.\|__array_destructor\|__cxa_throw_bad_array_new_length U$'
! diff -a "$2.names" "$2.own" | grep -a '^[<>]' | grep -av "^< .*\($only_clang\)" | grep -av "^> .*\($only_lamvil\)"
