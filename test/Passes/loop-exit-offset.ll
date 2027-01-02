; RUN: lamvil-bridge -verify -passes=loop-vectorize -emit=ll %s -o - | FileCheck %s

; The loop compares i + 1 + %2 with the bound.
; CHECK-LABEL: @offset_in_exit_test(
; CHECK-NEXT:    [[FIRST:%.*]] = add i32 %2, 1
; CHECK-NEXT:    [[LIMIT:%.*]] = add i32 %3, 1
; CHECK-NEXT:    icmp ult i32 [[FIRST]], [[LIMIT]]
; CHECK:         load <4 x i32>
define void @offset_in_exit_test(ptr noalias %0, ptr %1, i32 %2, i32 %3) {
  br label %l
l:
  %i = phi i32 [ 0, %4 ], [ %i1, %l ]
  %k = phi i64 [ 0, %4 ], [ %k1, %l ]
  %p = getelementptr [4 x i8], ptr %1, i64 %k
  %v = load i32, ptr %p
  %q = getelementptr [4 x i8], ptr %0, i64 %k
  store i32 %v, ptr %q
  %k1 = add nuw i64 %k, 1
  %i1 = add i32 %i, 1
  %x = add i32 %2, %i1
  %c = icmp ule i32 %x, %3
  br i1 %c, label %l, label %e
e:
  ret void
}

; i + 2 does not wrap, but i + 2 + %2 may, and jump over the bound.
; CHECK-LABEL: @offset_and_step_2(
; CHECK-NEXT:    br label
define void @offset_and_step_2(ptr noalias %0, ptr %1, i32 %2, i32 %3) {
  br label %l
l:
  %i = phi i32 [ 0, %4 ], [ %i1, %l ]
  %k = phi i64 [ 0, %4 ], [ %k1, %l ]
  %p = getelementptr [4 x i8], ptr %1, i64 %k
  %v = load i32, ptr %p
  %q = getelementptr [4 x i8], ptr %0, i64 %k
  store i32 %v, ptr %q
  %k1 = add nuw i64 %k, 1
  %i1 = add nuw i32 %i, 2
  %x = add i32 %i1, %2
  %c = icmp ult i32 %x, %3
  br i1 %c, label %l, label %e
e:
  ret void
}

; The loop does not end if %1 is the greatest number, so its result cannot be computed without it.
; CHECK-LABEL: @offset_and_no_end(
; CHECK-NEXT:    br label
define i32 @offset_and_no_end(i32 %0, i32 %1) {
  br label %l
l:
  %i = phi i32 [ 0, %2 ], [ %i1, %l ]
  %i1 = add nuw i32 %i, 1
  %x = add i32 %i1, %0
  %c = icmp ule i32 %x, %1
  br i1 %c, label %l, label %e
e:
  ret i32 %i
}
