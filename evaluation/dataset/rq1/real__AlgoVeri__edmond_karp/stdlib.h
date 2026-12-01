#ifndef ALGOVERI_EDMOND_KARP_STDLIB_H
#define ALGOVERI_EDMOND_KARP_STDLIB_H
typedef unsigned long size_t;
/*@ Extern Coq (Zeros : Z -> list Z) (Freeable : Z -> Z -> Z -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.operational */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.heap_support */
/* Allocation-success libc environment. The original C does not handle a
 * failed allocation. Free consumes either exact 4-byte or exact 8-byte cells. */
void *calloc(size_t count,size_t size)
/*@ Require 1 <= count && count <= 1000000 && size == sizeof(long long) && emp
 Ensure Int64Array::full(__return,count,Zeros(count)) */;
void *malloc(size_t size)
/*@ With (count : Z)
 Require 1 <= count && count <= 1000 && size == count*sizeof(int) && emp
 Ensure IntArray::undef_full(__return,count) */;
void free(void *pointer)
/*@ With (count : Z) (width : Z)
 Require 1 <= count && count <= 1000000 && (width-4)*(width-8) == 0 && Freeable(pointer,count,width)
 Ensure emp */;
#endif
