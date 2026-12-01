#ifndef ALGOVERI_MAX_MATCHING_STDLIB_H
#define ALGOVERI_MAX_MATCHING_STDLIB_H
typedef unsigned long size_t;
/*@ Extern Coq (Zeros : Z -> list Z) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.operational */
/* Successful-allocation libc environment: the unchanged source does not
 * handle allocation failure. Empty ownership permits zero-size results. */
void *calloc(size_t count, size_t size)
/*@ Require 0 <= count && count <= 2147483647 && size == sizeof(int) && emp
    Ensure IntArray::full(__return,count,Zeros(count)) */;
void *malloc(size_t size)
/*@ With (count : Z)
    Require 0 <= count && count <= 2147483647 && size == count*sizeof(int) && emp
    Ensure IntArray::undef_full(__return,count) */;
void free(void *ptr)
/*@ With (count : Z)
    Require 0 <= count && IntArray::undef_full(ptr,count)
    Ensure emp */;
#endif
