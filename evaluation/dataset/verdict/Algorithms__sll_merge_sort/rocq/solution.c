#include "sll_def.h"

/*@ Extern Coq
      (Permutation : list Z -> list Z -> Prop)
      (incr : list Z -> Prop)
 */
/*@ Import Coq Require Import PVbench.Algorithms.sll_merge_sort.rocq.spec_lib */

              
                                              
                             
   
                                                                                

struct list *merge(struct list *x, struct list *y)
{
  struct list **t, *ret;
  t = &ret;
  while (1)
  {
    if (x == (void *)0) {
      *t = y;
      break;
    }
    if (y == (void *)0) {
      *t = x;
      break;
    }
    if (x->data < y->data) {
      *t = x;
      t = &(x->next);
      x = x->next;
    } else {
      *t = y;
      t = &(y->next);
      y = y->next;
    }
  }
  return ret;
}

void split_rec(struct list * x, struct list * * p, struct list * * q)
{
  if (x == (void *)0) {
    return;
  }
  struct list * t;
  t = x -> next;
  x -> next = * p;
  * p = x;
  split_rec(t, q, p); 
}

struct list * merge_sort(struct list * x)
/*@ With l
    Require sll(x, l)
    Ensure exists l0,
      Permutation(l, l0) && incr(l0) &&
      sll(__return, l0)
 */
{
  struct list * p, * q;
  p = (void *)0;
  q = (void *)0;
  split_rec(x, &p, &q);
  if (q == (void *)0) {
    return p;
  }
  p = merge_sort(p);
  q = merge_sort(q);
  return merge(p, q);
}
