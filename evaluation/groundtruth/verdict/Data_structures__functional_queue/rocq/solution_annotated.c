#include "sll_def.h"
struct queue {
  struct list * l1;
  struct list * l2;
};

/*@ Import Coq Require Import PVbench.Data_structures.functional_queue.rocq.spec_lib */
/*@ Extern Coq (store_queue : Z -> list Z -> Assertion) */
/*@ include strategies "functional_queue_store.strategies" */

struct list * malloc_list_cell()
  /*@ Require emp
      Ensure __return != 0 &&
             __return -> next == 0 &&
             __return -> data == 0 && emp
   */
  ;

void free_list_cell(struct list * p)
  /*@ Require exists x y, p -> next == x && p -> data == y && emp
      Ensure emp
   */
  ;

struct list *reverse(struct list *p) 
/*@ With (l: list Z)
    Require sll(p, l)
    Ensure sll(__return, rev(l))
*/
{
   struct list * w = (void *) 0, * v = p;
  /*@ Inv Assert
          exists l1 l2,
            p == p@pre &&
            l == app(rev(l1), l2) && 
            sll(w, l1) * sll(v, l2)
      */
   while (v) {
          /*@ Assert exists l1 l2 l2_new vnext vdata,
        p == p@pre &&
        l == app(rev(l1), l2) &&
        v != 0 &&
            l2 == cons(vdata, l2_new) &&
            sll(w, l1) *
            store(&(v -> data), vdata) *
            store(&(v -> next), vnext) *
            sll(vnext, l2_new)
      */
      struct list * t = v -> next;
      v -> next = w;
      w = v;
      v = t;
   }
   return w;
}

void push(struct list * * p, int x)
/*@ With l
    Require sll(* p, l)
    Ensure sll(* p, cons(x, l))
 */
{
  struct list * px = malloc_list_cell();
  px -> data = x;
  px -> next = * p;
  * p = px;
}

int pop(struct list * * p)
/*@ With x l
    Require sll(* p, cons(x, l))
    Ensure __return == x && sll(* p, l)
 */
{
  struct list * px = * p;
  int x0 = px -> data;
  * p = px -> next;
  free_list_cell(px);
  return x0;
}

void enqueue(struct queue * q, int x)
/*@ With l
    Require store_queue(q, l)
    Ensure store_queue(q, app(l, cons(x, nil)))
 */
{
  /*@ Assert exists ql1 ql2 l1 l2,
        q == q@pre && x == x@pre &&
        l == app(l1, rev(l2)) &&
        store(&(q -> l1), ql1) *
        store(&(q -> l2), ql2) *
        sll(ql1, l1) *
        sll(ql2, l2)
  */
  push(&(q -> l2), x);
}

int dequeue(struct queue * q)
/*@ With x l
    Require store_queue(q, cons(x, l))
    Ensure __return == x && store_queue(q, l)
 */
{
  /*@ Assert exists ql1 ql2 l1 l2,
    q == q@pre &&
    cons(x, l) == app(l1, rev(l2)) &&
    store(&(q -> l1), ql1) *
    store(&(q -> l2), ql2) *
    sll(ql1, l1) *
    sll(ql2, l2)
  */
  if (q -> l1 == (void *) 0) {
    q -> l1 = reverse(q -> l2);
    q -> l2 = (void *) 0;
    /*@ Assert exists rev_l2 ql1,
      q == q@pre &&
      cons(x, l) == rev_l2 &&
      store(&(q -> l1), ql1) *
      store(&(q -> l2), 0) *
      sll(ql1, rev_l2)
    */
  }
  else {
    /*@ Assert exists ql1 ql2 l1_tail l2,
      q == q@pre &&
      ql1 != 0 &&
      cons(x, l) == app(cons(x, l1_tail), rev(l2)) &&
      store(&(q -> l1), ql1) *
      store(&(q -> l2), ql2) *
      sll(ql1, cons(x, l1_tail)) *
      sll(ql2, l2)
    */
  }
  /*@ Assert exists ql1 ql2 l1_tail l2,
    q == q@pre &&
    cons(x, l) == app(cons(x, l1_tail), rev(l2)) &&
    store(&(q -> l1), ql1) *
    store(&(q -> l2), ql2) *
    sll(ql1, cons(x, l1_tail)) *
    sll(ql2, l2)
  */
  return pop(&(q -> l1));
}
