#include "sll_def.h"
struct queue {
  struct list * head;
  struct list * tail;
};

/*@ Import Coq Require Import PVbench.Data_structures.sll_queue.rocq.spec_lib */
/*@ Extern Coq (store_queue : Z -> list Z -> Assertion) */
/*@ include strategies "sll_queue_store.strategies" */

struct list * malloc_list_cell()
  /*@ Require emp
      Ensure __return != 0 &&
             __return -> next == 0 &&
             __return -> data == 0
   */
  ;

void free_list_cell(struct list * p)
  /*@ Require exists x y, p -> next == x && p -> data == y && emp
      Ensure emp
   */
  ;

struct queue * malloc_queue_cell()
  /*@ Require emp
      Ensure __return != 0 &&
             __return -> head == 0 &&
             __return -> tail == 0
   */
  ;

void free_queue_cell(struct queue * p)
  /*@ Require exists x y, p -> head == x && p -> tail == y && emp
      Ensure emp
   */
  ;

void enqueue(struct queue * q, int x)
/*@ With l
    Require store_queue(q, l)
    Ensure store_queue(q, app(l, cons(x, nil)))
 */
{
  /*@ Assert exists qhead qtail u v,
        q == q@pre && x == x@pre &&
        qtail != 0 &&
        store(&(q -> head), qhead) *
        store(&(q -> tail), qtail) *
        store(&(qtail -> data), u) *
        store(&(qtail -> next), v) *
        sllseg(qhead, qtail, l)
  */
  struct list * p;
  p = malloc_list_cell();
  q -> tail -> data = x;
  q -> tail -> next = p;
  q -> tail = p;
}

int dequeue(struct queue * q)
/*@ With x l
    Require store_queue(q, cons(x, l))
    Ensure __return == x && store_queue(q, l)
 */
{
  /*@ Assert exists qhead qtail u v qheadnext,
        q == q@pre &&
        qhead != 0 && qtail != 0 &&
        store(&(q -> head), qhead) *
        store(&(q -> tail), qtail) *
        store(&(qhead -> data), x) *
        store(&(qhead -> next), qheadnext) *
        store(&(qtail -> data), u) *
        store(&(qtail -> next), v) *
        sllseg(qheadnext, qtail, l)
  */
  int x0;
  struct list * p;
  p = q -> head;
  x0 = p -> data;
  q -> head = p -> next;
  free_list_cell(p);
  return x0;
}

struct queue * init_empty_queue()
/*@ Require emp
    Ensure store_queue(__return, nil)
 */
{
  struct queue * q;
  q = malloc_queue_cell();
  q -> head = malloc_list_cell();
  q -> tail = q -> head;
  return q;
}
