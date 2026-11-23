#include "sll_def.h"

/*@ Import Coq Require Import sll_insert_sort_lib */

/*@ Extern Coq (Permutation: list Z -> list Z -> Prop)
               (increasing: list Z -> Prop)
               (insert: Z -> list Z -> list Z)
               (strict_upperbound: Z -> list Z -> Prop)
 */

struct list * insertion(struct list * p, struct list * node)
  /*@ With l a
      Require node != 0 && node->data == a && 
              sll(p, l) * 
              undef_data_at(&(node->next), struct list*) 
      Ensure exists l0,
              l0 == insert(a, l) && sll(__return, l0)
   */
{
  struct list * res = p;
  struct list * * p2 = & res;
  /*@ Inv exists p2_value_86_v p2_87_value l1_88 l2_89 ,
l == app(l1_88, l2_89) && 
strict_upperbound(a, l1_88) && 
node@pre !=  0  && 
data_at ( (&node) , struct list* , node@pre ) * 
data_at ( &(node@pre->data) , int , a ) * 
data_at ( (&p2) , struct list** , p2_87_value ) * 
sllbseg ((&res), p2_87_value, l1_88) * 
data_at ( p2_87_value , struct list* , p2_value_86_v ) * 
sll (p2_value_86_v, l2_89) * 
undef_data_at ( &(node@pre->next) , struct list* ) * 
data_at ( (&p) , struct list* , p@pre ) */
  while (* p2 != (void * )0 && (* p2) -> data < node -> data) {
    /*@ exists l2, *p2 != 0 && sll(*p2, l2)
        which implies 
        exists l3, l2 == cons((*p2)->data, l3) && sll((*p2)->next, l3)
    */
    p2 = &((* p2) -> next);
  }
  node -> next = * p2;
  * p2 = node;
  /*@ exists l1, ((* p2) == node) && sllbseg(&res, p2, l1)
      which implies
      sllseg(res, node, l1) && p2 == p2
   */
  return res;
}

struct list * insertion_sort(struct list * x)
  /*@ With l
      Require sll(x, l)
      Ensure exists l0,
               Permutation(l, l0) && increasing(l0) &&
               sll(__return, l0)
   */
{
  struct list * res = (void *)0, * p = x, * q;
  /*@ Inv exists p_181_value res_182_value l0_183 l1_184 l2_185 ,
l == app(l1_184, l2_185) && 
Permutation(l1_184, l0_183) && 
increasing(l0_183) && 
data_at ( (&res) , struct list* , res_182_value ) * 
sll (res_182_value, l0_183) * 
data_at ( (&p) , struct list* , p_181_value ) * 
sll (p_181_value, l2_185) * 
undef_data_at ( (&q) , struct list* ) * 
data_at ( (&x) , struct list* , x@pre ) */
  while (p != (void * )0) {
    /*@ exists l2, p != 0 && sll(p, l2)
        which implies 
        exists l3, l2 == cons(p->data, l3) && sll(p->next, l3)
    */
    q = p -> next;
    res = insertion(res, p);
    p = q;
  }
  return res;
}
