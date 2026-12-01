#include "sll_def.h"

/*@ Import Coq Require Import sll_insert_sort_lib */

/*@ Extern Coq (Permutation: list Z -> list Z -> Prop)
               (increasing: list Z -> Prop)
               (insert: Z -> list Z -> list Z)
 */

struct list *insertion(struct list *p, struct list *node)
  /*@ With l a
      Require node != 0 && data_at(&(node->data), int, a) * sll(p, l) * undef_data_at(&(node->next), struct list *)
      Ensure exists l0, __return != 0 && l0 == insert(a, l) && (forall (i: Z) (j: Z), (0 <= i && i < j && j < Zlength(l0)) => (Znth(i, l0, 0) < Znth(j, l0, 0))) && sll(__return, l0)
  */
{
    struct list *res = p;
    struct list **p2 = &res;
    /*@ Inv NL("p2 traverses the prefix of l whose elements are strictly less than a, separating prefix and suffix without overlap; node is disjoint with data == a.") */
    while (*p2 != (void *)0 && (*p2)->data < node->data) {
        p2 = &((*p2)->next);
    }
    node->next = *p2;
    *p2 = node;
    return res;
}

struct list *insertion_sort(struct list *x)
  /*@ With l
      Require sll(x, l)
      Ensure exists l0, Permutation(l, l0) && increasing(l0) && sll(__return, l0)
  */
{
    struct list *res = (void *)0, *p = x, *q;
    /*@ Inv NL("res and p own disjoint lists partitioning l; res is a nondecreasing permutation of the processed prefix and p roots the unprocessed suffix.") */
    while (p != (void *)0) {
        q = p->next;
        res = insertion(res, p);
        p = q;
    }
    return res;
}
