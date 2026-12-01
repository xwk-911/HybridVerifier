#include "sll_def.h"

/*@ Import Coq Require Import sll_insert_sort_lib */

/*@ Extern Coq (Permutation: list Z -> list Z -> Prop)
               (increasing: list Z -> Prop)
 */

struct list *insertion(struct list *p, struct list *node)
  /*@ With R a
      Require node != 0 &&
              (sll(p, R) * data_at(&(node->data), int, a)
                         * undef_data_at(&(node->next), struct list *))
      Ensure exists T,
             sll(__return, T) && Permutation(app(R, cons(a, nil)), T) &&
             (increasing(R) => increasing(T))
  */
{
    struct list *res = p;
    struct list **link = &res;
    /*@ Inv NL("link points into res; all nodes before *link have data < a; node is disjoint from res with data == a and writable next.") */
    while (*link != (void *)0 && (*link)->data < node->data)
        link = &(*link)->next;
    node->next = *link;
    *link = node;
    return res;
}

struct list *detach_head(struct list **pp)
  /*@ With p L
      Require p != 0 &&
              (data_at(pp, struct list *, p) * sll(p, L))
      Ensure exists q a T,
             L == cons(a, T) &&
             __return != 0 &&
             (data_at(pp, struct list *, q) * sll(q, T) *
              data_at(&(__return->data), int, a) *
              undef_data_at(&(__return->next), struct list *))
  */
{
    struct list *node = *pp;
    *pp = node->next;
    return node;
}

struct list *insertion_sort(struct list *p)
  /*@ With L
      Require sll(p, L)
      Ensure exists T, sll(__return, T) &&
             Permutation(L, T) &&
             NL("The returned list is in nondecreasing order.")
  */
{
    if (p == (void *)0) return (void *)0;
    struct list *res = detach_head(&p);
    res->next = (void *)0;
    /*@ Inv
          NL("The lists at res and p own disjoint nodes.") &&
          NL("p roots the unprocessed suffix of L.") &&
          NL("res holds a permutation of the processed prefix.") &&
          NL("The values at res are in nondecreasing order.")
    */
    while (p != (void *)0) {
        struct list *node = detach_head(&p);
        res = insertion(res, node);
    }
    return res;
}
