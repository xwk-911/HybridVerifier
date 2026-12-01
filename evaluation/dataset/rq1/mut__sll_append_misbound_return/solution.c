#include "sll_def.h"

int length(struct list *p)
  /*@ With l
      Require sll(p, l) && Zlength(l) <= 2147483647
      Ensure __return == Zlength(l) && sll(p@pre, l)
  */
{
    int n = 0;
    struct list *cur = p;
    /*@ Inv NL("cur points to the remaining suffix of l; n equals the number of traversed nodes; original list ownership from p@pre is preserved.") */
    while (cur != (void *)0) {
        n = n + 1;
        cur = cur->next;
    }
    return n;
}

struct list *reverse(struct list *p)
  /*@ With l
      Require sll(p, l)
      Ensure sll(__return, rev(l))
  */
{
    struct list *w = (void *)0, *v = p;
    /*@ Inv NL("w and v own disjoint lists; rev(w) ++ v equals the original sequence l.") */
    while (v != (void *)0) {
        struct list *t = v->next;
        v->next = w;
        w = v;
        v = t;
    }
    return w;
}

struct list *append(struct list *x, struct list *y)
  /*@ With l1 l2
      Require sll(x, l1) * sll(y, l2)
      Ensure exists h, sll(h, app(l1, l2))
  */
{
    struct list *t, *u;
    if (x == (void *)0) {
        return y;
    }
    t = x;
    u = t->next;
    /*@ Inv NL("t points to a node in x with next == u; the segment from x to t, node t, suffix u, and list y are disjoint and concatenate to l1 ++ l2.") */
    while (u != (void *)0) {
        t = u;
        u = t->next;
    }
    t->next = y;
    return x;
}
