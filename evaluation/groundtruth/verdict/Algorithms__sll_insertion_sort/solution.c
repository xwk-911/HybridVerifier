#include "sll_def.h"

struct list * insertion(struct list * p, struct list * node)
{
  struct list * res = p;
  struct list * * p2 = & res;

  while (* p2 != (void * )0 && (* p2) -> data < node -> data) {
    p2 = &((* p2) -> next);
  }

  node -> next = * p2;
  * p2 = node;

  return res;
}

struct list * insertion_sort(struct list * x)
{
  struct list * res = (void *)0, * p = x, * q;

  while (p != (void * )0) {
    q = p -> next;
    res = insertion(res, p);
    p = q;
  }
  return res;
}
