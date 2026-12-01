#include "sll_def.h"

int length(struct list *p)
{
   int n = 0;

   while (p) {
      n++;
      p = p -> next;
   }
   return n;
}

struct list *reverse(struct list *p)
{
   struct list * w = (void *) 0, * v = p;

   while (v) {
      struct list * t = v -> next;
      v -> next = w;
      w = v;
      v = t;
   }
   return w;
}

struct list *append(struct list *x, struct list *y)
{
  struct list *t, *u;
  if (x == (void *)0) {
    return y;
  } else {
    t = x;
    u = t -> next;

    while (u != (void *)0) {
      t = u;
      u = t -> next;
    }
    t -> next = y;
    return x;
  }
}
