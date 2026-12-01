#include "sll_def.h"
struct queue {
  struct list * head;
  struct list * tail;
};

struct list * malloc_list_cell()
;

void free_list_cell(struct list * p)
;

struct queue * malloc_queue_cell()
;

void free_queue_cell(struct queue * p)
;

void enqueue(struct queue * q, int x)
{
  struct list * p;
  p = malloc_list_cell();
  q -> tail -> data = x;
  q -> tail -> next = p;
  q -> tail = p;
}

int dequeue(struct queue * q)
{
  int x0;
  struct list * p;
  p = q -> head;
  x0 = p -> data;
  q -> head = p -> next;
  free_list_cell(p);
  return x0;
}

struct queue * init_empty_queue()
{
  struct queue * q;
  q = malloc_queue_cell();
  q -> head = malloc_list_cell();
  q -> tail = q -> head;
  return q;
}
