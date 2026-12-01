struct list {
  int data;
  struct list *next;
  struct list *prev;
};

struct queue {
  struct list * head;
  struct list * tail;
};

struct list * malloc_list_cell()
;

void free_list_cell(struct list * p)
;

void enqueue(struct queue * q, int x)
{
  struct list * p = malloc_list_cell();
  p -> data = x;
  if (q -> head == (void *)0) {
    q -> head = p;
    q -> tail = p;
    p -> next = (void *)0;
    p -> prev = (void *)0;
  }
  else {
    q -> tail -> next = p;
    p -> prev = q -> tail;
    q -> tail = p;
    p -> next = (void *)0;
  }
}

int dequeue(struct queue * q)
{
  struct list * p = q -> head;
  int x0 = p -> data;
  q -> head = p -> next;
  free_list_cell(p);
  if (q -> head == (void *)0) {
    q -> tail = (void *)0;
  }
  else {
    q -> head -> prev = (void *)0;
  }
  return x0;
}
