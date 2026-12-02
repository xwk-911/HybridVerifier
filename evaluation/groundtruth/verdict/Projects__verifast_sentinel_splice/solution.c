#include "sll_def.h"
struct queue {
    struct list *first;
    struct list *last;
};
struct list *alloc_node(void)
;
void release_node(struct list *p)
;
struct queue *alloc_queue(void)
;
void release_queue(struct queue *q)
;
static struct queue *queue_create(void)
{
    struct queue *q = alloc_queue();
    struct list *sentinel = alloc_node();
    q->first = sentinel;
    q->last = sentinel;
    return q;
}
static void queue_put(struct queue *q, int value)
{
    struct list *sentinel = alloc_node();
    q->last->next = sentinel;
    q->last->data = value;
    q->last = sentinel;
}
static int queue_get(struct queue *q)
{
    struct list *first = q->first;
    int value = first->data;
    q->first = first->next;
    release_node(first);
    return value;
}
static int queue_empty(struct queue *q)
{
    return q->first == q->last;
}
static void queue_dispose(struct queue *q)
{
    release_node(q->first);
    release_queue(q);
}
static void queue_fill(struct queue *q, int *values, int n)
{
    int i = 0;
    while (i < n) {
        queue_put(q, values[i]);
        i++;
    }
}
static int queue_drain(struct queue *q, int *out, int n)
{
    int i = 0;
    while (!queue_empty(q)) {
        int value = queue_get(q);
        out[i] = value;
        i++;
    }
    return i;
}
static void queue_splice(struct queue *first, struct queue *second)
{
    struct list *l1 = first->last;
    struct list *f2 = second->first;
    struct list *l2 = second->last;
    if (f2 == l2) {
        release_node(l2);
        release_queue(second);
    } else {
        l1->next = f2->next;
        l1->data = f2->data;
        first->last = l2;
        release_node(f2);
        release_queue(second);
    }
}
int sentinel_splice_client(int *left, int n, int *right, int m, int *out)
{
    struct queue *first = queue_create();
    struct queue *second = queue_create();
    queue_fill(first, left, n);
    queue_fill(second, right, m);
    queue_splice(first, second);
    int count = queue_drain(first, out, n+m) ;
    queue_dispose(first);
    return count;
}
