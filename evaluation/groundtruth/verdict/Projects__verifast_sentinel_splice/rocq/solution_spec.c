#include "sll_def.h"
struct queue {
    struct list *first;
    struct list *last;
};
/*@ Extern Coq (Queue : Z -> list Z -> Assertion) (EmptyFlag : list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbench.Projects.verifast_sentinel_splice.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Projects.verifast_sentinel_splice.rocq.helper_lib */
struct list *alloc_node(void)
/*@ Require emp Ensure __return != 0 && __return->data == 0 && __return->next == 0 */;
void release_node(struct list *p)
/*@ Require exists value next, p->data == value && p->next == next && emp Ensure emp */;
struct queue *alloc_queue(void)
/*@ Require emp Ensure __return != 0 && __return->first == 0 && __return->last == 0 */;
void release_queue(struct queue *q)
/*@ Require exists first last, q->first == first && q->last == last && emp Ensure emp */;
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
/*@ With xs ys old Require 0 <= n && 0 <= m && n+m <= 10000 &&
    Zlength(xs) == n && Zlength(ys) == m && Zlength(old) == n+m &&
    IntArray::full(left,n,xs) * IntArray::full(right,m,ys) * IntArray::full(out,n+m,old)
 Ensure __return == n+m && IntArray::full(left,n,xs) * IntArray::full(right,m,ys) *
    IntArray::full(out,n+m,app(xs,ys)) */
{
    struct queue *first = queue_create();
    struct queue *second = queue_create();
    queue_fill(first, left, n);
    queue_fill(second, right, m);
    queue_splice(first, second);
    
    int count = queue_drain(first, out, n+m) /*@ where xs=app(xs,ys),old=old */;
    queue_dispose(first);
    return count;
}
