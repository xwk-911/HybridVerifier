#include "sll_def.h"
struct queue {
    struct list *first;
    struct list *last;
};

/*@ Import Coq Require Import PVbench.Projects.verifast_sentinel_splice.rocq.spec_lib */
/*@ Extern Coq (sentinel_queue : Z -> list Z -> Assertion) */

struct list *alloc_node(void)
/*@ Require emp Ensure __return != 0 && __return->data == 0 && __return->next == 0 */;
void release_node(struct list *p)
/*@ Require exists value next, p->data == value && p->next == next && emp Ensure emp */;
struct queue *alloc_queue(void)
/*@ Require emp Ensure __return != 0 && __return->first == 0 && __return->last == 0 */;
void release_queue(struct queue *q)
/*@ Require exists first last, q->first == first && q->last == last && emp Ensure emp */;
static struct queue *queue_create(void)
/*@ Require emp Ensure sentinel_queue(__return, nil) */
{
    struct queue *q = alloc_queue();
    struct list *sentinel = alloc_node();
    q->first = sentinel;
    q->last = sentinel;
    return q;
}
static void queue_put(struct queue *q, int value)
/*@ With xs
 Require sentinel_queue(q,xs)
 Ensure sentinel_queue(q,app(xs,cons(value,nil))) */
{
    /*@ sentinel_queue(q,xs) which implies
        exists f t, q != 0 && t != 0 &&
        q->first == f && q->last == t &&
        sllseg(f,t,xs) * (t->data == 0) && t->next == 0 */


    struct list *sentinel = alloc_node();
    q->last->next = sentinel;
    q->last->data = value;
    q->last = sentinel;
}
static int queue_get(struct queue *q)
/*@ With xs
 Require xs != nil && sentinel_queue(q,xs)
 Ensure __return == Znth(0,xs,0) &&
    sentinel_queue(q,sublist(1,Zlength(xs),xs)) */
{
    /*@ xs != nil && sentinel_queue(q,xs) which implies
        exists f t h tail next, q != 0 && t != 0 &&
        xs == cons(h,tail) && f != 0 &&
        q->first == f && q->last == t &&
        f->data == h && f->next == next && sllseg(next,t,tail) *
        (t->data == 0) && t->next == 0 */
    struct list *first = q->first;
    int value = first->data;
    q->first = first->next;
    release_node(first);
    return value;
}
static int queue_empty(struct queue *q)
/*@ With xs
 Require sentinel_queue(q,xs)
 Ensure ((__return == 1 && xs == nil) ||
         (__return == 0 && xs != nil)) && sentinel_queue(q,xs) */
{
    /*@ sentinel_queue(q,xs) which implies
        exists f t, q != 0 && t != 0 &&
        q->first == f && q->last == t &&
        sllseg(f,t,xs) * (t->data == 0) && t->next == 0 */


    return q->first == q->last;
}
static void queue_dispose(struct queue *q)
/*@ Require sentinel_queue(q,nil) Ensure emp */
{

    /*@ sentinel_queue(q,nil) which implies
        exists t, q != 0 && t != 0 && q->first == t && q->last == t &&
        t->data == 0 && t->next == 0 */
    release_node(q->first);
    release_queue(q);
}
static void queue_fill(struct queue *q, int *values, int n)
/*@ With xs
 Require 0 <= n && n <= 10000 && Zlength(xs) == n &&
    sentinel_queue(q,nil) * IntArray::full(values,n,xs)
 Ensure sentinel_queue(q,xs) * IntArray::full(values,n,xs) */
{
    int i = 0;

    /*@ Inv Assert q == q@pre && values == values@pre && n == n@pre &&
        0 <= i && i <= n && n <= 10000 && Zlength(xs) == n &&
        sentinel_queue(q,sublist(0,i,xs)) * IntArray::full(values,n,xs) */
    while (i < n) {
        queue_put(q, values[i]);
        i++;
    }
}
static int queue_drain(struct queue *q, int *out, int n)
/*@ With xs old
 Require 0 <= n && n <= 10000 && Zlength(xs) == n &&
    Zlength(old) == n && sentinel_queue(q,xs) * IntArray::full(out,n,old)
 Ensure __return == n && sentinel_queue(q,nil) * IntArray::full(out,n,xs) */
{
    int i = 0;

    /*@ Inv Assert q == q@pre && out == out@pre && n == n@pre &&
        0 <= i && i <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
        sentinel_queue(q,sublist(i,n,xs)) *
        IntArray::full(out,n,app(sublist(0,i,xs),sublist(i,n,old))) */
    while (!queue_empty(q)) {
        /*@ Assert q == q@pre && out == out@pre && n == n@pre &&
            0 <= i && i < n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
            sublist(i,n,xs) != nil && sentinel_queue(q,sublist(i,n,xs)) *
            IntArray::full(out,n,app(sublist(0,i,xs),sublist(i,n,old))) */
        int value = queue_get(q);
        out[i] = value;
        i++;
    }
    return i;
}
static void queue_splice(struct queue *first, struct queue *second)
/*@ With xs ys
 Require sentinel_queue(first,xs) * sentinel_queue(second,ys)
 Ensure sentinel_queue(first,app(xs,ys)) */
{

    /*@ sentinel_queue(first,xs) * sentinel_queue(second,ys) which implies
        exists head1 end1 head2 end2, first != 0 && second != 0 && end1 != 0 && end2 != 0 &&
        first->first == head1 && first->last == end1 &&
        second->first == head2 && second->last == end2 &&
        sllseg(head1,end1,xs) * (end1->data == 0) && end1->next == 0 &&
        sllseg(head2,end2,ys) * (end2->data == 0) && end2->next == 0 */
    struct list *l1 = first->last;
    struct list *f2 = second->first;
    struct list *l2 = second->last;
    if (f2 == l2) {
        /*@ Assert exists head1, first != 0 && second != 0 && l1 != 0 && l2 != 0 &&
            f2 == l2 && ys == nil &&
            first->first == head1 && first->last == l1 &&
            second->first == l2 && second->last == l2 &&
            sllseg(head1,l1,xs) * (l1->data == 0) && l1->next == 0 &&
            l2->data == 0 && l2->next == 0 */
        release_node(l2);
        release_queue(second);
    } else {
        /*@ f2 != l2 && sllseg(f2,l2,ys) which implies
            exists h tail next, ys == cons(h,tail) && f2 != 0 &&
            f2->data == h && f2->next == next && sllseg(next,l2,tail) */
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

    int count = queue_drain(first, out, n+m)                                   ;
    queue_dispose(first);
    return count;
}
