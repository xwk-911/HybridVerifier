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
/*@ Require emp Ensure Queue(__return,nil) */
{
    struct queue *q = alloc_queue();
    struct list *sentinel = alloc_node();
    q->first = sentinel;
    q->last = sentinel;
    return q;
}
static void queue_put(struct queue *q, int value)
/*@ With xs Require Queue(q,xs) Ensure Queue(q,app(xs,cons(value,nil))) */
{
    /*@ Assert exists first last sentinel_value sentinel_next,
        q == q@pre && value == value@pre &&
        store(&(q->first),first) * store(&(q->last),last) * sllseg(first,last,xs) *
        store(&(last->data),sentinel_value) * store(&(last->next),sentinel_next) */
    struct list *sentinel = alloc_node();
    q->last->next = sentinel;
    q->last->data = value;
    q->last = sentinel;
}
static int queue_get(struct queue *q)
/*@ With value xs Require Queue(q,cons(value,xs)) Ensure __return == value && Queue(q,xs) */
{
    /*@ Assert exists first last next sentinel_value sentinel_next,
        q == q@pre && first != 0 && first != last &&
        store(&(q->first),first) * store(&(q->last),last) *
        store(&(first->data),value) * store(&(first->next),next) * sllseg(next,last,xs) *
        store(&(last->data),sentinel_value) * store(&(last->next),sentinel_next) */
    struct list *first = q->first;
    int value = first->data;
    q->first = first->next;
    release_node(first);
    return value;
}
static int queue_empty(struct queue *q)
/*@ With xs Require Queue(q,xs) Ensure EmptyFlag(xs,__return) && Queue(q,xs) */
{
    /*@ Assert exists first last sentinel_value sentinel_next, q == q@pre &&
        store(&(q->first),first) * store(&(q->last),last) * sllseg(first,last,xs) *
        store(&(last->data),sentinel_value) * store(&(last->next),sentinel_next) */
    return q->first == q->last;
}
static void queue_dispose(struct queue *q)
/*@ Require Queue(q,nil) Ensure emp */
{
    /*@ Assert exists first sentinel_value sentinel_next, q == q@pre && first != 0 &&
        store(&(q->first),first) * store(&(q->last),first) *
        store(&(first->data),sentinel_value) * store(&(first->next),sentinel_next) */
    release_node(q->first);
    release_queue(q);
}
static void queue_fill(struct queue *q, int *values, int n)
/*@ With xs initial Require 0 <= n && n <= 10000 && Zlength(xs) == n &&
    Queue(q,initial) * IntArray::full(values,n,xs)
 Ensure Queue(q,app(initial,xs)) * IntArray::full(values,n,xs) */
{
    int i = 0;
    /*@ Assert q == q@pre && values == values@pre && n == n@pre && i == 0 &&
        0 <= n && n <= 10000 && Zlength(xs) == n &&
        Queue(q,app(initial,sublist(0,i,xs))) * IntArray::full(values,n,xs) */
    /*@ Inv q == q@pre && values == values@pre && n == n@pre && 0 <= n && n <= 10000 &&
        0 <= i && i <= n && Zlength(xs) == n &&
        Queue(q,app(initial,sublist(0,i,xs))) * IntArray::full(values,n,xs) */
    while (i < n) {
        queue_put(q, values[i]);
        i++;
    }
}
static int queue_drain(struct queue *q, int *out, int n)
/*@ With xs old Require 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(old) == n &&
    Queue(q,xs) * IntArray::full(out,n,old)
 Ensure __return == n && Queue(q,nil) * IntArray::full(out,n,xs) */
{
    int i = 0;
    /*@ Assert q == q@pre && out == out@pre && n == n@pre && 0 <= n && n <= 10000 && i == 0 &&
        Zlength(xs) == n && Zlength(old) == n && xs == app(nil,xs) &&
        Queue(q,xs) * IntArray::full(out,n,app(nil,sublist(i,n,old))) */
    /*@ Inv exists done todo, q == q@pre && out == out@pre && n == n@pre && 0 <= n && n <= 10000 &&
        Zlength(xs) == n && Zlength(old) == n && xs == app(done,todo) && Zlength(done) == i && 0 <= i && i <= n &&
        Queue(q,todo) * IntArray::full(out,n,app(done,sublist(i,n,old))) */
    while (!queue_empty(q)) {
        /*@ Assert exists done value rest, q == q@pre && out == out@pre && n == n@pre && 0 <= n && n <= 10000 &&
            Zlength(xs) == n && Zlength(old) == n && xs == app(done,cons(value,rest)) && Zlength(done) == i && 0 <= i && i < n &&
            Queue(q,cons(value,rest)) * IntArray::full(out,n,app(done,sublist(i,n,old))) */
        int value = queue_get(q);
        out[i] = value;
        i++;
    }
    return i;
}
static void queue_splice(struct queue *first, struct queue *second)
/*@ With xs ys Require Queue(first,xs) * Queue(second,ys)
 Ensure Queue(first,app(xs,ys)) */
{
    /*@ Assert exists f1 l1 f2 l2 sv1 sn1 sv2 sn2,
        first == first@pre && second == second@pre &&
        first->first == f1 && first->last == l1 && second->first == f2 && second->last == l2 &&
        sllseg(f1,l1,xs) * store(&(l1->data),sv1) * store(&(l1->next),sn1) *
        sllseg(f2,l2,ys) * store(&(l2->data),sv2) * store(&(l2->next),sn2) */
    struct list *l1 = first->last;
    struct list *f2 = second->first;
    struct list *l2 = second->last;
    if (f2 == l2) {
        release_node(l2);
        release_queue(second);
    } else {
        /*@ Assert exists f1 sv1 sn1 sv2 sn2 value next rest,
            first == first@pre && second == second@pre && ys == cons(value,rest) &&
            f2 != l2 && f2 != 0 && first->first == f1 && first->last == l1 &&
            second->first == f2 && second->last == l2 &&
            sllseg(f1,l1,xs) * store(&(l1->data),sv1) * store(&(l1->next),sn1) *
            store(&(f2->data),value) * store(&(f2->next),next) * sllseg(next,l2,rest) *
            store(&(l2->data),sv2) * store(&(l2->next),sn2) */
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
    /*@ Assert left == left@pre && right == right@pre && out == out@pre && n == n@pre && m == m@pre &&
        0 <= n && 0 <= m && n+m <= 10000 && Zlength(xs) == n && Zlength(ys) == m &&
        Zlength(old) == n+m && Zlength(app(xs,ys)) == n+m &&
        has_permission(&second) * Queue(first,app(xs,ys)) *
        IntArray::full(left,n,xs) * IntArray::full(right,m,ys) * IntArray::full(out,n+m,old) */
    int count = queue_drain(first, out, n+m) /*@ where xs=app(xs,ys),old=old */;
    queue_dispose(first);
    return count;
}
