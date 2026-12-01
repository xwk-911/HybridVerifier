struct elem {
    int a;
    int b;
    struct elem *next;
};
struct fifo {
    struct elem *head;
    struct elem *tail;
};

/*@ Import Coq Require Import PVbench.Projects.vst_fifo_batch.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Projects.vst_fifo_batch.rocq.fifo_predicates */
/*@ Extern Coq
    (fifo_rep : Z -> list Z -> list Z -> Assertion)
    (fifo_chain : Z -> Z -> list Z -> list Z -> Assertion)
    (pair_seg : Z -> Z -> list Z -> list Z -> Assertion)
    (sublist : {A} -> Z -> Z -> list A -> list A)
    (Znth : {A} -> Z -> list A -> A -> A)
    (IntArray::full : Z -> Z -> list Z -> Assertion)
 */
/*@ include strategies "int_array.strategies" */

struct elem *alloc_elem(void)
/*@ Require emp Ensure __return != 0 && __return->a == 0 && __return->b == 0 && __return->next == 0 */;
void release_elem(struct elem *p)
/*@ Require exists a b next, p->a == a && p->b == b && p->next == next && emp Ensure emp */;
struct fifo *alloc_fifo(void)
/*@ Require emp Ensure __return != 0 && __return->head == 0 && __return->tail == 0 */;
void release_fifo(struct fifo *q)
/*@ Require exists head tail, q->head == head && q->tail == tail && emp Ensure emp */;
static struct fifo *fifo_new(void)
/*@ Require emp Ensure fifo_rep(__return, nil, nil) */
{
    struct fifo *q = alloc_fifo();
    q->head = 0;
    q->tail = 0;
    return q;
}
static struct elem *make_elem(int a, int b)
/*@ Require emp Ensure __return != 0 &&
    __return->a == a && __return->b == b && __return->next == 0 */
{
    struct elem *p = alloc_elem();
    p->a = a;
    p->b = b;
    return p;
}
static void fifo_put(struct fifo *q, struct elem *p)
/*@ With xs ys a b next
 Require p != 0 && fifo_rep(q,xs,ys) *
    (p->a == a && p->b == b && p->next == next)
 Ensure fifo_rep(q,app(xs,cons(a,nil)),app(ys,cons(b,nil))) */
{

    struct elem *h;
    struct elem *t;
    p->next = 0;
    /*@ fifo_rep(q,xs,ys) which implies
        exists head tail, q->head == head && q->tail == tail &&
        fifo_chain(head,tail,xs,ys) */
    h = q->head;
    if (h == 0) {
        q->head = p;
        q->tail = p;
    } else {
        /*@ exists tail, h != 0 && q->tail == tail && fifo_chain(h,tail,xs,ys) which implies
            exists tail us vs a0 b0, q->tail == tail &&
            xs == app(us,cons(a0,nil)) && ys == app(vs,cons(b0,nil)) &&
            tail != 0 && pair_seg(h,tail,us,vs) *
            (tail->a == a0 && tail->b == b0 && tail->next == 0) */
        t = q->tail;
        t->next = p;
        q->tail = p;
    }
}
static int fifo_empty(struct fifo *q)
/*@ With xs ys Require fifo_rep(q,xs,ys)
 Ensure ((__return == 1 && xs == nil && ys == nil) ||
         (__return == 0 && 0 < Zlength(xs) && 0 < Zlength(ys))) &&
        fifo_rep(q,xs,ys) */
{

    struct elem *h;
    /*@ fifo_rep(q,xs,ys) which implies
        exists head tail, q->head == head && q->tail == tail &&
        ((head == 0 && xs == nil && ys == nil) ||
         (head != 0 && 0 < Zlength(xs) && 0 < Zlength(ys))) &&
        fifo_chain(head,tail,xs,ys) */
    h = q->head;
    return h == 0;
}
static struct elem *fifo_get(struct fifo *q)
/*@ With xs ys Require 0 < Zlength(xs) && 0 < Zlength(ys) && fifo_rep(q,xs,ys)
 Ensure exists next, __return != 0 &&
    __return->a == Znth(0,xs,0) && __return->b == Znth(0,ys,0) &&
    __return->next == next &&
    fifo_rep(q,sublist(1,Zlength(xs),xs),sublist(1,Zlength(ys),ys)) */
{

    struct elem *h;
    struct elem *next;
    /*@ 0 < Zlength(xs) && 0 < Zlength(ys) && fifo_rep(q,xs,ys) which implies
        exists head tail link,
        head != 0 && q->head == head && q->tail == tail &&
        head->a == Znth(0,xs,0) && head->b == Znth(0,ys,0) && head->next == link &&
        fifo_chain(link,tail,sublist(1,Zlength(xs),xs),sublist(1,Zlength(ys),ys)) */
    h = q->head;
    next = h->next;
    q->head = next;
    return h;
}
static void fifo_dispose(struct fifo *q)
/*@ Require fifo_rep(q,nil,nil) Ensure emp */
{

    /*@ fifo_rep(q,nil,nil) which implies
        exists tail, q->head == 0 && q->tail == tail && emp */
    release_fifo(q);
}
static void fifo_fill(struct fifo *q, int *first, int *second, int n)
/*@ With xs ys Require 0 <= n && n <= 10000 &&
    Zlength(xs) == n && Zlength(ys) == n &&
    fifo_rep(q,nil,nil) * IntArray::full(first,n,xs) * IntArray::full(second,n,ys)
 Ensure fifo_rep(q,xs,ys) * IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
{
    int i = 0;

    /*@ Inv Assert 0 <= i && i <= n && n <= 10000 &&
        Zlength(xs) == n && Zlength(ys) == n &&
        fifo_rep(q,sublist(0,i,xs),sublist(0,i,ys)) *
        IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
    while (i < n) {
        struct elem *p = make_elem(first[i], second[i]);
        fifo_put(q, p);
        i++;
    }
}
static int fifo_drain(struct fifo *q, int *first, int *second, int n)
/*@ With xs ys old_first old_second
 Require 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(ys) == n &&
    Zlength(old_first) == n && Zlength(old_second) == n &&
    fifo_rep(q,xs,ys) * IntArray::full(first,n,old_first) * IntArray::full(second,n,old_second)
 Ensure __return == n && fifo_rep(q,nil,nil) *
    IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
{
    int i = 0;

    /*@ Inv Assert 0 <= i && i <= n && n <= 10000 &&
        Zlength(xs) == n && Zlength(ys) == n &&
        Zlength(old_first) == n && Zlength(old_second) == n &&
        fifo_rep(q,sublist(i,n,xs),sublist(i,n,ys)) *
        IntArray::full(first,n,app(sublist(0,i,xs),sublist(i,n,old_first))) *
        IntArray::full(second,n,app(sublist(0,i,ys),sublist(i,n,old_second))) */
    while (!fifo_empty(q)) {
        /*@ 0 <= i && i <= n && Zlength(xs) == n &&
            0 < Zlength(sublist(i,n,xs))
            which implies
            0 <= i && i < n && Zlength(xs) == n &&
            0 < Zlength(sublist(i,n,xs)) */

        struct elem *p = fifo_get(q);

        first[i] = p->a;
        second[i] = p->b;
        release_elem(p);
        i++;
    }
    return i;
}
int fifo_batch_client(int *first, int *second, int n, int *out_first, int *out_second)
/*@ With xs ys old_first old_second Require 0 <= n && n <= 10000 &&
    Zlength(xs) == n && Zlength(ys) == n && Zlength(old_first) == n && Zlength(old_second) == n &&
    IntArray::full(first,n,xs) * IntArray::full(second,n,ys) * IntArray::full(out_first,n,old_first) * IntArray::full(out_second,n,old_second)
 Ensure __return == n && IntArray::full(first,n,xs) * IntArray::full(second,n,ys) *
    IntArray::full(out_first,n,xs) * IntArray::full(out_second,n,ys) */
{
    struct fifo *q = fifo_new();
    fifo_fill(q, first, second, n);
    int count = fifo_drain(q, out_first, out_second, n);
    fifo_dispose(q);
    return count;
}
