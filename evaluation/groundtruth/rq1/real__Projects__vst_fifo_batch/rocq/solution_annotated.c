struct elem {
    int a;
    int b;
    struct elem *next;
};
struct fifo {
    struct elem *head;
    struct elem *tail;
};
/*@ Extern Coq (Fifo : Z -> list Z -> list Z -> Assertion)
    (Contents : Z -> Z -> list Z -> list Z -> Assertion)
    (PairSeg : Z -> Z -> list Z -> list Z -> Assertion)
    (Element : Z -> Z -> Z -> Z -> Assertion) (EmptyFlag : list Z -> Z -> Prop) */
/*@ Import Coq Require Import PVbench.Projects.vst_fifo_batch.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Projects.vst_fifo_batch.rocq.helper_lib */
struct elem *alloc_elem(void)
/*@ Require emp Ensure __return != 0 && __return->a == 0 && __return->b == 0 && __return->next == 0 */;
void release_elem(struct elem *p)
/*@ Require exists a b next, p->a == a && p->b == b && p->next == next && emp Ensure emp */;
struct fifo *alloc_fifo(void)
/*@ Require emp Ensure __return != 0 && __return->head == 0 && __return->tail == 0 */;
void release_fifo(struct fifo *q)
/*@ Require exists head tail, q->head == head && q->tail == tail && emp Ensure emp */;
static struct fifo *fifo_new(void)
/*@ Require emp Ensure Fifo(__return,nil,nil) */
{
    struct fifo *q = alloc_fifo();
    q->head = 0;
    q->tail = 0;
    return q;
}
static struct elem *make_elem(int a, int b)
/*@ Require emp Ensure Element(__return,a,b,0) */
{
    struct elem *p = alloc_elem();
    p->a = a;
    p->b = b;
    return p;
}
static void fifo_put(struct fifo *q, struct elem *p)
/*@ With xs ys a b next Require Fifo(q,xs,ys) * Element(p,a,b,next)
 Ensure Fifo(q,app(xs,cons(a,nil)),app(ys,cons(b,nil))) */
{
    /*@ Assert exists head tail, q == q@pre && p == p@pre &&
        q->head == head && q->tail == tail && Contents(head,tail,xs,ys) *
        store(&(p->a),a) * store(&(p->b),b) * store(&(p->next),next) */
    struct elem *h;
    struct elem *t;
    p->next = 0;
    h = q->head;
    if (h == 0) {
        q->head = p;
        q->tail = p;
    } else {
        /*@ Assert exists tail ax ay va vb, q == q@pre && p == p@pre && h != 0 &&
            xs == app(ax,cons(va,nil)) && ys == app(ay,cons(vb,nil)) &&
            q->head == h && q->tail == tail && PairSeg(h,tail,ax,ay) *
            store(&(tail->a),va) * store(&(tail->b),vb) * store(&(tail->next),0) *
            Element(p,a,b,0) * has_permission(&t) */
        t = q->tail;
        t->next = p;
        q->tail = p;
    }
}
static int fifo_empty(struct fifo *q)
/*@ With xs ys Require Fifo(q,xs,ys) Ensure EmptyFlag(xs,__return) && Fifo(q,xs,ys) */
{
    /*@ Assert exists head tail, q == q@pre &&
        q->head == head && q->tail == tail && Contents(head,tail,xs,ys) */
    struct elem *h;
    h = q->head;
    return h == 0;
}
static struct elem *fifo_get(struct fifo *q)
/*@ With a b xs ys Require Fifo(q,cons(a,xs),cons(b,ys))
 Ensure exists next, Element(__return,a,b,next) * Fifo(q,xs,ys) */
{
    /*@ Assert exists head tail next, q == q@pre && head != 0 &&
        q->head == head && q->tail == tail && store(&(head->a),a) *
        store(&(head->b),b) * store(&(head->next),next) * Contents(next,tail,xs,ys) */
    struct elem *h;
    struct elem *next;
    h = q->head;
    next = h->next;
    q->head = next;
    return h;
}
static void fifo_dispose(struct fifo *q)
/*@ Require Fifo(q,nil,nil) Ensure emp */
{
    /*@ Assert exists tail, q == q@pre && q->head == 0 && q->tail == tail && emp */
    release_fifo(q);
}
static void fifo_fill(struct fifo *q, int *first, int *second, int n)
/*@ With xs ys initial_x initial_y Require 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(ys) == n &&
    Fifo(q,initial_x,initial_y) * IntArray::full(first,n,xs) * IntArray::full(second,n,ys)
 Ensure Fifo(q,app(initial_x,xs),app(initial_y,ys)) * IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
{
    int i = 0;
    /*@ Assert q == q@pre && first == first@pre && second == second@pre && n == n@pre && i == 0 &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(ys) == n &&
        Fifo(q,app(initial_x,sublist(0,i,xs)),app(initial_y,sublist(0,i,ys))) *
        IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
    /*@ Inv q == q@pre && first == first@pre && second == second@pre && n == n@pre &&
        0 <= i && i <= n && 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(ys) == n &&
        Fifo(q,app(initial_x,sublist(0,i,xs)),app(initial_y,sublist(0,i,ys))) *
        IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
    while (i < n) {
        struct elem *p = make_elem(first[i], second[i]);
        fifo_put(q, p);
        i++;
    }
}
static int fifo_drain(struct fifo *q, int *first, int *second, int n)
/*@ With xs ys old_first old_second Require 0 <= n && n <= 10000 &&
    Zlength(xs) == n && Zlength(ys) == n && Zlength(old_first) == n && Zlength(old_second) == n &&
    Fifo(q,xs,ys) * IntArray::full(first,n,old_first) * IntArray::full(second,n,old_second)
 Ensure __return == n && Fifo(q,nil,nil) * IntArray::full(first,n,xs) * IntArray::full(second,n,ys) */
{
    int i = 0;
    /*@ Assert q == q@pre && first == first@pre && second == second@pre && n == n@pre && i == 0 &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(ys) == n && Zlength(old_first) == n && Zlength(old_second) == n &&
        xs == app(nil,xs) && ys == app(nil,ys) && Fifo(q,xs,ys) *
        IntArray::full(first,n,app(nil,sublist(i,n,old_first))) * IntArray::full(second,n,app(nil,sublist(i,n,old_second))) */
    /*@ Inv exists ax ay rx ry, q == q@pre && first == first@pre && second == second@pre && n == n@pre &&
        0 <= n && n <= 10000 && 0 <= i && i <= n && Zlength(xs) == n && Zlength(ys) == n &&
        Zlength(old_first) == n && Zlength(old_second) == n && xs == app(ax,rx) && ys == app(ay,ry) &&
        Zlength(ax) == i && Zlength(ay) == i && Fifo(q,rx,ry) *
        IntArray::full(first,n,app(ax,sublist(i,n,old_first))) * IntArray::full(second,n,app(ay,sublist(i,n,old_second))) */
    while (!fifo_empty(q)) {
        /*@ Assert exists ax ay a b rx ry, q == q@pre && first == first@pre && second == second@pre && n == n@pre &&
            0 <= n && n <= 10000 && 0 <= i && i < n && Zlength(xs) == n && Zlength(ys) == n &&
            Zlength(old_first) == n && Zlength(old_second) == n && xs == app(ax,cons(a,rx)) && ys == app(ay,cons(b,ry)) &&
            Zlength(ax) == i && Zlength(ay) == i && Fifo(q,cons(a,rx),cons(b,ry)) *
            IntArray::full(first,n,app(ax,sublist(i,n,old_first))) * IntArray::full(second,n,app(ay,sublist(i,n,old_second))) */
        struct elem *p = fifo_get(q);
        /*@ Assert exists a b next ax ay rx ry, q == q@pre && first == first@pre && second == second@pre && n == n@pre &&
            0 <= n && n <= 10000 && 0 <= i && i < n && Zlength(xs) == n && Zlength(ys) == n &&
            Zlength(old_first) == n && Zlength(old_second) == n && xs == app(ax,cons(a,rx)) && ys == app(ay,cons(b,ry)) &&
            Zlength(ax) == i && Zlength(ay) == i && Fifo(q,rx,ry) * store(&(p->a),a) * store(&(p->b),b) * store(&(p->next),next) *
            IntArray::full(first,n,app(ax,sublist(i,n,old_first))) * IntArray::full(second,n,app(ay,sublist(i,n,old_second))) */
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
