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

{
    struct fifo *q = alloc_fifo();
    q->head = 0;
    q->tail = 0;
    return q;
}
static struct elem *make_elem(int a, int b)

{
    struct elem *p = alloc_elem();
    p->a = a;
    p->b = b;
    return p;
}
static void fifo_put(struct fifo *q, struct elem *p)

{
    
    struct elem *h;
    struct elem *t;
    p->next = 0;
    h = q->head;
    if (h == 0) {
        q->head = p;
        q->tail = p;
    } else {
        
        t = q->tail;
        t->next = p;
        q->tail = p;
    }
}
static int fifo_empty(struct fifo *q)

{
    
    struct elem *h;
    h = q->head;
    return h == 0;
}
static struct elem *fifo_get(struct fifo *q)

{
    
    struct elem *h;
    struct elem *next;
    h = q->head;
    next = h->next;
    q->head = next;
    return h;
}
static void fifo_dispose(struct fifo *q)

{
    
    release_fifo(q);
}
static void fifo_fill(struct fifo *q, int *first, int *second, int n)

{
    int i = 0;
    
    
    while (i < n) {
        struct elem *p = make_elem(first[i], second[i]);
        fifo_put(q, p);
        i++;
    }
}
static int fifo_drain(struct fifo *q, int *first, int *second, int n)

{
    int i = 0;
    
    
    while (!fifo_empty(q)) {
        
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
