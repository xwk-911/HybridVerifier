struct elem {
    int a;
    int b;
    struct elem *next;
};
struct fifo {
    struct elem *head;
    struct elem *tail;
};
struct elem *alloc_elem(void)
;
void release_elem(struct elem *p)
;
struct fifo *alloc_fifo(void)
;
void release_fifo(struct fifo *q)
;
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
{
    struct fifo *q = fifo_new();
    fifo_fill(q, first, second, n);
    int count = fifo_drain(q, out_first, out_second, n);
    fifo_dispose(q);
    return count;
}
