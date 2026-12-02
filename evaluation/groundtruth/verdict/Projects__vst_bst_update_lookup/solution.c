struct tree {
    int key;
    void *value;
    struct tree *left;
    struct tree *right;
};
typedef struct tree **treebox;
struct tree *alloc_tree(void)
;
treebox alloc_box(void)
;
void release_tree(struct tree *p)
;
void release_box(treebox b)
;
static treebox treebox_new(void)
{
    treebox b = alloc_box();
    *b = 0;
    return b;
}
static void insert(treebox t, int x, void *value)
{
    struct tree *p;
    for (;;) {
        p = *t;
        if (p == 0) {
            p = alloc_tree();
            p->key = x;
            p->value = value;
            p->left = 0;
            p->right = 0;
            *t = p;
            return;
        } else {
            int y = p->key;
            if (x < y) {
                t = &p->left;
            } else if (y < x) {
                t = &p->right;
            } else {
                p->value = value;
                return;
            }
        }
    }
}
static void *lookup(treebox b, int x)
{
    struct tree *p;
    void *v;
    p = *b;
    while (p != 0) {
        int y = p->key;
        if (x < y) {
            p = p->left;
        } else if (y < x) {
            p = p->right;
        } else {
            v = p->value;
            return v;
        }
    }
    return 0;
}
static void tree_free(struct tree *p)
{
    if (p != 0) {
        struct tree *pa = p->left;
        struct tree *pb = p->right;
        release_tree(p);
        tree_free(pa) ;
        tree_free(pb) ;
    }
}
static void treebox_free(treebox b)
{
    struct tree *t = *b;
    tree_free(t);
    release_box(b);
}
static void bst_build(treebox b, int *keys, void **values, int n)
{
    int i = 0;
    while (i < n) {
        insert(b, keys[i], values[i]);
        i++;
    }
}
static int bst_query(treebox b, int *queries, int m, void **out)
{
    int i = 0;
    while (i < m) {
        out[i] = lookup(b, queries[i]);
        i++;
    }
    return i;
}
int bst_update_lookup_client(int *keys, void **values, int n, int *queries, int m, void **out)
{
    treebox b = treebox_new();
    bst_build(b, keys, values, n);
    int count = bst_query(b, queries, m, out) ;
    treebox_free(b);
    return count;
}
