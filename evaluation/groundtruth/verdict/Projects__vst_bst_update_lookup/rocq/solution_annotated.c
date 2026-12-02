struct tree {
    int key;
    void *value;
    struct tree *left;
    struct tree *right;
};
typedef struct tree **treebox;
/*@ Extern Coq (Tree :: *) (BContext :: *) */
/*@ Extern Coq (BEmpty : Tree) (BTop : BContext)
    (BNode : Z -> Z -> Tree -> Tree -> Tree) (Ordered : Tree -> Prop)
    (Insert : Tree -> Z -> Z -> Tree) (Lookup : Tree -> Z -> Z)
    (Plug : BContext -> Tree -> Tree) (Built : list Z -> list Z -> Z -> Tree)
    (Answers : Tree -> list Z -> list Z) (Expected : list Z -> list Z -> list Z -> list Z)
    (MapMatches : Tree -> list Z -> list Z -> Prop)
    (Heap : Z -> Tree -> Assertion) (Box : Z -> Tree -> Assertion)
    (BFrame : Z -> Z -> BContext -> Assertion) */
/*@ Import Coq Require Import PVbench.Projects.vst_bst_update_lookup.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Projects.vst_bst_update_lookup.rocq.helper_lib */
struct tree *alloc_tree(void)
/*@ Require emp Ensure __return != 0 && __return->key == 0 && __return->value == 0 && __return->left == 0 && __return->right == 0 */;
treebox alloc_box(void)
/*@ Require emp Ensure __return != 0 && *__return == 0 */;
void release_tree(struct tree *p)
/*@ Require exists key value left right, p->key == key && p->value == value && p->left == left && p->right == right && emp Ensure emp */;
void release_box(treebox b)
/*@ Require exists root, store(b,root) Ensure emp */;
static treebox treebox_new(void)
/*@ Require emp Ensure Box(__return,BEmpty) */
{
    treebox b = alloc_box();
    *b = 0;
    return b;
}
static void insert(treebox t, int x, void *value)
/*@ With tree Require Ordered(tree) && Box(t,tree)
 Ensure Ordered(Insert(tree,x@pre,value@pre)) && Box(t@pre,Insert(tree,x@pre,value@pre)) */
{
    struct tree *p;
    /*@ Assert t == t@pre && x == x@pre && value == value@pre && Ordered(tree) &&
        tree == Plug(BTop,tree) && Insert(tree,x,value) == Plug(BTop,Insert(tree,x,value)) &&
        Ordered(tree) && BFrame(t@pre,t,BTop) * Box(t,tree) * has_permission(&p) */
    /*@ Inv exists (context : BContext) (focus : Tree), x == x@pre && value == value@pre &&
        Ordered(tree) && Ordered(focus) && tree == Plug(context,focus) &&
        Insert(tree,x,value) == Plug(context,Insert(focus,x,value)) &&
        BFrame(t@pre,t,context) * Box(t,focus) * has_permission(&p) */
    for (;;) {
        /*@ Assert exists (context : BContext) (focus : Tree) (pointer : Z),
            x == x@pre && value == value@pre && Ordered(tree) && Ordered(focus) &&
            tree == Plug(context,focus) && Insert(tree,x,value) == Plug(context,Insert(focus,x,value)) &&
            BFrame(t@pre,t,context) * store(t,pointer) * Heap(pointer,focus) * has_permission(&p) */
        /*@ Given context focus pointer */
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
            /*@ Assert exists (lp : Z) (rp : Z) (k : Z) (old_value : Z) (lt : Tree) (rt : Tree),
                x == x@pre && value == value@pre && p != 0 && focus == BNode(k,old_value,lt,rt) &&
                Ordered(tree) && Ordered(focus) && tree == Plug(context,focus) &&
                Insert(tree,x,value) == Plug(context,Insert(focus,x,value)) &&
                BFrame(t@pre,t,context) * store(t,p) * store(&(p->key),k) * store(&(p->value),old_value) *
                store(&(p->left),lp) * store(&(p->right),rp) * Heap(lp,lt) * Heap(rp,rt) */
            /*@ Given lp rp k old_value lt rt */
            int y = p->key;
            if (x < y) {
                t = &p->left;
            } else if (y < x) {
                t = &p->right;
            } else {
                p->value = value;
                return;
            }
            /*@ Assert exists (context2 : BContext) (focus2 : Tree),
                x == x@pre && value == value@pre && Ordered(tree) && Ordered(focus2) &&
                tree == Plug(context2,focus2) && Insert(tree,x,value) == Plug(context2,Insert(focus2,x,value)) &&
                BFrame(t@pre,t,context2) * Box(t,focus2) * has_permission(&p) * has_permission(&y) */
        }
    }
}
static void *lookup(treebox b, int x)
/*@ With tree Require Ordered(tree) && Box(b,tree)
 Ensure __return == Lookup(tree,x) && Box(b,tree) */
{
    struct tree *p;
    void *v;
    /*@ Assert exists root, b == b@pre && x == x@pre && Ordered(tree) &&
        store(b,root) * Heap(root,tree) * has_permission(&p) * has_permission(&v) */
    p = *b;
    /*@ Assert b == b@pre && x == x@pre && Ordered(tree) &&
        tree == Plug(BTop,tree) && Lookup(tree,x) == Lookup(tree,x) &&
        BFrame(b,b,BTop) * store(b,p) * Heap(p,tree) * has_permission(&v) */
    /*@ Inv exists (context : BContext) (focus : Tree) (cursor : Z),
        b == b@pre && x == x@pre && Ordered(tree) && Ordered(focus) &&
        tree == Plug(context,focus) && Lookup(tree,x) == Lookup(focus,x) &&
        BFrame(b,cursor,context) * store(cursor,void *,p) * Heap(p,focus) * has_permission(&v) */
    while (p != 0) {
        /*@ Assert exists (context : BContext) (cursor : Z) (k : Z) (old_value : Z)
            (lt : Tree) (rt : Tree) (lp : Z) (rp : Z),
            b == b@pre && x == x@pre && p != 0 && Ordered(tree) && Ordered(BNode(k,old_value,lt,rt)) &&
            tree == Plug(context,BNode(k,old_value,lt,rt)) && Lookup(tree,x) == Lookup(BNode(k,old_value,lt,rt),x) &&
            BFrame(b,cursor,context) * store(cursor,void *,p) * store(&(p->key),k) * store(&(p->value),old_value) *
            store(&(p->left),lp) * store(&(p->right),rp) * Heap(lp,lt) * Heap(rp,rt) * has_permission(&v) */
        /*@ Given context cursor k old_value lt rt lp rp */
        int y = p->key;
        if (x < y) {
            p = p->left;
        } else if (y < x) {
            p = p->right;
        } else {
            v = p->value;
            return v;
        }
        /*@ Assert exists (context2 : BContext) (focus2 : Tree) (cursor2 : Z),
            b == b@pre && x == x@pre && Ordered(tree) && Ordered(focus2) &&
            tree == Plug(context2,focus2) && Lookup(tree,x) == Lookup(focus2,x) &&
            BFrame(b,cursor2,context2) * store(cursor2,void *,p) * Heap(p,focus2) * has_permission(&v) * has_permission(&y) */
    }
    return 0;
}
static void tree_free(struct tree *p)
/*@ With tree Require Heap(p,tree) Ensure emp */
{
    if (p != 0) {
        /*@ Assert exists (k : Z) (v : Z) (lt : Tree) (rt : Tree) (lp : Z) (rp : Z),
            p == p@pre && p != 0 && tree == BNode(k,v,lt,rt) &&
            store(&(p->key),k) * store(&(p->value),v) * store(&(p->left),lp) * store(&(p->right),rp) * Heap(lp,lt) * Heap(rp,rt) */
        /*@ Given k v lt rt lp rp */
        struct tree *pa = p->left;
        struct tree *pb = p->right;
        release_tree(p);
        tree_free(pa) /*@ where tree=lt */;
        tree_free(pb) /*@ where tree=rt */;
    }
}
static void treebox_free(treebox b)
/*@ With tree Require Box(b,tree) Ensure emp */
{
    /*@ Assert exists root, b == b@pre && store(b,root) * Heap(root,tree) */
    struct tree *t = *b;
    tree_free(t);
    release_box(b);
}
static void bst_build(treebox b, int *keys, void **values, int n)
/*@ With xs vs Require 0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(vs) == n &&
    Box(b,BEmpty) * IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs)
 Ensure Ordered(Built(xs,vs,n)) && MapMatches(Built(xs,vs,n),xs,vs) &&
    Box(b,Built(xs,vs,n)) * IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) */
{
    int i = 0;
    /*@ Assert b == b@pre && keys == keys@pre && values == values@pre && n == n@pre &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(vs) == n && i == 0 &&
        Ordered(Built(xs,vs,i)) && MapMatches(Built(xs,vs,i),sublist(0,i,xs),sublist(0,i,vs)) &&
        Box(b,Built(xs,vs,i)) * IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) */
    /*@ Inv b == b@pre && keys == keys@pre && values == values@pre && n == n@pre &&
        0 <= n && n <= 10000 && Zlength(xs) == n && Zlength(vs) == n && 0 <= i && i <= n &&
        Ordered(Built(xs,vs,i)) && MapMatches(Built(xs,vs,i),sublist(0,i,xs),sublist(0,i,vs)) &&
        Box(b,Built(xs,vs,i)) * IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) */
    while (i < n) {
        insert(b, keys[i], values[i]);
        i++;
    }
}
static int bst_query(treebox b, int *queries, int m, void **out)
/*@ With tree qs old Require Ordered(tree) && 0 <= m && m <= 10000 && Zlength(qs) == m && Zlength(old) == m &&
    Box(b,tree) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,old)
 Ensure __return == m && Box(b,tree) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,Answers(tree,qs)) */
{
    int i = 0;
    /*@ Inv b == b@pre && queries == queries@pre && m == m@pre && out == out@pre &&
        Ordered(tree) && 0 <= m && m <= 10000 && Zlength(qs) == m && Zlength(old) == m && 0 <= i && i <= m &&
        Box(b,tree) * IntArray::full(queries,m,qs) *
        PtrArray::full(out,m,app(Answers(tree,sublist(0,i,qs)),sublist(i,m,old))) */
    while (i < m) {
        out[i] = lookup(b, queries[i]);
        i++;
    }
    return i;
}
int bst_update_lookup_client(int *keys, void **values, int n, int *queries, int m, void **out)
/*@ With xs vs qs old Require 0 <= n && n <= 10000 && 0 <= m && m <= 10000 &&
    Zlength(xs) == n && Zlength(vs) == n && Zlength(qs) == m && Zlength(old) == m &&
    IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,old)
 Ensure __return == m && IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,Expected(xs,vs,qs)) */
{
    treebox b = treebox_new();
    bst_build(b, keys, values, n);
    int count = bst_query(b, queries, m, out) /*@ where tree=Built(xs,vs,n),qs=qs,old=old */;
    /*@ Assert keys == keys@pre && values == values@pre && n == n@pre && queries == queries@pre && m == m@pre && out == out@pre &&
        count == m && 0 <= n && n <= 10000 && 0 <= m && m <= 10000 && Zlength(xs) == n && Zlength(vs) == n &&
        Zlength(qs) == m && Expected(xs,vs,qs) == Answers(Built(xs,vs,n),qs) &&
        Box(b,Built(xs,vs,n)) * IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,Expected(xs,vs,qs)) */
    treebox_free(b);
    return count;
}
