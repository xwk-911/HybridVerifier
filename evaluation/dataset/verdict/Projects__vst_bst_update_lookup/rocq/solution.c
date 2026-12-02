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
        tree_free(pa) /*@ where tree=lt */;
        tree_free(pb) /*@ where tree=rt */;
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
/*@ With xs vs qs old Require 0 <= n && n <= 10000 && 0 <= m && m <= 10000 &&
    Zlength(xs) == n && Zlength(vs) == n && Zlength(qs) == m && Zlength(old) == m &&
    IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,old)
 Ensure __return == m && IntArray::full(keys,n,xs) * PtrArray::full(values,n,vs) * IntArray::full(queries,m,qs) * PtrArray::full(out,m,Expected(xs,vs,qs)) */
{
    treebox b = treebox_new();
    bst_build(b, keys, values, n);
    int count = bst_query(b, queries, m, out) /*@ where tree=Built(xs,vs,n),qs=qs,old=old */;
    
    treebox_free(b);
    return count;
}
