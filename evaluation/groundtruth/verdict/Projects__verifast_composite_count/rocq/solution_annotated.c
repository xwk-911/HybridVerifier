struct node {
    struct node *left;
    struct node *right;
    struct node *parent;
    int count;
};
/*@ Extern Coq (Tree :: *) (Ctx :: *) */
/*@ Extern Coq (Empty : Tree) (Branch : Z -> Tree -> Tree -> Tree)
 (Top : Ctx) (FromLeft : Ctx -> Z -> Tree -> Ctx) (FromRight : Ctx -> Z -> Tree -> Ctx)
 (Root : Tree -> Z) (Size : Tree -> Z) (Parent : Ctx -> Z) (Outer : Ctx -> Ctx)
 (Sibling : Ctx -> Tree) (Up : Ctx -> Tree -> Tree) (Depth : Ctx -> Z)
 (Total : Ctx -> Z -> Z) (CountPath : Ctx -> Z -> list Z)
 (Fits : Ctx -> Z -> Prop) (HasParent : Ctx -> Z -> Prop)
 (Shape : Ctx -> Z -> Z -> Z -> Z -> Prop)
 (Subtree : Z -> Z -> Tree -> Assertion) (Above : Z -> Z -> Z -> Ctx -> Assertion)
 (View : Z -> Ctx -> Tree -> Assertion) */
/*@ Import Coq Require Import PVbench.Projects.verifast_composite_count.rocq.spec_lib */
/*@ Import Coq Require Import PVbench.Projects.verifast_composite_count.rocq.helper_lib */
struct node *alloc_node(void)
/*@ Require emp Ensure __return != 0 && __return->left == 0 && __return->right == 0 && __return->parent == 0 && __return->count == 0 */;
void release_node(struct node *p)
/*@ Require exists left right parent count, p->left == left && p->right == right && p->parent == parent && p->count == count && emp Ensure emp */;
static int subtree_get_count(struct node *node)
/*@ With parent tree Require 0 <= Size(tree) && Size(tree) <= 10000 && Subtree(node,parent,tree)
 Ensure __return == Size(tree) && Subtree(node,parent,tree) */
{
    int result = 0;
    if (node == 0) {
    } else {
        /*@ Assert exists (lt : Tree) (rt : Tree), node == node@pre && tree == Branch(node,lt,rt) &&
            store(&(node->left),Root(lt)) * store(&(node->right),Root(rt)) * store(&(node->parent),parent) *
            store(&(node->count),Size(tree)) * Subtree(Root(lt),node,lt) * Subtree(Root(rt),node,rt) * has_permission(&result) */
        result = node->count;
    }
    return result;
}
static int tree_get_count(struct node *node)
/*@ With ctx tree Require Fits(ctx,Size(tree)) && View(node,ctx,tree)
 Ensure __return == Size(tree) && View(node,ctx,tree) */
{
    /*@ Assert node == node@pre && 0 <= Size(tree) && Size(tree) <= 10000 &&
        Subtree(node,Parent(ctx),tree) * Above(node,Parent(ctx),Size(tree),ctx) */
    int result = subtree_get_count(node);
    return result;
}
static void fixup_ancestors(struct node *node, struct node *parent, int count)
/*@ With ctx old_count Require Fits(ctx,count) && Above(node,parent,old_count,ctx)
 Ensure Above(node,parent,count,ctx) */
{
    if (parent == 0) {
    } else {
        /*@ Assert exists left right grandparent, node == node@pre && parent == parent@pre && count == count@pre &&
            ctx != Top && parent != 0 && parent == Parent(ctx) && grandparent == Parent(Outer(ctx)) &&
            Shape(ctx,node,parent,left,right) && Fits(ctx,count) &&
            0 <= count && 0 <= Size(Sibling(ctx)) && count+Size(Sibling(ctx))+1 <= 10000 &&
            store(&(parent->left),left) * store(&(parent->right),right) * store(&(parent->parent),grandparent) *
            store(&(parent->count),1+old_count+Size(Sibling(ctx))) * Subtree(Root(Sibling(ctx)),parent,Sibling(ctx)) *
            Above(parent,grandparent,1+old_count+Size(Sibling(ctx)),Outer(ctx)) */
        struct node *left = parent->left;
        struct node *right = parent->right;
        struct node *grandparent = parent->parent;
        int left_count = 0;
        int right_count = 0;
        if (node == left) {
            /*@ Assert node == node@pre && parent == parent@pre && count == count@pre && node == left &&
                Fits(ctx,count) && 0 <= count && 0 <= Size(Sibling(ctx)) && count+Size(Sibling(ctx))+1 <= 10000 &&
                store(&(parent->left),left) * store(&(parent->right),right) * store(&(parent->parent),grandparent) *
                store(&(parent->count),1+old_count+Size(Sibling(ctx))) * Subtree(right,parent,Sibling(ctx)) *
                Above(parent,grandparent,1+old_count+Size(Sibling(ctx)),Outer(ctx)) *
                has_permission(&left_count) * has_permission(&right_count) */
            left_count = count;
            right_count = subtree_get_count(right);
        } else {
            /*@ Assert node == node@pre && parent == parent@pre && count == count@pre && node != left &&
                Fits(ctx,count) && 0 <= count && 0 <= Size(Sibling(ctx)) && count+Size(Sibling(ctx))+1 <= 10000 &&
                store(&(parent->left),left) * store(&(parent->right),right) * store(&(parent->parent),grandparent) *
                store(&(parent->count),1+old_count+Size(Sibling(ctx))) * Subtree(left,parent,Sibling(ctx)) *
                Above(parent,grandparent,1+old_count+Size(Sibling(ctx)),Outer(ctx)) *
                has_permission(&left_count) * has_permission(&right_count) */
            left_count = subtree_get_count(left);
            right_count = count;
        }
        int parent_count = 1 + left_count + right_count;
        parent->count = parent_count;
        /*@ Assert node == node@pre && parent == parent@pre && count == count@pre &&
            Fits(Outer(ctx),parent_count) && parent_count == 1+count+Size(Sibling(ctx)) &&
            Shape(ctx,node,parent,left,right) && grandparent == Parent(Outer(ctx)) &&
            store(&(parent->left),left) * store(&(parent->right),right) * store(&(parent->parent),grandparent) *
            store(&(parent->count),parent_count) * Subtree(Root(Sibling(ctx)),parent,Sibling(ctx)) *
            Above(parent,grandparent,1+old_count+Size(Sibling(ctx)),Outer(ctx)) *
            has_permission(&left_count) * has_permission(&right_count) */
        fixup_ancestors(parent, grandparent, parent_count);
    }
}
static struct node *tree_add_left(struct node *node)
/*@ With ctx rt Require node != 0 && Fits(ctx,2+Size(rt)) && View(node,ctx,Branch(node,Empty,rt))
 Ensure View(__return,FromLeft(ctx,node,rt),Branch(__return,Empty,Empty)) */
{
    /*@ Assert node == node@pre && node != 0 && Fits(ctx,2+Size(rt)) &&
        store(&(node->left),0) * store(&(node->right),Root(rt)) * store(&(node->parent),Parent(ctx)) *
        store(&(node->count),1+Size(rt)) * Subtree(Root(rt),node,rt) * Above(node,Parent(ctx),1+Size(rt),ctx) */
    struct node *n = alloc_node();
    n->left = 0;
    n->right = 0;
    n->parent = node;
    n->count = 1;
    node->left = n;
    /*@ Assert node == node@pre && n != 0 && Fits(FromLeft(ctx,node,rt),1) &&
        Subtree(n,node,Branch(n,Empty,Empty)) * Above(n,node,0,FromLeft(ctx,node,rt)) */
    fixup_ancestors(n, node, 1);
    return n;
}
static struct node *tree_get_parent(struct node *node)
/*@ With ctx tree Require ctx != Top && tree != Empty && Fits(ctx,Size(tree)) && View(node,ctx,tree)
 Ensure __return == Parent(ctx) && View(__return,Outer(ctx),Up(ctx,tree)) */
{
    /*@ Assert exists (lt : Tree) (rt : Tree), node == node@pre && node != 0 && tree == Branch(node,lt,rt) && ctx != Top &&
        store(&(node->left),Root(lt)) * store(&(node->right),Root(rt)) * store(&(node->parent),Parent(ctx)) *
        store(&(node->count),Size(tree)) * Subtree(Root(lt),node,lt) * Subtree(Root(rt),node,rt) * Above(node,Parent(ctx),Size(tree),ctx) */
    struct node *parent = node->parent;
    return parent;
}
static int tree_has_parent(struct node *node)
/*@ With ctx tree Require tree != Empty && View(node,ctx,tree)
 Ensure HasParent(ctx,__return) && View(node,ctx,tree) */
{
    /*@ Assert exists (lt : Tree) (rt : Tree), node == node@pre && node != 0 && tree == Branch(node,lt,rt) &&
        store(&(node->left),Root(lt)) * store(&(node->right),Root(rt)) * store(&(node->parent),Parent(ctx)) *
        store(&(node->count),Size(tree)) * Subtree(Root(lt),node,lt) * Subtree(Root(rt),node,rt) * Above(node,Parent(ctx),Size(tree),ctx) */
    struct node *parent = node->parent;
    return parent != 0;
}
static void dispose_node(struct node *node)
/*@ With parent tree Require Subtree(node,parent,tree) Ensure emp */
{
    if (node == 0) {
    } else {
        /*@ Assert exists (lt : Tree) (rt : Tree), node == node@pre && node != 0 && tree == Branch(node,lt,rt) &&
            store(&(node->left),Root(lt)) * store(&(node->right),Root(rt)) * store(&(node->parent),parent) *
            store(&(node->count),Size(tree)) * Subtree(Root(lt),node,lt) * Subtree(Root(rt),node,rt) */
        /*@ Given lt rt */
        struct node *left = node->left;
        dispose_node(left) /*@ where parent=node, tree=lt */;
        struct node *right = node->right;
        dispose_node(right) /*@ where parent=node, tree=rt */;
        release_node(node);
    }
}
static void tree_dispose(struct node *node)
/*@ With tree Require View(node,Top,tree) Ensure emp */
{
    /*@ Assert node == node@pre && Subtree(node,0,tree) */
    dispose_node(node);
}
int composite_insert_count_client(struct node *focus, int n, int *counts)
/*@ With ctx rt old Require focus != 0 && n == Depth(ctx)+1 && 1 <= n && n <= 10000 &&
    Fits(ctx,2+Size(rt)) && Zlength(old) == n && View(focus,ctx,Branch(focus,Empty,rt)) * IntArray::full(counts,n,old)
 Ensure __return == Total(ctx,2+Size(rt)) && IntArray::full(counts,n,CountPath(ctx,2+Size(rt))) */
{
    struct node *leaf = tree_add_left(focus);
    struct node *node = tree_get_parent(leaf);
    int i = 0;
    /*@ Inv Assert exists (current : Ctx) (tree : Tree), counts == counts@pre && n == n@pre &&
        n == Depth(ctx)+1 && 1 <= n && n <= 10000 && 0 <= i && i < n && Zlength(old) == n &&
        tree != Empty && Depth(current)+i == Depth(ctx) && Fits(current,Size(tree)) &&
        Size(tree) == Znth(i,CountPath(ctx,2+Size(rt)),0) && Total(current,Size(tree)) == Total(ctx,2+Size(rt)) &&
        View(node,current,tree) * IntArray::full(counts,n,app(sublist(0,i,CountPath(ctx,2+Size(rt))),sublist(i,n,old))) *
        has_permission(&leaf) * has_permission(&focus) */
    for (;;) {
        counts[i] = tree_get_count(node);
        i++;
        if (!tree_has_parent(node)) {
            break;
        }
        node = tree_get_parent(node);
    }
    /*@ Assert exists (tree : Tree), counts == counts@pre && n == n@pre && i == n && 1 <= n && n <= 10000 &&
        Size(tree) == Total(ctx,2+Size(rt)) && View(node,Top,tree) *
        IntArray::full(counts,n,CountPath(ctx,2+Size(rt))) * has_permission(&leaf) * has_permission(&focus) */
    int total = counts[i - 1];
    tree_dispose(node);
    return total;
}
