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

{
    int result = 0;
    if (node == 0) {
    } else {
        
        result = node->count;
    }
    return result;
}
static int tree_get_count(struct node *node)

{
    
    int result = subtree_get_count(node);
    return result;
}
static void fixup_ancestors(struct node *node, struct node *parent, int count)

{
    if (parent == 0) {
    } else {
        
        struct node *left = parent->left;
        struct node *right = parent->right;
        struct node *grandparent = parent->parent;
        int left_count = 0;
        int right_count = 0;
        if (node == left) {
            
            left_count = count;
            right_count = subtree_get_count(right);
        } else {
            
            left_count = subtree_get_count(left);
            right_count = count;
        }
        int parent_count = 1 + left_count + right_count;
        parent->count = parent_count;
        
        fixup_ancestors(parent, grandparent, parent_count);
    }
}
static struct node *tree_add_left(struct node *node)

{
    
    struct node *n = alloc_node();
    n->left = 0;
    n->right = 0;
    n->parent = node;
    n->count = 1;
    node->left = n;
    
    fixup_ancestors(n, node, 1);
    return n;
}
static struct node *tree_get_parent(struct node *node)

{
    
    struct node *parent = node->parent;
    return parent;
}
static int tree_has_parent(struct node *node)

{
    
    struct node *parent = node->parent;
    return parent != 0;
}
static void dispose_node(struct node *node)

{
    if (node == 0) {
    } else {
        
        
        struct node *left = node->left;
        dispose_node(left) /*@ where parent=node, tree=lt */;
        struct node *right = node->right;
        dispose_node(right) /*@ where parent=node, tree=rt */;
        release_node(node);
    }
}
static void tree_dispose(struct node *node)

{
    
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
    
    for (;;) {
        counts[i] = tree_get_count(node);
        i++;
        if (!tree_has_parent(node)) {
            break;
        }
        node = tree_get_parent(node);
    }
    
    int total = counts[i - 1];
    tree_dispose(node);
    return total;
}
