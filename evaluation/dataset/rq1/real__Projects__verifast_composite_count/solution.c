struct node {
    struct node *left;
    struct node *right;
    struct node *parent;
    int count;
};
/*@ Extern Coq (Tree :: *) (Ctx :: *) */
/*@ Extern Coq
  (Root : Tree -> Z)
  (Parent : Ctx -> Z)
  (Top : Ctx)
  (FromLeft : Ctx -> Z -> Tree -> Ctx)
  (FromRight : Ctx -> Z -> Tree -> Ctx)
  (Sibling : Ctx -> Tree)
  (Outer : Ctx -> Ctx)
  (UpTree : Ctx -> Tree -> Tree)
  (PathPosition : Ctx -> Z -> Ctx -> Z -> Z -> Z -> Prop)
  (Subtree : Z -> Z -> Tree -> Assertion)
  (Above : Z -> Z -> Z -> Ctx -> Assertion)
  (Empty : Tree)
  (Branch : Z -> Tree -> Tree -> Tree)
  (Size : Tree -> Z)
  (Depth : Ctx -> Z)
  (Total : Ctx -> Z -> Z)
  (CountPath : Ctx -> Z -> list Z)
  (Fits : Ctx -> Z -> Prop)
  (View : Z -> Ctx -> Tree -> Assertion)
*/
/*@ Import Coq Require Import PVbench.Projects.verifast_composite_count.rocq.helper_lib */
/*@ Import Coq Require Import PVbench.Projects.verifast_composite_count.rocq.spec_lib */

struct node *alloc_node(void)
/*@ Require emp Ensure __return != 0 && __return->left == 0 && __return->right == 0 && __return->parent == 0 && __return->count == 0 */;
void release_node(struct node *p)
/*@ Require exists left right parent count, p->left == left && p->right == right && p->parent == parent && p->count == count && emp Ensure emp */;
static int subtree_get_count(struct node *node)
/*@ With parent t
 Require Subtree(node,parent,t)
 Ensure __return == Size(t) && Subtree(node,parent,t) */
{
    int result = 0;
    if (node == 0) {
    } else {
        /*@ Assert exists l r,
          result == 0 && t == Branch(node,l,r) && node != 0 &&
          node->left == Root(l) && node->right == Root(r) &&
          node->parent == parent && node->count == Size(t) &&
          Subtree(Root(l),node,l) * Subtree(Root(r),node,r) */
        result = node->count;
    }
    return result;
}
static int tree_get_count(struct node *node)
/*@ With ctx t
 Require View(node,ctx,t)
 Ensure __return == Size(t) && View(node,ctx,t) */
{

    /*@ Assert Subtree(node,Parent(ctx),t) * Above(node,Parent(ctx),Size(t),ctx) */
    int result = subtree_get_count(node);
    return result;
}
static void fixup_ancestors(struct node *node, struct node *parent, int count)
/*@ With ctx t old
 Require node != 0 && parent == Parent(ctx) && count == Size(t) &&
   Fits(ctx,count) && Subtree(node,parent,t) * Above(node,parent,old,ctx)
 Ensure View(node,ctx,t) */
{
    if (parent == 0) {
    } else {
        /*@ Assert exists outer sibling,
          node != 0 && count == Size(t) && Fits(ctx,count) &&
          parent == Parent(ctx) && parent != 0 &&
          ((ctx == FromLeft(outer,parent,sibling) &&
            parent->left == node && parent->right == Root(sibling) &&
            parent->parent == Parent(outer) &&
            parent->count == 1+old+Size(sibling) &&
            Subtree(node,parent,t) * Subtree(Root(sibling),parent,sibling) *
            Above(parent,Parent(outer),1+old+Size(sibling),outer)) ||
           (ctx == FromRight(outer,parent,sibling) &&
            parent->left == Root(sibling) && parent->right == node &&
            parent->parent == Parent(outer) &&
            parent->count == 1+old+Size(sibling) &&
            Subtree(node,parent,t) * Subtree(Root(sibling),parent,sibling) *
            Above(parent,Parent(outer),1+old+Size(sibling),outer))) */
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

        /*@ Assert node == node@pre && count == count@pre &&
          left == left && right == right && left_count == left_count && right_count == right_count &&
          parent != 0 && grandparent == Parent(Outer(ctx)) &&
          parent_count == Size(UpTree(ctx,t)) && Fits(Outer(ctx),parent_count) &&
          Subtree(parent,grandparent,UpTree(ctx,t)) *
          Above(parent,grandparent,1+old+Size(Sibling(ctx)),Outer(ctx)) */
        fixup_ancestors(parent, grandparent, parent_count);
    }
}
static struct node *tree_add_left(struct node *node)
/*@ With ctx rt
 Require node != 0 && Fits(ctx,2+Size(rt)) && View(node,ctx,Branch(node,Empty,rt))
 Ensure __return != 0 &&
   View(__return,FromLeft(ctx,node,rt),Branch(__return,Empty,Empty)) */
{

    /*@ Assert node != 0 && Fits(ctx,2+Size(rt)) &&
      node->left == 0 && node->right == Root(rt) &&
      node->parent == Parent(ctx) && node->count == 1+Size(rt) &&
      Subtree(Root(rt),node,rt) * Above(node,Parent(ctx),1+Size(rt),ctx) */
    struct node *n = alloc_node();
    n->left = 0;
    n->right = 0;
    n->parent = node;
    n->count = 1;
    node->left = n;

    /*@ Assert n != 0 && node == Parent(FromLeft(ctx,node,rt)) &&
      Fits(FromLeft(ctx,node,rt),1) &&
      Subtree(n,node,Branch(n,Empty,Empty)) * Above(n,node,0,FromLeft(ctx,node,rt)) */
    fixup_ancestors(n, node, 1);
    return n;
}
static struct node *tree_get_parent(struct node *node)
/*@ With ctx t
 Require node != 0 && Parent(ctx) != 0 && View(node,ctx,t)
 Ensure __return == Parent(ctx) && __return != 0 &&
   View(__return,Outer(ctx),UpTree(ctx,t)) */
{

    /*@ Assert exists l r,
      node != 0 && Parent(ctx) != 0 && t == Branch(node,l,r) &&
      node->left == Root(l) && node->right == Root(r) &&
      node->parent == Parent(ctx) && node->count == Size(t) &&
      Subtree(Root(l),node,l) * Subtree(Root(r),node,r) *
      Above(node,Parent(ctx),Size(t),ctx) */
    struct node *parent = node->parent;
    return parent;
}
static int tree_has_parent(struct node *node)
/*@ With ctx t
 Require node != 0 && View(node,ctx,t)
 Ensure ((__return == 0 && Parent(ctx) == 0) ||
         (__return == 1 && Parent(ctx) != 0)) && View(node,ctx,t) */
{

    /*@ Assert exists l r,
      node != 0 && t == Branch(node,l,r) &&
      node->left == Root(l) && node->right == Root(r) &&
      node->parent == Parent(ctx) && node->count == Size(t) &&
      Subtree(Root(l),node,l) * Subtree(Root(r),node,r) *
      Above(node,Parent(ctx),Size(t),ctx) */
    struct node *parent = node->parent;
    return parent != 0;
}
static void dispose_node(struct node *node)
/*@ With parent t
 Require Subtree(node,parent,t)
 Ensure emp */
{
    if (node == 0) {
    } else {
        /*@ Assert exists l r,
          node != 0 && t == Branch(node,l,r) &&
          node->left == Root(l) && node->right == Root(r) &&
          node->parent == parent && node->count == Size(t) &&
          Subtree(Root(l),node,l) * Subtree(Root(r),node,r) */
        struct node *left = node->left;
        dispose_node(left)                                  ;
        struct node *right = node->right;
        dispose_node(right)                                  ;
        release_node(node);
    }
}
static void tree_dispose(struct node *node)
/*@ With t
 Require View(node,Top,t)
 Ensure emp */
{

    /*@ Assert Subtree(node,0,t) */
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

    /*@ Inv Assert exists curctx curt vals,
      leaf != 0 && focus == focus@pre && n == n@pre && counts == counts@pre &&
      node != 0 && 1 <= n && n <= 10000 && 0 <= i && i < n &&
      Fits(curctx,Size(curt)) &&
      PathPosition(ctx,2+Size(rt),curctx,Size(curt),i,n) &&
      Zlength(vals) == n &&
      sublist(0,i,vals) == sublist(0,i,CountPath(ctx,2+Size(rt))) &&
      View(node,curctx,curt) * IntArray::full(counts,n,vals) */
    for (;;) {
        counts[i] = tree_get_count(node);
        i++;
        if (!tree_has_parent(node)) {
            break;
        }
        node = tree_get_parent(node);
    }

    /*@ Assert exists whole,
      leaf != 0 && focus == focus@pre && n == n@pre && counts == counts@pre && i == n && 1 <= n && n <= 10000 &&
      Znth(n-1,CountPath(ctx,2+Size(rt)),0) == Total(ctx,2+Size(rt)) &&
      View(node,Top,whole) * IntArray::full(counts,n,CountPath(ctx,2+Size(rt))) */
    int total = counts[i - 1];
    tree_dispose(node);
    return total;
}
