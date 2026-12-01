/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq
  (Node : Z -> Z -> Tree -> Tree -> Tree)
  (Root : Tree -> Z)
  (Elements : Tree -> list Z)
  (BST : Tree -> Prop)
  (HeapTree : Z -> Tree -> Assertion)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.spec_lib */

typedef struct TreeNode {
    int val;
    int left;
    int right;
} TreeNode;

static int rotate_right(TreeNode *nodes, int root)
/*@ With (child_index : Z) (rv : Z) (cv : Z)
         (a : Tree) (b : Tree) (c : Tree)
    Require HeapTree(nodes,Node(root,rv,Node(child_index,cv,a,b),c))
    Ensure __return == child_index &&
           HeapTree(nodes,Node(child_index,cv,a,Node(root,rv,b,c))) */
{
    /*@ Assert 0 <= root && root <= 2147483647 &&
               0 <= child_index && child_index <= 2147483647 &&
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, val), int, rv) *
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, left), int, child_index) *
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, right), int, Root(c)) *
        data_at(field_addr(nodes + child_index * sizeof(struct TreeNode), struct TreeNode, val), int, cv) *
        data_at(field_addr(nodes + child_index * sizeof(struct TreeNode), struct TreeNode, left), int, Root(a)) *
        data_at(field_addr(nodes + child_index * sizeof(struct TreeNode), struct TreeNode, right), int, Root(b)) *
        HeapTree(nodes,a) * HeapTree(nodes,b) * HeapTree(nodes,c) */
    int child = nodes[root].left;
    nodes[root].left = nodes[child].right;
    nodes[child].right = root;
    return child;
}

static int rotate_left(TreeNode *nodes, int root)
/*@ With (child_index : Z) (rv : Z) (cv : Z)
         (a : Tree) (b : Tree) (c : Tree)
    Require HeapTree(nodes,Node(root,rv,a,Node(child_index,cv,b,c)))
    Ensure __return == child_index &&
           HeapTree(nodes,Node(child_index,cv,Node(root,rv,a,b),c)) */
{
    /*@ Assert 0 <= root && root <= 2147483647 &&
               0 <= child_index && child_index <= 2147483647 &&
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, val), int, rv) *
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, left), int, Root(a)) *
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, right), int, child_index) *
        data_at(field_addr(nodes + child_index * sizeof(struct TreeNode), struct TreeNode, val), int, cv) *
        data_at(field_addr(nodes + child_index * sizeof(struct TreeNode), struct TreeNode, left), int, Root(b)) *
        data_at(field_addr(nodes + child_index * sizeof(struct TreeNode), struct TreeNode, right), int, Root(c)) *
        HeapTree(nodes,a) * HeapTree(nodes,b) * HeapTree(nodes,c) */
    int child = nodes[root].right;
    nodes[root].right = nodes[child].left;
    nodes[child].left = root;
    return child;
}

int algoveri_bst_zigzag(TreeNode *nodes, int root)
/*@ With (parent_index : Z) (grand_index : Z) (rv : Z) (pv : Z) (gv : Z)
         (a : Tree) (b : Tree) (c : Tree) (d : Tree)
    Require BST(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) && HeapTree(nodes,Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d))
    Ensure __return == grand_index && BST(Node(grand_index,gv,Node(parent_index,pv,a,b),Node(root,rv,c,d))) &&
           Elements(Node(grand_index,gv,Node(parent_index,pv,a,b),Node(root,rv,c,d))) == Elements(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) && HeapTree(nodes,Node(grand_index,gv,Node(parent_index,pv,a,b),Node(root,rv,c,d))) */
{
    /*@ Assert BST(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) &&
        0 <= root && root <= 2147483647 &&
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, val), int, rv) *
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, left), int, parent_index) *
        data_at(field_addr(nodes + root * sizeof(struct TreeNode), struct TreeNode, right), int, Root(d)) *
        HeapTree(nodes,Node(parent_index,pv,a,Node(grand_index,gv,b,c))) *
        HeapTree(nodes,d) */
    nodes[root].left = rotate_left(nodes, nodes[root].left);
    /*@ Assert BST(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) &&
        HeapTree(nodes,Node(root,rv,Node(grand_index,gv,Node(parent_index,pv,a,b),c),d)) */
    return rotate_right(nodes, root);
}
