/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq (Empty : Tree) (Node : Z -> Z -> Tree -> Tree -> Tree)
       (Root : Tree -> Z) (Elements : Tree -> list Z) (BST : Tree -> Prop)
       (HeapTree : Z -> Tree -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.spec_lib */

typedef struct TreeNode {
    int val;
    int left;
    int right;
} TreeNode;

static int rotate_right(TreeNode *nodes, int root)
{
    int child = nodes[root].left;
    nodes[root].left = nodes[child].right;
    nodes[child].right = root;
    return child;
}

static int rotate_left(TreeNode *nodes, int root)
{
    int child = nodes[root].right;
    nodes[root].right = nodes[child].left;
    nodes[child].left = root;
    return child;
}

/* Perform the standard left-right zig-zag step on an arbitrary BST subtree.
 * Precondition: root, root.left, and root.left.right are valid nodes. */
int algoveri_bst_zigzag(TreeNode *nodes, int root)
/*@ With (parent_index : Z) (grand_index : Z) (rv : Z) (pv : Z) (gv : Z)
         (a : Tree) (b : Tree) (c : Tree) (d : Tree)
    Require BST(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) && HeapTree(nodes,Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d))
    Ensure __return == grand_index && BST(Node(grand_index,gv,Node(parent_index,pv,a,b),Node(root,rv,c,d))) &&
           Elements(Node(grand_index,gv,Node(parent_index,pv,a,b),Node(root,rv,c,d))) == Elements(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) && HeapTree(nodes,Node(grand_index,gv,Node(parent_index,pv,a,b),Node(root,rv,c,d))) */
{
    nodes[root].left = rotate_left(nodes, nodes[root].left);
    return rotate_right(nodes, root);
}
