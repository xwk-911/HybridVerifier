/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq (Empty : Tree) (Node : Z -> Z -> Tree -> Tree -> Tree)
       (Root : Tree -> Z) (Elements : Tree -> list Z) (BST : Tree -> Prop)
       (HeapTree : Z -> Tree -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzig.rocq.spec_lib */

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

/* Perform the standard left-left zig-zig step on an arbitrary BST subtree.
 * Precondition: root, root.left, and root.left.left are valid nodes. */
int algoveri_bst_zigzig(TreeNode *nodes, int root)
/*@ With (parent_index : Z) (grand_index : Z) (rv : Z) (pv : Z) (gv : Z)
         (a : Tree) (b : Tree) (c : Tree) (d : Tree)
    Require BST(Node(root,rv,Node(parent_index,pv,Node(grand_index,gv,a,b),c),d)) && HeapTree(nodes,Node(root,rv,Node(parent_index,pv,Node(grand_index,gv,a,b),c),d))
    Ensure __return == grand_index && BST(Node(grand_index,gv,a,Node(parent_index,pv,b,Node(root,rv,c,d)))) &&
           Elements(Node(grand_index,gv,a,Node(parent_index,pv,b,Node(root,rv,c,d)))) == Elements(Node(root,rv,Node(parent_index,pv,Node(grand_index,gv,a,b),c),d)) && HeapTree(nodes,Node(grand_index,gv,a,Node(parent_index,pv,b,Node(root,rv,c,d)))) */
{
    root = rotate_right(nodes, root);
    return rotate_right(nodes, root);
}
