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
/*@ With (child_index : Z) (root_value : Z) (child_value : Z) (a : Tree) (b : Tree) (c : Tree)
    Require HeapTree(nodes,Node(root,root_value,Node(child_index,child_value,a,b),c))
    Ensure __return == child_index &&
           Elements(Node(child_index,child_value,a,Node(root,root_value,b,c))) ==
           Elements(Node(root,root_value,Node(child_index,child_value,a,b),c)) &&
           HeapTree(nodes,Node(child_index,child_value,a,Node(root,root_value,b,c))) */
{
    /*@ Assert nodes == nodes@pre && root == root@pre &&
        0 <= root && root <= 2147483647 && 0 <= child_index && child_index <= 2147483647 &&
        store(&((nodes+root)->val),int,root_value) * store(&((nodes+root)->left),int,child_index) *
        store(&((nodes+root)->right),int,Root(c)) *
        store(&((nodes+child_index)->val),int,child_value) * store(&((nodes+child_index)->left),int,Root(a)) *
        store(&((nodes+child_index)->right),int,Root(b)) * HeapTree(nodes,a) * HeapTree(nodes,b) * HeapTree(nodes,c) */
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
    root = rotate_right(nodes, root)
        /*@ where child_index=parent_index, root_value=rv, child_value=pv,
                  a=Node(grand_index,gv,a,b), b=c, c=d */;
    return rotate_right(nodes, root)
        /*@ where child_index=grand_index, root_value=pv, child_value=gv,
                  a=a, b=b, c=Node(root@pre,rv,c,d) */;
}
