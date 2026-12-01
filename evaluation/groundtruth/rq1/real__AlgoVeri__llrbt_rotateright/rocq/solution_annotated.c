typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/* Rotate an arbitrary LLRBT subtree right around a red left child.
 * Precondition: root and nodes[root].left are valid node indices. */
/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq (Node : Z -> Z -> Z -> Tree -> Tree -> Tree) (Root : Tree -> Z)
       (Elements : Tree -> list Z) (BST : Tree -> Prop) (BlackHeight : Tree -> Z)
       (FlipResult : Tree -> Tree -> Prop) (RotationResult : Tree -> Tree -> Prop)
       (HeapTree : Z -> Tree -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_rotateright.rocq.spec_lib */

int algoveri_llrbt_rotateright(RBNode *nodes, int root)
/*@ With (child_index : Z) (rv : Z) (cv : Z) (col : Z) (a : Tree) (b : Tree) (c : Tree)
    Require 0 <= col && col <= 1 && BST(Node(root,rv,col,Node(child_index,cv,1,a,b),c)) && HeapTree(nodes,Node(root,rv,col,Node(child_index,cv,1,a,b),c))
    Ensure __return == child_index && RotationResult(Node(root,rv,col,Node(child_index,cv,1,a,b),c),Node(child_index,cv,col,a,Node(root,rv,1,b,c))) && HeapTree(nodes,Node(child_index,cv,col,a,Node(root,rv,1,b,c))) */
{
    /*@ Assert nodes == nodes@pre && root == root@pre &&
        0 <= root && root <= 2147483647 && 0 <= child_index && child_index <= 2147483647 &&
        0 <= col && col <= 1 && BST(Node(root,rv,col,Node(child_index,cv,1,a,b),c)) &&
        store(&((nodes+root)->val),int,rv) * store(&((nodes+root)->red),int,col) *
        store(&((nodes+root)->left),int,child_index) * store(&((nodes+root)->right),int,Root(c)) *
        store(&((nodes+child_index)->val),int,cv) * store(&((nodes+child_index)->red),int,1) *
        store(&((nodes+child_index)->left),int,Root(a)) * store(&((nodes+child_index)->right),int,Root(b)) *
        HeapTree(nodes,a) * HeapTree(nodes,b) * HeapTree(nodes,c) */
    int child = nodes[root].left;
    nodes[root].left = nodes[child].right;
    nodes[child].right = root;
    nodes[child].red = nodes[root].red;
    nodes[root].red = 1;
    return child;
}
