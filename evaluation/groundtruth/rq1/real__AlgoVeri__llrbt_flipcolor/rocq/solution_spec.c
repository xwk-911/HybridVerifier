typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/* Toggle the colors of an arbitrary node and both of its children.
 * Precondition: root and both child indices are valid. */
/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq (Node : Z -> Z -> Z -> Tree -> Tree -> Tree) (Root : Tree -> Z)
       (Elements : Tree -> list Z) (BST : Tree -> Prop) (BlackHeight : Tree -> Z)
       (FlipResult : Tree -> Tree -> Prop) (RotationResult : Tree -> Tree -> Prop)
       (HeapTree : Z -> Tree -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_flipcolor.rocq.spec_lib */

int algoveri_llrbt_flipcolor(RBNode *nodes, int root)
/*@ With (left_index : Z) (right_index : Z) (rv : Z) (lv : Z) (uv : Z) (col : Z)
         (a : Tree) (b : Tree) (c : Tree) (d : Tree)
    Require 0 <= col && col <= 1 && HeapTree(nodes,Node(root,rv,col,Node(left_index,lv,1-col,a,b),Node(right_index,uv,1-col,c,d)))
    Ensure __return == root && FlipResult(Node(root,rv,col,Node(left_index,lv,1-col,a,b),Node(right_index,uv,1-col,c,d)),Node(root,rv,1-col,Node(left_index,lv,col,a,b),Node(right_index,uv,col,c,d))) && HeapTree(nodes,Node(root,rv,1-col,Node(left_index,lv,col,a,b),Node(right_index,uv,col,c,d))) */
{
    int left = nodes[root].left;
    int right = nodes[root].right;
    nodes[root].red = 1 - nodes[root].red;
    nodes[left].red = 1 - nodes[left].red;
    nodes[right].red = 1 - nodes[right].red;
    return root;
}
