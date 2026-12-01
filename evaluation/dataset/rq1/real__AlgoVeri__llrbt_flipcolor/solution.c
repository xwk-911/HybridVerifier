typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq
  (Root : Tree -> Z)
  (Node : Z -> Z -> Z -> Tree -> Tree -> Tree)
  (FlipResult : Tree -> Tree -> Prop)
  (HeapTree : Z -> Tree -> Assertion)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_flipcolor.rocq.spec_lib */

int algoveri_llrbt_flipcolor(RBNode *nodes, int root)
/*@ With (left_index : Z) (right_index : Z) (rv : Z) (lv : Z) (uv : Z) (col : Z)
         (a : Tree) (b : Tree) (c : Tree) (d : Tree)
    Require 0 <= col && col <= 1 && HeapTree(nodes,Node(root,rv,col,Node(left_index,lv,1-col,a,b),Node(right_index,uv,1-col,c,d)))
    Ensure __return == root && FlipResult(Node(root,rv,col,Node(left_index,lv,1-col,a,b),Node(right_index,uv,1-col,c,d)),Node(root,rv,1-col,Node(left_index,lv,col,a,b),Node(right_index,uv,col,c,d))) && HeapTree(nodes,Node(root,rv,1-col,Node(left_index,lv,col,a,b),Node(right_index,uv,col,c,d))) */
{
    /*@ Assert
        0 <= root && root <= 2147483647 &&
        0 <= left_index && left_index <= 2147483647 &&
        0 <= right_index && right_index <= 2147483647 &&
        0 <= col && col <= 1 &&
        data_at(field_addr(nodes + root * sizeof(struct RBNode), RBNode, val), int, rv) *
        data_at(field_addr(nodes + root * sizeof(struct RBNode), RBNode, red), int, col) *
        data_at(field_addr(nodes + root * sizeof(struct RBNode), RBNode, left), int, left_index) *
        data_at(field_addr(nodes + root * sizeof(struct RBNode), RBNode, right), int, right_index) *
        data_at(field_addr(nodes + left_index * sizeof(struct RBNode), RBNode, val), int, lv) *
        data_at(field_addr(nodes + left_index * sizeof(struct RBNode), RBNode, red), int, 1-col) *
        data_at(field_addr(nodes + left_index * sizeof(struct RBNode), RBNode, left), int, Root(a)) *
        data_at(field_addr(nodes + left_index * sizeof(struct RBNode), RBNode, right), int, Root(b)) *
        data_at(field_addr(nodes + right_index * sizeof(struct RBNode), RBNode, val), int, uv) *
        data_at(field_addr(nodes + right_index * sizeof(struct RBNode), RBNode, red), int, 1-col) *
        data_at(field_addr(nodes + right_index * sizeof(struct RBNode), RBNode, left), int, Root(c)) *
        data_at(field_addr(nodes + right_index * sizeof(struct RBNode), RBNode, right), int, Root(d)) *
        HeapTree(nodes,a) *
        HeapTree(nodes,b) *
        HeapTree(nodes,c) *
        HeapTree(nodes,d)
    */
    int left = nodes[root].left;
    int right = nodes[root].right;
    nodes[root].red = 1 - nodes[root].red;
    nodes[left].red = 1 - nodes[left].red;
    nodes[right].red = 1 - nodes[right].red;
    return root;
}
