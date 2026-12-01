typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq
  (Node : Z -> Z -> Z -> Tree -> Tree -> Tree)
  (Root : Tree -> Z)
  (BST : Tree -> Prop)
  (RotationResult : Tree -> Tree -> Prop)
  (HeapTree : Z -> Tree -> Assertion)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_rotateright.rocq.spec_lib */

int algoveri_llrbt_rotateright(RBNode *nodes, int root)
/*@ With (child_index : Z) (rv : Z) (cv : Z) (col : Z) (a : Tree) (b : Tree) (c : Tree)
    Require 0 <= col && col <= 1 && BST(Node(root,rv,col,Node(child_index,cv,1,a,b),c)) && HeapTree(nodes,Node(root,rv,col,Node(child_index,cv,1,a,b),c))
    Ensure __return == child_index && RotationResult(Node(root,rv,col,Node(child_index,cv,1,a,b),c),Node(child_index,cv,col,a,Node(root,rv,1,b,c))) && HeapTree(nodes,Node(child_index,cv,col,a,Node(root,rv,1,b,c))) */
{
    /*@ Assert
        0 <= root && root <= 2147483647 &&
        0 <= child_index && child_index <= 2147483647 &&
        0 <= col && col <= 1 &&
        BST(Node(root,rv,col,Node(child_index,cv,1,a,b),c)) &&
        data_at(field_addr(nodes + root * sizeof(RBNode), RBNode, val), int, rv) *
        data_at(field_addr(nodes + root * sizeof(RBNode), RBNode, red), int, col) *
        data_at(field_addr(nodes + root * sizeof(RBNode), RBNode, left), int, child_index) *
        data_at(field_addr(nodes + root * sizeof(RBNode), RBNode, right), int, Root(c)) *
        data_at(field_addr(nodes + child_index * sizeof(RBNode), RBNode, val), int, cv) *
        data_at(field_addr(nodes + child_index * sizeof(RBNode), RBNode, red), int, 1) *
        data_at(field_addr(nodes + child_index * sizeof(RBNode), RBNode, left), int, Root(a)) *
        data_at(field_addr(nodes + child_index * sizeof(RBNode), RBNode, right), int, Root(b)) *
        HeapTree(nodes,a) * HeapTree(nodes,b) * HeapTree(nodes,c)
    */
    int child = nodes[root].left;
    nodes[root].left = nodes[child].right;
    nodes[child].right = root;
    nodes[child].red = nodes[root].red;
    nodes[root].red = 1;
    return child;
}
