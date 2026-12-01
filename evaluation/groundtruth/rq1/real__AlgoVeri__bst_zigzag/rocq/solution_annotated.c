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

static int rotate_right(TreeNode *nodes, int root)/*@ With (child_index : Z) (root_value : Z) (child_value : Z) (a : Tree) (b : Tree) (c : Tree)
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

static int rotate_left(TreeNode *nodes, int root)
/*@ With (child_index : Z) (root_value : Z) (child_value : Z) (a : Tree) (b : Tree) (c : Tree)
    Require HeapTree(nodes,Node(root,root_value,a,Node(child_index,child_value,b,c)))
    Ensure __return == child_index &&
           Elements(Node(child_index,child_value,Node(root,root_value,a,b),c)) ==
           Elements(Node(root,root_value,a,Node(child_index,child_value,b,c))) &&
           HeapTree(nodes,Node(child_index,child_value,Node(root,root_value,a,b),c)) */
{
    /*@ Assert nodes == nodes@pre && root == root@pre &&
        0 <= root && root <= 2147483647 && 0 <= child_index && child_index <= 2147483647 &&
        store(&((nodes+root)->val),int,root_value) * store(&((nodes+root)->left),int,Root(a)) *
        store(&((nodes+root)->right),int,child_index) *
        store(&((nodes+child_index)->val),int,child_value) * store(&((nodes+child_index)->left),int,Root(b)) *
        store(&((nodes+child_index)->right),int,Root(c)) * HeapTree(nodes,a) * HeapTree(nodes,b) * HeapTree(nodes,c) */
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
    /*@ Assert nodes == nodes@pre && root == root@pre &&
        0 <= root && root <= 2147483647 && BST(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) &&
        store(&((nodes+root)->val),int,rv) * store(&((nodes+root)->left),int,parent_index) *
        store(&((nodes+root)->right),int,Root(d)) *
        HeapTree(nodes,Node(parent_index,pv,a,Node(grand_index,gv,b,c))) * HeapTree(nodes,d) */
    nodes[root].left = rotate_left(nodes, nodes[root].left)
        /*@ where child_index=grand_index, root_value=pv, child_value=gv,
                  a=a, b=b, c=c */;
    /*@ Assert nodes == nodes@pre && root == root@pre && BST(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) &&
        Elements(Node(root,rv,Node(grand_index,gv,Node(parent_index,pv,a,b),c),d)) == Elements(Node(root,rv,Node(parent_index,pv,a,Node(grand_index,gv,b,c)),d)) && HeapTree(nodes,Node(root,rv,Node(grand_index,gv,Node(parent_index,pv,a,b),c),d)) */
    return rotate_right(nodes, root)
        /*@ where child_index=grand_index, root_value=rv, child_value=gv,
                  a=Node(parent_index,pv,a,b), b=c, c=d */;
}
