#include <limits.h>

typedef struct SegmentNode {
    int low;
    int high;
    int val;
    int left;
    int right;
} SegmentNode;

/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq (Empty : Tree) (Node : Z -> Z -> Z -> Z -> Tree -> Tree -> Tree)
 (Root : Tree -> Z) (Low : Tree -> Z) (High : Tree -> Z) (Value : Tree -> Z)
 (Left : Tree -> Tree) (Right : Tree -> Tree) (Valid : Tree -> Prop)
 (QueryResult : Tree -> Z -> Z -> Z -> Prop) (HeapTree : Z -> Tree -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.spec_lib */

static int imax(int a, int b)
{
    if (a > b) return a;
    return b;
}

static int new_segment_node(SegmentNode *nodes, int *used, int low, int high, int val)
{
    int id = *used;
    *used = id + 1;
    nodes[id].low = low;
    nodes[id].high = high;
    nodes[id].val = val;
    nodes[id].left = -1;
    nodes[id].right = -1;
    return id;
}

int algoveri_segmenttree_build_from_array(int *a, int low, int high, SegmentNode *nodes, int *used)
{
    int id;
    if (low + 1 == high) {
        return new_segment_node(nodes, used, low, high, a[low]);
    }
    id = new_segment_node(nodes, used, low, high, 0);
    int mid = low + (high - low) / 2;
    nodes[id].left = algoveri_segmenttree_build_from_array(a, low, mid, nodes, used);
    nodes[id].right = algoveri_segmenttree_build_from_array(a, mid, high, nodes, used);
    nodes[id].val = imax(nodes[nodes[id].left].val, nodes[nodes[id].right].val);
    return id;
}

int algoveri_segmenttree_query(SegmentNode *nodes, int root, int ql, int qr)
/*@ With (tree : Tree)
 Require root == Root(tree) && Valid(tree) && ql < qr && HeapTree(nodes,tree)
 Ensure QueryResult(tree,ql,qr,__return) && HeapTree(nodes,tree) */
{
    if (qr <= nodes[root].low || nodes[root].high <= ql) return INT_MIN;
    if (ql <= nodes[root].low && nodes[root].high <= qr) return nodes[root].val;
    int left = algoveri_segmenttree_query(nodes, nodes[root].left, ql, qr);
    int right = algoveri_segmenttree_query(nodes, nodes[root].right, ql, qr);
    return imax(left, right);
}
