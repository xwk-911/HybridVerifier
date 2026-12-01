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
/*@ Extern Coq (Pool : Z -> Z -> Z -> Assertion)
 (Fields : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
 (ArrayTree : list Z -> Z -> Z -> Tree -> Prop) (Nonneg : list Z -> Z -> Z -> Prop)
 (Zmax : Z -> Z -> Z) */

static int imax(int a, int b)
/*@ Require emp Ensure __return == Zmax(a,b) && emp */
{
    if (a > b) return a;
    return b;
}

static int new_segment_node(SegmentNode *nodes, int *used, int low, int high, int val)
/*@ With (start : Z) (cap : Z)
 Require 0 <= start && start < cap && cap <= 2147483647 && store(used,int,start) * Pool(nodes,start,cap)
 Ensure __return == start && store(used,int,start+1) * Pool(nodes,start+1,cap) * Fields(nodes,start,low,high,val,-1,-1) */
{
    int id = *used;
    *used = id + 1;
    /*@ Assert id == start && nodes == nodes@pre && used == used@pre && low == low@pre && high == high@pre && val == val@pre &&
 0 <= start && start < cap && cap <= 2147483647 && store(used,int,start+1) * Pool(nodes,start+1,cap) *
 undef_data_at(&((nodes+id)->low),int) * undef_data_at(&((nodes+id)->high),int) * undef_data_at(&((nodes+id)->val),int) *
 undef_data_at(&((nodes+id)->left),int) * undef_data_at(&((nodes+id)->right),int) */
    nodes[id].low = low;
    nodes[id].high = high;
    nodes[id].val = val;
    nodes[id].left = -1;
    nodes[id].right = -1;
    return id;
}

int algoveri_segmenttree_build_from_array(int *a, int low, int high, SegmentNode *nodes, int *used)
/*@ With (aa : list Z) (n : Z) (start : Z) (cap : Z)
 Require 0 <= low && low < high && high <= n && n <= 2147483647 && Nonneg(aa,low,high) &&
 0 <= start && start+2*(high-low)-1 <= cap && cap <= 2147483647 &&
 IntArray::full(a,n,aa) * store(used,int,start) * Pool(nodes,start,cap)
 Ensure exists (tree : Tree), __return == start && Root(tree) == start && ArrayTree(aa,low,high,tree) &&
 IntArray::full(a,n,aa) * store(used,int,start+2*(high-low)-1) * Pool(nodes,start+2*(high-low)-1,cap) *
 store(&((nodes+Root(tree))->low),int,Low(tree)) * store(&((nodes+Root(tree))->high),int,High(tree)) *
 store(&((nodes+Root(tree))->val),int,Value(tree)) * store(&((nodes+Root(tree))->left),int,Root(Left(tree))) *
 store(&((nodes+Root(tree))->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
{
    int id;
    if (low + 1 == high) {
        return new_segment_node(nodes, used, low, high, a[low]);
    }
    id = new_segment_node(nodes, used, low, high, 0);
    /*@ Assert id == start && a == a@pre && low == low@pre && high == high@pre && nodes == nodes@pre && used == used@pre &&
 0 <= low && low < high && high <= n && n <= 2147483647 && low+1 != high && Nonneg(aa,low,high) &&
 0 <= start && start+2*(high-low)-1 <= cap && cap <= 2147483647 &&
 IntArray::full(a,n,aa) * store(used,int,start+1) * Pool(nodes,start+1,cap) *
 store(&((nodes+id)->low),int,low) * store(&((nodes+id)->high),int,high) * store(&((nodes+id)->val),int,0) *
 store(&((nodes+id)->left),int,-1) * store(&((nodes+id)->right),int,-1) */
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
    /*@ Assert root == Root(tree) && root == root@pre && nodes == nodes@pre && ql == ql@pre && qr == qr@pre && ql < qr &&
 0 <= root && root <= 2147483647 && Valid(tree) &&
 store(&((nodes+root)->low),int,Low(tree)) * store(&((nodes+root)->high),int,High(tree)) * store(&((nodes+root)->val),int,Value(tree)) *
 store(&((nodes+root)->left),int,Root(Left(tree))) * store(&((nodes+root)->right),int,Root(Right(tree))) *
 HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    if (qr <= nodes[root].low || nodes[root].high <= ql) return INT_MIN;
    if (ql <= nodes[root].low && nodes[root].high <= qr) return nodes[root].val;
    int left = algoveri_segmenttree_query(nodes, nodes[root].left, ql, qr) /*@ where tree=Left(tree) */;
    int right = algoveri_segmenttree_query(nodes, nodes[root].right, ql, qr) /*@ where tree=Right(tree) */;
    return imax(left, right);
}
