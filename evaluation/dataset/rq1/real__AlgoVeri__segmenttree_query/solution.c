#include <limits.h>
/*@ Extern Coq (IntArray::full : Z -> Z -> list Z -> Assertion)
  (Znth : {A} -> Z -> list A -> A -> A) */
/*@ include strategies "int_array.strategies" */

typedef struct SegmentNode {
    int low;
    int high;
    int val;
    int left;
    int right;
} SegmentNode;

/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq
  (Root : Tree -> Z)
  (Valid : Tree -> Prop)
  (QueryResult : Tree -> Z -> Z -> Z -> Prop)
  (HeapTree : Z -> Tree -> Assertion)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.spec_lib */

/*@ Extern Coq
  (Empty : Tree)
  (Node : Z -> Z -> Z -> Z -> Tree -> Tree -> Tree)
  (Low : Tree -> Z) (High : Tree -> Z) (Value : Tree -> Z)
  (Z::max : Z -> Z -> Z)
  (Fields : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Assertion)
  (LeftRoot : Tree -> Z) (RightRoot : Tree -> Z)
  (TreeBelow : Z -> Tree -> Assertion)
  (NodePool : Z -> Z -> Z -> Assertion)
  (SourceValues : list Z -> Prop)
  (Built : Tree -> list Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.annotation_lib */

static int imax(int a, int b)
/*@ Require emp
    Ensure __return == Z::max(a,b) && emp */
{
    if (a > b) return a;
    return b;
}

static int new_segment_node(SegmentNode *nodes, int *used, int low, int high, int val)
/*@ With (u : Z) (limit : Z)
    Require 0 <= u && u < limit && limit <= INT_MAX &&
      data_at(used, int, u) * NodePool(nodes,u,limit)
    Ensure __return == u && data_at(used, int, u+1) *
      Fields(nodes,u,low,high,val,-1,-1) * NodePool(nodes,u+1,limit) */
{
    /*@ NodePool(nodes,u,limit)
        which implies
        undef_data_at(&((nodes + (u)*sizeof(SegmentNode))->low), int) *
        undef_data_at(&((nodes + (u)*sizeof(SegmentNode))->high), int) *
        undef_data_at(&((nodes + (u)*sizeof(SegmentNode))->val), int) *
        undef_data_at(&((nodes + (u)*sizeof(SegmentNode))->left), int) *
        undef_data_at(&((nodes + (u)*sizeof(SegmentNode))->right), int) * NodePool(nodes,u+1,limit) */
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
/*@ With (xs : list Z) (n : Z) (u : Z) (limit : Z)
    Require 0 <= low && low < high && high <= n && n <= INT_MAX &&
      0 <= u && u + 2*(high-low)-1 <= limit && limit <= INT_MAX &&
      Zlength(xs) == n && SourceValues(xs) &&
      IntArray::full(a,n,xs) * data_at(used,int,u) * NodePool(nodes,u,limit)
    Ensure exists (tree : Tree),
      Built(tree,xs,u,low,high) && __return == Root(tree) &&
      IntArray::full(a,n,xs) * data_at(used,int,u+2*(high-low)-1) *
      HeapTree(nodes,tree) * NodePool(nodes,u+2*(high-low)-1,limit) */
{
    int id;
    if (low + 1 == high) {
        return new_segment_node(nodes, used, low, high, a[low]);
    }
    id = new_segment_node(nodes, used, low, high, 0);
    /*@ Fields(nodes,id,low,high,0,-1,-1)
      which implies
      data_at(&((nodes + (id)*sizeof(SegmentNode))->low),int,low) * data_at(&((nodes + (id)*sizeof(SegmentNode))->high),int,high) *
      data_at(&((nodes + (id)*sizeof(SegmentNode))->val),int,0) * data_at(&((nodes + (id)*sizeof(SegmentNode))->left),int,-1) *
      data_at(&((nodes + (id)*sizeof(SegmentNode))->right),int,-1) */
    int mid = low + (high - low) / 2;
    nodes[id].left = algoveri_segmenttree_build_from_array(a, low, mid, nodes, used) /*@ where xs = xs, n = n, u = u+1, limit = limit */;
    nodes[id].right = algoveri_segmenttree_build_from_array(a, mid, high, nodes, used) /*@ where xs = xs, n = n, u = u+1+2*(mid-low)-1, limit = limit */;
    /*@ Assert exists (lt : Tree) (rt : Tree),
      Built(lt,xs,u+1,low,mid) &&
      Built(rt,xs,u+2*(mid-low),mid,high) && id == u &&
      IntArray::full(a,n,xs) * data_at(used,int,u+2*(high-low)-1) *
      Fields(nodes,id,low,high,0,Root(lt),Root(rt)) *
      HeapTree(nodes,lt) * HeapTree(nodes,rt) *
      NodePool(nodes,u+2*(high-low)-1,limit) */
    /*@ Given lt rt */
    /*@ Fields(nodes,id,low,high,0,Root(lt),Root(rt))
      which implies
      data_at(&((nodes + id*sizeof(SegmentNode))->low),int,low) *
      data_at(&((nodes + id*sizeof(SegmentNode))->high),int,high) *
      data_at(&((nodes + id*sizeof(SegmentNode))->val),int,0) *
      data_at(&((nodes + id*sizeof(SegmentNode))->left),int,Root(lt)) *
      data_at(&((nodes + id*sizeof(SegmentNode))->right),int,Root(rt)) */
    /*@ HeapTree(nodes,lt) && Built(lt,xs,u+1,low,mid)
      which implies
      Built(lt,xs,u+1,low,mid) &&
      data_at(&((nodes + (Root(lt))*sizeof(SegmentNode))->low),int,Low(lt)) *
      data_at(&((nodes + (Root(lt))*sizeof(SegmentNode))->high),int,High(lt)) *
      data_at(&((nodes + (Root(lt))*sizeof(SegmentNode))->val),int,Value(lt)) *
      data_at(&((nodes + (Root(lt))*sizeof(SegmentNode))->left),int,LeftRoot(lt)) *
      data_at(&((nodes + (Root(lt))*sizeof(SegmentNode))->right),int,RightRoot(lt)) * TreeBelow(nodes,lt) */
    /*@ HeapTree(nodes,rt) && Built(rt,xs,u+2*(mid-low),mid,high)
      which implies
      Built(rt,xs,u+2*(mid-low),mid,high) &&
      data_at(&((nodes + (Root(rt))*sizeof(SegmentNode))->low),int,Low(rt)) *
      data_at(&((nodes + (Root(rt))*sizeof(SegmentNode))->high),int,High(rt)) *
      data_at(&((nodes + (Root(rt))*sizeof(SegmentNode))->val),int,Value(rt)) *
      data_at(&((nodes + (Root(rt))*sizeof(SegmentNode))->left),int,LeftRoot(rt)) *
      data_at(&((nodes + (Root(rt))*sizeof(SegmentNode))->right),int,RightRoot(rt)) * TreeBelow(nodes,rt) */
    nodes[id].val = imax(nodes[nodes[id].left].val, nodes[nodes[id].right].val);
    return id;
}

int algoveri_segmenttree_query(SegmentNode *nodes, int root, int ql, int qr)
/*@ With (tree : Tree)
 Require root == Root(tree) && Valid(tree) && ql < qr && HeapTree(nodes,tree)
 Ensure QueryResult(tree,ql,qr,__return) && HeapTree(nodes,tree) */
{
    /*@ HeapTree(nodes,tree) && Valid(tree) && root == Root(tree)
      which implies exists (lt : Tree) (rt : Tree),
      tree == Node(root,Low(tree),High(tree),Value(tree),lt,rt) &&
      Valid(tree) && 0 <= root && root <= INT_MAX &&
      data_at(&((nodes + (root)*sizeof(SegmentNode))->low),int,Low(tree)) *
      data_at(&((nodes + (root)*sizeof(SegmentNode))->high),int,High(tree)) *
      data_at(&((nodes + (root)*sizeof(SegmentNode))->val),int,Value(tree)) *
      data_at(&((nodes + (root)*sizeof(SegmentNode))->left),int,Root(lt)) *
      data_at(&((nodes + (root)*sizeof(SegmentNode))->right),int,Root(rt)) *
      HeapTree(nodes,lt) * HeapTree(nodes,rt) */
    /*@ Given lt rt */
    if (qr <= nodes[root].low || nodes[root].high <= ql) return INT_MIN;
    if (ql <= nodes[root].low && nodes[root].high <= qr) return nodes[root].val;
    /*@ Assert
      tree == Node(root,Low(tree),High(tree),Value(tree),lt,rt) &&
      Valid(tree) && Valid(lt) && Valid(rt) && ql < qr &&
      root == Root(tree) && 0 <= root && root <= INT_MAX &&
      nodes == nodes@pre && root == root@pre && ql == ql@pre && qr == qr@pre &&
      data_at(&((nodes + root*sizeof(SegmentNode))->low),int,Low(tree)) *
      data_at(&((nodes + root*sizeof(SegmentNode))->high),int,High(tree)) *
      data_at(&((nodes + root*sizeof(SegmentNode))->val),int,Value(tree)) *
      data_at(&((nodes + root*sizeof(SegmentNode))->left),int,Root(lt)) *
      data_at(&((nodes + root*sizeof(SegmentNode))->right),int,Root(rt)) *
      HeapTree(nodes,lt) * HeapTree(nodes,rt) */
    int left = algoveri_segmenttree_query(nodes, nodes[root].left, ql, qr) /*@ where tree = lt */;
    int right = algoveri_segmenttree_query(nodes, nodes[root].right, ql, qr) /*@ where tree = rt */;
    return imax(left, right);
}
