/*@ Extern Coq (sum : list Z -> Z) 
               (sublist : {A} -> Z -> Z -> list A -> list A)
               (IntArray::full : Z -> Z -> list Z -> Assertion)
               (IntArray::missing_i: Z -> Z -> Z -> Z -> list Z -> Assertion)
               (store_array_box: Z -> Z -> list Z -> Assertion)
               (store_array_box_array: Z -> list Z -> Assertion)
               (IntArray::seg: Z -> Z -> Z -> list Z -> Assertion)
               (IntArray::seg_shape: Z -> Z -> Z -> Assertion)
               (IntArray::full_shape: Z -> Z -> Assertion)
               (IntArray::missing_i_shape : Z -> Z -> Z -> Z -> Assertion)
               (IntArray::undef_full : Z -> Z -> Assertion)
               (IntArray::undef_seg: Z -> Z -> Z -> Assertion)
               (IntArray::undef_missing_i: Z -> Z -> Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (replace_Znth: {A} -> Z -> A -> list A -> list A)
               (zeros: Z -> list Z)
*/

/*@ include strategies "int_array.strategies" */



typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.annotations */
/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq
  (Empty : Tree)
  (Node : Z -> Z -> Z -> Tree -> Tree -> Tree)
  (Focus : Tree -> Z -> Tree)
  (Key : Tree -> Z)
  (Root : Tree -> Z)
  (Left : Tree -> Tree)
  (Right : Tree -> Tree)
  (SetColor : Tree -> Z -> Tree)
  (Blacken : Tree -> Tree)
  (RotateLeft : Tree -> Tree)
  (RotateRight : Tree -> Tree)
  (FlipColors : Tree -> Tree)
  (Fixup : Tree -> Tree)
  (Insert : Tree -> Z -> Z -> Tree)
  (PeekColor : Tree -> Z -> Z)
  (RedAt : Tree -> Z -> Z)
  (RedFrame : Z -> Tree -> Z -> Assertion)
  (LeftStage : Tree -> Tree)
  (RightStage : Tree -> Tree)
  (Descend : Tree -> Z -> Z -> Tree)
  (Color : Tree -> Z)
  (Count : Tree -> Z)
  (Build : list Z -> Tree)
  (Final : list Z -> Z -> Tree)
  (Preorder : Tree -> list Z)
  (Written : list Z -> Z -> list Z -> list Z)
  (LLRBT : Tree -> Prop)
  (InsertResult : Tree -> Tree -> Z -> Prop)
  (HeapTree : Z -> Tree -> Assertion)
  (Pool : Z -> Z -> Z -> Assertion)
*/

static int new_rb_node(RBNode *nodes, int *used, int val, int red)
/*@ With u cap
 Require 0 <= u && u < cap && cap <= 1073741823 && 0 <= red && red <= 1 &&
 store(used,int,u) * Pool(nodes,u,cap)
 Ensure __return == u && store(used,int,u+1) *
 HeapTree(nodes,Node(u,val,red,Empty,Empty)) * Pool(nodes,u+1,cap) */
{
    /*@ Pool(nodes,u,cap) which implies
 undef_data_at(&((nodes+u)->val),int) * undef_data_at(&((nodes+u)->red),int) *
 undef_data_at(&((nodes+u)->left),int) * undef_data_at(&((nodes+u)->right),int) * Pool(nodes,u+1,cap) */
    int idx = *used;

    nodes[idx].val = val;
    nodes[idx].red = red;
    nodes[idx].left = -1;
    nodes[idx].right = -1;
    *used = idx + 1;
    return idx;
}

static int is_red(RBNode *nodes, int idx)
/*@ With t focus
 Require 0 <= focus && focus <= 1 && idx == Root(Focus(t,focus)) && HeapTree(nodes,t)
 Ensure __return == RedAt(t,idx) && HeapTree(nodes,t) */
{
    if (idx < 0) return 0;

    /*@ idx == idx && HeapTree(nodes,t) which implies
 exists c, 0 <= c && c <= 1 && c == PeekColor(t,idx) &&
 store(&((nodes+idx)->red),int,c) * RedFrame(nodes,t,idx) */
    return nodes[idx].red != 0;
}

static int left_of(RBNode *nodes, int idx)
/*@ With t
 Require idx == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(Left(t)) && HeapTree(nodes,t) */
{
    if (idx < 0) return -1;

    /*@ idx == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= idx && idx <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+idx)->val),int,Key(t)) * store(&((nodes+idx)->red),int,Color(t)) *
 store(&((nodes+idx)->left),int,Root(Left(t))) * store(&((nodes+idx)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    return nodes[idx].left;
}

static int rotate_left_rb(RBNode *nodes, int h)
/*@ With t
 Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(RotateLeft(t)) && HeapTree(nodes,RotateLeft(t)) */
{
    if (h < 0) return h;

    /*@ h == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+h)->val),int,Key(t)) * store(&((nodes+h)->red),int,Color(t)) *
 store(&((nodes+h)->left),int,Root(Left(t))) * store(&((nodes+h)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    int x = nodes[h].right;
    if (x < 0) return h;
    /*@ x == Root(Right(t)) && HeapTree(nodes,Right(t)) which implies
 Right(t) != Empty && 1 <= Count(Right(t)) &&
 Count(Right(t)) == 1+Count(Left(Right(t)))+Count(Right(Right(t))) &&
 0 <= Count(Left(Right(t))) && 0 <= Count(Right(Right(t))) &&
 0 <= x && x <= 2147483647 && -2147483648 <= Key(Right(t)) && Key(Right(t)) <= 2147483647 &&
 0 <= Color(Right(t)) && Color(Right(t)) <= 1 &&
 store(&((nodes+x)->val),int,Key(Right(t))) * store(&((nodes+x)->red),int,Color(Right(t))) *
 store(&((nodes+x)->left),int,Root(Left(Right(t)))) * store(&((nodes+x)->right),int,Root(Right(Right(t)))) *
 HeapTree(nodes,Left(Right(t))) * HeapTree(nodes,Right(Right(t))) */

    nodes[h].right = nodes[x].left;
    nodes[x].left = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static int rotate_right_rb(RBNode *nodes, int h)
/*@ With t
 Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(RotateRight(t)) && HeapTree(nodes,RotateRight(t)) */
{
    if (h < 0) return h;

    /*@ h == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+h)->val),int,Key(t)) * store(&((nodes+h)->red),int,Color(t)) *
 store(&((nodes+h)->left),int,Root(Left(t))) * store(&((nodes+h)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    int x = nodes[h].left;
    if (x < 0) return h;
    /*@ x == Root(Left(t)) && HeapTree(nodes,Left(t)) which implies
 Left(t) != Empty && 1 <= Count(Left(t)) &&
 Count(Left(t)) == 1+Count(Left(Left(t)))+Count(Right(Left(t))) &&
 0 <= Count(Left(Left(t))) && 0 <= Count(Right(Left(t))) &&
 0 <= x && x <= 2147483647 && -2147483648 <= Key(Left(t)) && Key(Left(t)) <= 2147483647 &&
 0 <= Color(Left(t)) && Color(Left(t)) <= 1 &&
 store(&((nodes+x)->val),int,Key(Left(t))) * store(&((nodes+x)->red),int,Color(Left(t))) *
 store(&((nodes+x)->left),int,Root(Left(Left(t)))) * store(&((nodes+x)->right),int,Root(Right(Left(t)))) *
 HeapTree(nodes,Left(Left(t))) * HeapTree(nodes,Right(Left(t))) */

    nodes[h].left = nodes[x].right;
    nodes[x].right = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static void flip_colors_rb(RBNode *nodes, int h)
/*@ With t
 Require h == Root(t) && HeapTree(nodes,t)
 Ensure HeapTree(nodes,FlipColors(t)) */
{
    if (h < 0) return;

    /*@ h == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+h)->val),int,Key(t)) * store(&((nodes+h)->red),int,Color(t)) *
 store(&((nodes+h)->left),int,Root(Left(t))) * store(&((nodes+h)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    if (nodes[h].left < 0) return;
    if (nodes[h].right < 0) return;

    /*@ Root(Left(t)) == Root(Left(t)) && HeapTree(nodes,Left(t)) which implies
 Left(t) != Empty && 1 <= Count(Left(t)) &&
 Count(Left(t)) == 1+Count(Left(Left(t)))+Count(Right(Left(t))) &&
 0 <= Count(Left(Left(t))) && 0 <= Count(Right(Left(t))) &&
 0 <= Root(Left(t)) && Root(Left(t)) <= 2147483647 && -2147483648 <= Key(Left(t)) && Key(Left(t)) <= 2147483647 &&
 0 <= Color(Left(t)) && Color(Left(t)) <= 1 &&
 store(&((nodes+Root(Left(t)))->val),int,Key(Left(t))) * store(&((nodes+Root(Left(t)))->red),int,Color(Left(t))) *
 store(&((nodes+Root(Left(t)))->left),int,Root(Left(Left(t)))) * store(&((nodes+Root(Left(t)))->right),int,Root(Right(Left(t)))) *
 HeapTree(nodes,Left(Left(t))) * HeapTree(nodes,Right(Left(t))) */
    /*@ Root(Right(t)) == Root(Right(t)) && HeapTree(nodes,Right(t)) which implies
 Right(t) != Empty && 1 <= Count(Right(t)) &&
 Count(Right(t)) == 1+Count(Left(Right(t)))+Count(Right(Right(t))) &&
 0 <= Count(Left(Right(t))) && 0 <= Count(Right(Right(t))) &&
 0 <= Root(Right(t)) && Root(Right(t)) <= 2147483647 && -2147483648 <= Key(Right(t)) && Key(Right(t)) <= 2147483647 &&
 0 <= Color(Right(t)) && Color(Right(t)) <= 1 &&
 store(&((nodes+Root(Right(t)))->val),int,Key(Right(t))) * store(&((nodes+Root(Right(t)))->red),int,Color(Right(t))) *
 store(&((nodes+Root(Right(t)))->left),int,Root(Left(Right(t)))) * store(&((nodes+Root(Right(t)))->right),int,Root(Right(Right(t)))) *
 HeapTree(nodes,Left(Right(t))) * HeapTree(nodes,Right(Right(t))) */
    nodes[h].red = 1 - nodes[h].red;
    nodes[nodes[h].left].red = 1 - nodes[nodes[h].left].red;
    nodes[nodes[h].right].red = 1 - nodes[nodes[h].right].red;
}

static int fixup_rb(RBNode *nodes, int h)
/*@ With t
 Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(Fixup(t)) && HeapTree(nodes,Fixup(t)) */
{
    if (h < 0) return h;

    /*@ h == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+h)->val),int,Key(t)) * store(&((nodes+h)->red),int,Color(t)) *
 store(&((nodes+h)->left),int,Root(Left(t))) * store(&((nodes+h)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    if (is_red(nodes, nodes[h].right) /*@ where t=Right(t), focus=0 */  && !is_red(nodes, nodes[h].left) /*@ where t=Left(t), focus=0 */ ) {

        /*@ t != Empty && h == Root(t) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+h)->val),int,Key(t)) * store(&((nodes+h)->red),int,Color(t)) *
 store(&((nodes+h)->left),int,Root(Left(t))) * store(&((nodes+h)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t))
 which implies h == Root(t) && HeapTree(nodes,t) */
        h = rotate_left_rb(nodes, h) ;
    }

    /*@ Assert t != Empty && 0 <= h && h == Root(LeftStage(t)) && HeapTree(nodes,LeftStage(t)) */
    /*@ h == Root(LeftStage(t)) && HeapTree(nodes,LeftStage(t)) which implies
 LeftStage(t) != Empty && 1 <= Count(LeftStage(t)) &&
 Count(LeftStage(t)) == 1+Count(Left(LeftStage(t)))+Count(Right(LeftStage(t))) &&
 0 <= Count(Left(LeftStage(t))) && 0 <= Count(Right(LeftStage(t))) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(LeftStage(t)) && Key(LeftStage(t)) <= 2147483647 &&
 0 <= Color(LeftStage(t)) && Color(LeftStage(t)) <= 1 &&
 store(&((nodes+h)->val),int,Key(LeftStage(t))) * store(&((nodes+h)->red),int,Color(LeftStage(t))) *
 store(&((nodes+h)->left),int,Root(Left(LeftStage(t)))) * store(&((nodes+h)->right),int,Root(Right(LeftStage(t)))) *
 HeapTree(nodes,Left(LeftStage(t))) * HeapTree(nodes,Right(LeftStage(t))) */
    if (is_red(nodes, nodes[h].left) /*@ where t=Left(LeftStage(t)), focus=0 */  && is_red(nodes, left_of(nodes, nodes[h].left) /*@ where t=Left(LeftStage(t)) */ ) /*@ where t=Left(LeftStage(t)), focus=1 */ ) {

        /*@ LeftStage(t) != Empty && h == Root(LeftStage(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(LeftStage(t)) && Key(LeftStage(t)) <= 2147483647 &&
 0 <= Color(LeftStage(t)) && Color(LeftStage(t)) <= 1 &&
 store(&((nodes+h)->val),int,Key(LeftStage(t))) * store(&((nodes+h)->red),int,Color(LeftStage(t))) *
 store(&((nodes+h)->left),int,Root(Left(LeftStage(t)))) * store(&((nodes+h)->right),int,Root(Right(LeftStage(t)))) *
 HeapTree(nodes,Left(LeftStage(t))) * HeapTree(nodes,Right(LeftStage(t)))
 which implies h == Root(LeftStage(t)) && HeapTree(nodes,LeftStage(t)) */
        h = rotate_right_rb(nodes, h) ;
    }

    /*@ Assert t != Empty && 0 <= h && h == Root(RightStage(t)) && HeapTree(nodes,RightStage(t)) */
    /*@ h == Root(RightStage(t)) && HeapTree(nodes,RightStage(t)) which implies
 RightStage(t) != Empty && 1 <= Count(RightStage(t)) &&
 Count(RightStage(t)) == 1+Count(Left(RightStage(t)))+Count(Right(RightStage(t))) &&
 0 <= Count(Left(RightStage(t))) && 0 <= Count(Right(RightStage(t))) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(RightStage(t)) && Key(RightStage(t)) <= 2147483647 &&
 0 <= Color(RightStage(t)) && Color(RightStage(t)) <= 1 &&
 store(&((nodes+h)->val),int,Key(RightStage(t))) * store(&((nodes+h)->red),int,Color(RightStage(t))) *
 store(&((nodes+h)->left),int,Root(Left(RightStage(t)))) * store(&((nodes+h)->right),int,Root(Right(RightStage(t)))) *
 HeapTree(nodes,Left(RightStage(t))) * HeapTree(nodes,Right(RightStage(t))) */
    if (is_red(nodes, nodes[h].left) /*@ where t=Left(RightStage(t)), focus=0 */  && is_red(nodes, nodes[h].right) /*@ where t=Right(RightStage(t)), focus=0 */ ) {

        /*@ RightStage(t) != Empty && h == Root(RightStage(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(RightStage(t)) && Key(RightStage(t)) <= 2147483647 &&
 0 <= Color(RightStage(t)) && Color(RightStage(t)) <= 1 &&
 store(&((nodes+h)->val),int,Key(RightStage(t))) * store(&((nodes+h)->red),int,Color(RightStage(t))) *
 store(&((nodes+h)->left),int,Root(Left(RightStage(t)))) * store(&((nodes+h)->right),int,Root(Right(RightStage(t)))) *
 HeapTree(nodes,Left(RightStage(t))) * HeapTree(nodes,Right(RightStage(t)))
 which implies h == Root(RightStage(t)) && HeapTree(nodes,RightStage(t)) */
        flip_colors_rb(nodes, h) ;
    }
    return h;
}

static int llrbt_insert_node(RBNode *nodes, int h, int val, int *used)
/*@ With t u cap
 Require h == Root(t) && 0 <= Count(t) && Count(t) <= u &&
 0 <= u && u < cap && cap <= 1073741823 &&
 HeapTree(nodes,t) * store(used,int,u) * Pool(nodes,u,cap)
 Ensure __return == Root(Insert(t,val,u)) &&
 0 <= Count(Insert(t,val,u)) && Count(Insert(t,val,u)) <= u+Count(Insert(t,val,u))-Count(t) &&
 u <= u+Count(Insert(t,val,u))-Count(t) && u+Count(Insert(t,val,u))-Count(t) <= u+1 &&
 HeapTree(nodes,Insert(t,val,u)) * store(used,int,u+Count(Insert(t,val,u))-Count(t)) *
 Pool(nodes,u+Count(Insert(t,val,u))-Count(t),cap) */
{
    if (h < 0) return new_rb_node(nodes, used, val, 1);

    /*@ h == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= h && h <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+h)->val),int,Key(t)) * store(&((nodes+h)->red),int,Color(t)) *
 store(&((nodes+h)->left),int,Root(Left(t))) * store(&((nodes+h)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    if (val < nodes[h].val) {
        nodes[h].left = llrbt_insert_node(nodes, nodes[h].left, val, used) /*@ where t=Left(t), u=u, cap=cap */;
    } else if (val > nodes[h].val) {
        nodes[h].right = llrbt_insert_node(nodes, nodes[h].right, val, used) /*@ where t=Right(t), u=u, cap=cap */;
    }

    /*@ Assert t != Empty && h == Root(Descend(t,val,u)) &&
 0 <= Count(t) && Count(t) <= u && 0 <= u && u < cap && cap <= 1073741823 &&
 HeapTree(nodes,Descend(t,val,u)) *
 store(used,int,u+Count(Descend(t,val,u))-Count(t)) *
 Pool(nodes,u+Count(Descend(t,val,u))-Count(t),cap) */
    return fixup_rb(nodes, h) ;
}

static void preorder_rb_pairs(RBNode *nodes, int root, int *out, int *len)
/*@ With t old start cap
 Require root == Root(t) && 0 <= start && start+2*Count(t) <= cap && cap <= 2147483646 &&
 Zlength(old) == cap && HeapTree(nodes,t) * IntArray::full(out,cap,old) * store(len,int,start)
 Ensure HeapTree(nodes,t) * IntArray::full(out,cap,Written(old,start,Preorder(t))) *
 store(len,int,start+2*Count(t)) */
{
    if (root < 0) return;

    /*@ root == Root(t) && HeapTree(nodes,t) which implies
 t != Empty && 1 <= Count(t) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 0 <= root && root <= 2147483647 && -2147483648 <= Key(t) && Key(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 store(&((nodes+root)->val),int,Key(t)) * store(&((nodes+root)->red),int,Color(t)) *
 store(&((nodes+root)->left),int,Root(Left(t))) * store(&((nodes+root)->right),int,Root(Right(t))) *
 HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */
    out[*len] = nodes[root].val;
    *len = *len + 1;

    out[*len] = nodes[root].red;
    *len = *len + 1;

    preorder_rb_pairs(nodes, nodes[root].left, out, len) /*@ where t=Left(t), old=replace_Znth(start+1,Color(t),replace_Znth(start,Key(t),old)), start=start+2, cap=cap */;

    preorder_rb_pairs(nodes, nodes[root].right, out, len) /*@ where t=Right(t), old=Written(replace_Znth(start+1,Color(t),replace_Znth(start,Key(t),old)),start+2,Preorder(Left(t))), start=start+2+2*Count(Left(t)), cap=cap */;
}

int algoveri_llrbt_insert(int val, int *a, int n, int *out, RBNode *nodes, int *used)
/*@ With keys old Require 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) * store(used,int,0) * Pool(nodes,0,n+1)
 Ensure __return == 2*Count(Final(keys,val)) && LLRBT(Final(keys,val)) && Color(Final(keys,val)) == 0 &&
 InsertResult(Build(keys),Final(keys,val),val) && IntArray::full(a,n,keys) *
 IntArray::full(out,2*(n+1),Written(old,0,Preorder(Final(keys,val)))) * store(used,int,Count(Final(keys,val))) *
 HeapTree(nodes,Final(keys,val)) * Pool(nodes,Count(Final(keys,val)),n+1) */
{
    int root = -1;

    /*@ Inv Assert
 val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre &&
 0 <= i && i <= n && 0 <= n && n <= 1073741822 &&
 Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
 root == Root(Build(sublist(0,i,keys))) &&
 0 <= Count(Build(sublist(0,i,keys))) && Count(Build(sublist(0,i,keys))) <= i &&
 LLRBT(Build(sublist(0,i,keys))) && Color(Build(sublist(0,i,keys))) == 0 &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
 store(used,int,Count(Build(sublist(0,i,keys)))) *
 HeapTree(nodes,Build(sublist(0,i,keys))) * Pool(nodes,Count(Build(sublist(0,i,keys))),n+1) */
    for (int i = 0; i < n; i++) {
        root = llrbt_insert_node(nodes, root, a[i], used) /*@ where t=Build(sublist(0,i,keys)), u=Count(Build(sublist(0,i,keys))), cap=n+1 */;
        /*@ Assert val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre &&
 0 <= i && i < n && 0 <= n && n <= 1073741822 &&
 Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
 root == Root(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) && 0 <= Count(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) && Count(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) <= i+1 &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
 store(used,int,Count(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) * HeapTree(nodes,Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) * Pool(nodes,Count(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))),n+1) */

        /*@ root == Root(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) && HeapTree(nodes,Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) which implies
 Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))) != Empty && 1 <= Count(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) &&
 Count(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) == 1+Count(Left(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))))+Count(Right(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) &&
 0 <= Count(Left(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) && 0 <= Count(Right(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) &&
 0 <= root && root <= 2147483647 && -2147483648 <= Key(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) && Key(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) <= 2147483647 &&
 0 <= Color(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) && Color(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))) <= 1 &&
 store(&((nodes+root)->val),int,Key(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) * store(&((nodes+root)->red),int,Color(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) *
 store(&((nodes+root)->left),int,Root(Left(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))))) * store(&((nodes+root)->right),int,Root(Right(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys))))))) *
 HeapTree(nodes,Left(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) * HeapTree(nodes,Right(Insert(Build(sublist(0,i,keys)),Znth(i,keys,0),Count(Build(sublist(0,i,keys)))))) */
        if (root >= 0) nodes[root].red = 0;
    }

    /*@ Assert val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre &&
 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
 root == Root(Build(keys)) && 0 <= Count(Build(keys)) && Count(Build(keys)) <= n &&
 LLRBT(Build(keys)) && Color(Build(keys)) == 0 &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
 store(used,int,Count(Build(keys))) * HeapTree(nodes,Build(keys)) * Pool(nodes,Count(Build(keys)),n+1) */
    root = llrbt_insert_node(nodes, root, val, used) /*@ where t=Build(keys), u=Count(Build(keys)), cap=n+1 */;

    /*@ root == Root(Insert(Build(keys),val,Count(Build(keys)))) && HeapTree(nodes,Insert(Build(keys),val,Count(Build(keys)))) which implies
 Insert(Build(keys),val,Count(Build(keys))) != Empty && 1 <= Count(Insert(Build(keys),val,Count(Build(keys)))) &&
 Count(Insert(Build(keys),val,Count(Build(keys)))) == 1+Count(Left(Insert(Build(keys),val,Count(Build(keys)))))+Count(Right(Insert(Build(keys),val,Count(Build(keys))))) &&
 0 <= Count(Left(Insert(Build(keys),val,Count(Build(keys))))) && 0 <= Count(Right(Insert(Build(keys),val,Count(Build(keys))))) &&
 0 <= root && root <= 2147483647 && -2147483648 <= Key(Insert(Build(keys),val,Count(Build(keys)))) && Key(Insert(Build(keys),val,Count(Build(keys)))) <= 2147483647 &&
 0 <= Color(Insert(Build(keys),val,Count(Build(keys)))) && Color(Insert(Build(keys),val,Count(Build(keys)))) <= 1 &&
 store(&((nodes+root)->val),int,Key(Insert(Build(keys),val,Count(Build(keys))))) * store(&((nodes+root)->red),int,Color(Insert(Build(keys),val,Count(Build(keys))))) *
 store(&((nodes+root)->left),int,Root(Left(Insert(Build(keys),val,Count(Build(keys)))))) * store(&((nodes+root)->right),int,Root(Right(Insert(Build(keys),val,Count(Build(keys)))))) *
 HeapTree(nodes,Left(Insert(Build(keys),val,Count(Build(keys))))) * HeapTree(nodes,Right(Insert(Build(keys),val,Count(Build(keys))))) */
    if (root >= 0) nodes[root].red = 0;
    /*@ Assert root == Root(Final(keys,val)) &&
 val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre &&
 0 <= Count(Final(keys,val)) && Count(Final(keys,val)) <= n+1 &&
 LLRBT(Final(keys,val)) && Color(Final(keys,val)) == 0 && InsertResult(Build(keys),Final(keys,val),val) &&
 Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= n && n <= 1073741822 &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
 store(used,int,Count(Final(keys,val))) * HeapTree(nodes,Final(keys,val)) * Pool(nodes,Count(Final(keys,val)),n+1) */
    int len = 0;

    preorder_rb_pairs(nodes, root, out, &len) /*@ where t=Final(keys,val), old=old, start=0, cap=2*(n+1) */;
    return len;
}
