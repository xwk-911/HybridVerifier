typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq
 (Empty : Tree) (Node : Z -> Z -> Z -> Tree -> Tree -> Tree)
 (Root : Tree -> Z) (Value : Tree -> Z)
 (Left : Tree -> Tree) (Right : Tree -> Tree)
 (SetColor : Tree -> Z -> Tree) (Blacken : Tree -> Tree)
 (RotateLeft : Tree -> Tree) (RotateRight : Tree -> Tree)
 (FlipColors : Tree -> Tree) (Fixup : Tree -> Tree)
 (Insert : Tree -> Z -> Z -> Tree)
 (MoveRedLeft : Tree -> Tree) (MoveRedRight : Tree -> Tree)
 (MinNode : Tree -> Tree) (WithLeft : Tree -> Tree -> Tree)
 (WithRight : Tree -> Tree -> Tree) (WithValue : Tree -> Z -> Tree)
 (ShiftLeft : Tree -> Tree) (ShiftRight : Tree -> Tree)
 (TurnRight : Tree -> Tree) (ReadyToDelete : Tree -> Tree)
 (Readable : Tree -> Z -> Prop) (HasIndex : Tree -> Z -> Prop) (IndexTree : Tree -> Z -> Tree)
 (RedAt : Tree -> Z -> Z) (LeftAt : Tree -> Z -> Z)
 (ReadRest : Z -> Tree -> Z -> Assertion)
 (TreeFrame : Z -> Tree -> Tree -> Assertion)
 (MinValueRest : Z -> Tree -> Assertion)
 (FixFirst : Tree -> Tree) (FixSecond : Tree -> Tree)
 (MinShift : Tree -> Tree) (DeleteMinCore : Tree -> Tree)
 (DeleteCore : Tree -> Z -> Tree)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.annotation_lib */
/*@ Extern Coq
  (Color : Tree -> Z)
  (Count : Tree -> Z)
  (Build : list Z -> Tree)
  (BuildInsert : list Z -> Z -> Tree)
  (Preorder : Tree -> list Z)
  (Written : list Z -> Z -> list Z -> list Z)
  (LLRBT : Tree -> Prop)
  (HeapTree : Z -> Tree -> Assertion)
  (Pool : Z -> Z -> Z -> Assertion)
*/
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.heap_lemmas */

/*@ Extern Coq
  (Retired : Z -> Z -> Assertion)
  (DeleteFinal : list Z -> Z -> Tree)
  (DeleteResult : Tree -> Tree -> Z -> Prop)
*/

static int new_rb_node(RBNode *nodes, int *used, int val, int red)

/*@ With fresh cap
 Require 0 <= fresh && fresh < cap && cap <= 2147483647 && 0 <= red && red <= 1 &&
 store(used,int,fresh) * Pool(nodes,fresh,cap)
 Ensure __return == fresh && store(used,int,fresh+1) *
 HeapTree(nodes,Node(fresh,val,red,Empty,Empty)) * Pool(nodes,fresh+1,cap) */

{
    /*@ 0 <= fresh && fresh < cap && Pool(nodes,fresh,cap) which implies
       undef_data_at(field_addr(nodes + (fresh)*sizeof(RBNode), RBNode, val),int) * undef_data_at(field_addr(nodes + (fresh)*sizeof(RBNode), RBNode, red),int) *
       undef_data_at(field_addr(nodes + (fresh)*sizeof(RBNode), RBNode, left),int) * undef_data_at(field_addr(nodes + (fresh)*sizeof(RBNode), RBNode, right),int) *
       Pool(nodes,fresh+1,cap) */
    int idx = *used;

    nodes[idx].val = val;
    nodes[idx].red = red;
    nodes[idx].left = -1;
    nodes[idx].right = -1;
    *used = idx + 1;
    return idx;
}

static int is_red(RBNode *nodes, int idx)

/*@ With t
 Require Readable(t,idx) && HeapTree(nodes,t)
 Ensure __return == RedAt(t,idx) && HeapTree(nodes,t) */

{
    if (idx < 0) return 0;
    /*@ 0 <= idx && Readable(t,idx) && HeapTree(nodes,t) which implies
     Root(IndexTree(t,idx)) == idx && 0 <= Color(IndexTree(t,idx)) && Color(IndexTree(t,idx)) <= 1 &&
 Readable(Left(IndexTree(t,idx)),Root(Left(IndexTree(t,idx)))) && Readable(Right(IndexTree(t,idx)),Root(Right(IndexTree(t,idx)))) &&
 1 <= Count(IndexTree(t,idx)) && 0 <= Count(Left(IndexTree(t,idx))) && 0 <= Count(Right(IndexTree(t,idx))) &&
 Count(IndexTree(t,idx)) == 1+Count(Left(IndexTree(t,idx)))+Count(Right(IndexTree(t,idx))) &&
     store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, val),int,Value(IndexTree(t,idx))) *
 store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, red),int,Color(IndexTree(t,idx))) *
 store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, left),int,Root(Left(IndexTree(t,idx)))) *
 store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, right),int,Root(Right(IndexTree(t,idx)))) * ReadRest(nodes,t,idx) */

    return nodes[idx].red != 0;
}

static int left_of(RBNode *nodes, int idx)

/*@ With t
 Require Readable(t,idx) && HeapTree(nodes,t)
 Ensure __return == LeftAt(t,idx) && Readable(t,__return) && HeapTree(nodes,t) */

{
    if (idx < 0) return -1;
    /*@ 0 <= idx && Readable(t,idx) && HeapTree(nodes,t) which implies
     Root(IndexTree(t,idx)) == idx && 0 <= Color(IndexTree(t,idx)) && Color(IndexTree(t,idx)) <= 1 &&
 Readable(Left(IndexTree(t,idx)),Root(Left(IndexTree(t,idx)))) && Readable(Right(IndexTree(t,idx)),Root(Right(IndexTree(t,idx)))) &&
 1 <= Count(IndexTree(t,idx)) && 0 <= Count(Left(IndexTree(t,idx))) && 0 <= Count(Right(IndexTree(t,idx))) &&
 Count(IndexTree(t,idx)) == 1+Count(Left(IndexTree(t,idx)))+Count(Right(IndexTree(t,idx))) &&
     store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, val),int,Value(IndexTree(t,idx))) *
 store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, red),int,Color(IndexTree(t,idx))) *
 store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, left),int,Root(Left(IndexTree(t,idx)))) *
 store(field_addr(nodes + (idx)*sizeof(RBNode), RBNode, right),int,Root(Right(IndexTree(t,idx)))) * ReadRest(nodes,t,idx) */

    return nodes[idx].left;
}

static int rotate_left_rb(RBNode *nodes, int h)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(RotateLeft(t)) && HeapTree(nodes,RotateLeft(t)) */

{
        if (h < 0) return h;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    int x = nodes[h].right;
    if (x < 0) return h;
    /*@ 0 <= Root(Right(t)) && HeapTree(nodes,Right(t)) which implies
 0 <= Root(Right(t)) && Root(Right(t)) <= 2147483647 &&
 -2147483648 <= Value(Right(t)) && Value(Right(t)) <= 2147483647 &&
 0 <= Color(Right(t)) && Color(Right(t)) <= 1 &&
 Readable(Left(Right(t)),Root(Left(Right(t)))) && Readable(Right(Right(t)),Root(Right(Right(t)))) &&
 1 <= Count(Right(t)) && 0 <= Count(Left(Right(t))) && 0 <= Count(Right(Right(t))) &&
 Count(Right(t)) == 1+Count(Left(Right(t)))+Count(Right(Right(t))) &&
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, val),int,Value(Right(t))) *
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, red),int,Color(Right(t))) *
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(Right(t)))) *
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(Right(t)))) * HeapTree(nodes,Left(Right(t))) * HeapTree(nodes,Right(Right(t))) */

    nodes[h].right = nodes[x].left;
    nodes[x].left = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static int rotate_right_rb(RBNode *nodes, int h)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(RotateRight(t)) && HeapTree(nodes,RotateRight(t)) */

{
        if (h < 0) return h;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    int x = nodes[h].left;
    if (x < 0) return h;
    /*@ 0 <= Root(Left(t)) && HeapTree(nodes,Left(t)) which implies
 0 <= Root(Left(t)) && Root(Left(t)) <= 2147483647 &&
 -2147483648 <= Value(Left(t)) && Value(Left(t)) <= 2147483647 &&
 0 <= Color(Left(t)) && Color(Left(t)) <= 1 &&
 Readable(Left(Left(t)),Root(Left(Left(t)))) && Readable(Right(Left(t)),Root(Right(Left(t)))) &&
 1 <= Count(Left(t)) && 0 <= Count(Left(Left(t))) && 0 <= Count(Right(Left(t))) &&
 Count(Left(t)) == 1+Count(Left(Left(t)))+Count(Right(Left(t))) &&
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, val),int,Value(Left(t))) *
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, red),int,Color(Left(t))) *
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(Left(t)))) *
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(Left(t)))) * HeapTree(nodes,Left(Left(t))) * HeapTree(nodes,Right(Left(t))) */

    nodes[h].left = nodes[x].right;
    nodes[x].right = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static void flip_colors_rb(RBNode *nodes, int h)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure Root(FlipColors(t)) == Root(t) && HeapTree(nodes,FlipColors(t)) */

{
        if (h < 0) return;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    if (nodes[h].left < 0) return;
    if (nodes[h].right < 0) return;
    /*@ 0 <= Root(Left(t)) && HeapTree(nodes,Left(t)) which implies
 0 <= Root(Left(t)) && Root(Left(t)) <= 2147483647 &&
 -2147483648 <= Value(Left(t)) && Value(Left(t)) <= 2147483647 &&
 0 <= Color(Left(t)) && Color(Left(t)) <= 1 &&
 Readable(Left(Left(t)),Root(Left(Left(t)))) && Readable(Right(Left(t)),Root(Right(Left(t)))) &&
 1 <= Count(Left(t)) && 0 <= Count(Left(Left(t))) && 0 <= Count(Right(Left(t))) &&
 Count(Left(t)) == 1+Count(Left(Left(t)))+Count(Right(Left(t))) &&
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, val),int,Value(Left(t))) *
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, red),int,Color(Left(t))) *
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(Left(t)))) *
 store(field_addr(nodes + (Root(Left(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(Left(t)))) * HeapTree(nodes,Left(Left(t))) * HeapTree(nodes,Right(Left(t))) */
    /*@ 0 <= Root(Right(t)) && HeapTree(nodes,Right(t)) which implies
 0 <= Root(Right(t)) && Root(Right(t)) <= 2147483647 &&
 -2147483648 <= Value(Right(t)) && Value(Right(t)) <= 2147483647 &&
 0 <= Color(Right(t)) && Color(Right(t)) <= 1 &&
 Readable(Left(Right(t)),Root(Left(Right(t)))) && Readable(Right(Right(t)),Root(Right(Right(t)))) &&
 1 <= Count(Right(t)) && 0 <= Count(Left(Right(t))) && 0 <= Count(Right(Right(t))) &&
 Count(Right(t)) == 1+Count(Left(Right(t)))+Count(Right(Right(t))) &&
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, val),int,Value(Right(t))) *
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, red),int,Color(Right(t))) *
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(Right(t)))) *
 store(field_addr(nodes + (Root(Right(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(Right(t)))) * HeapTree(nodes,Left(Right(t))) * HeapTree(nodes,Right(Right(t))) */

    nodes[h].red = 1 - nodes[h].red;
    nodes[nodes[h].left].red = 1 - nodes[nodes[h].left].red;
    nodes[nodes[h].right].red = 1 - nodes[nodes[h].right].red;
}

static int fixup_rb(RBNode *nodes, int h)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(Fixup(t)) && HeapTree(nodes,Fixup(t)) */

{
        if (h < 0) return h;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    if (is_red(nodes, nodes[h].right) /*@ where t = Right(t) */  && !is_red(nodes, nodes[h].left) /*@ where t = Left(t) */ ) {

        /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(t) && HeapTree(nodes,t) */
        h = rotate_left_rb(nodes, h) ;
    }

    /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(FixFirst(t)) && HeapTree(nodes,FixFirst(t)) */
    /*@ 0 <= Root(FixFirst(t)) && HeapTree(nodes,FixFirst(t)) which implies
 0 <= Root(FixFirst(t)) && Root(FixFirst(t)) <= 2147483647 &&
 -2147483648 <= Value(FixFirst(t)) && Value(FixFirst(t)) <= 2147483647 &&
 0 <= Color(FixFirst(t)) && Color(FixFirst(t)) <= 1 &&
 Readable(Left(FixFirst(t)),Root(Left(FixFirst(t)))) && Readable(Right(FixFirst(t)),Root(Right(FixFirst(t)))) &&
 1 <= Count(FixFirst(t)) && 0 <= Count(Left(FixFirst(t))) && 0 <= Count(Right(FixFirst(t))) &&
 Count(FixFirst(t)) == 1+Count(Left(FixFirst(t)))+Count(Right(FixFirst(t))) &&
 store(field_addr(nodes + (Root(FixFirst(t)))*sizeof(RBNode), RBNode, val),int,Value(FixFirst(t))) *
 store(field_addr(nodes + (Root(FixFirst(t)))*sizeof(RBNode), RBNode, red),int,Color(FixFirst(t))) *
 store(field_addr(nodes + (Root(FixFirst(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(FixFirst(t)))) *
 store(field_addr(nodes + (Root(FixFirst(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(FixFirst(t)))) * HeapTree(nodes,Left(FixFirst(t))) * HeapTree(nodes,Right(FixFirst(t))) */
    if (is_red(nodes, nodes[h].left) /*@ where t = Left(FixFirst(t)) */  && is_red(nodes, left_of(nodes, nodes[h].left) /*@ where t = Left(FixFirst(t)) */ ) /*@ where t = Left(FixFirst(t)) */ ) {

        /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(FixFirst(t)) && HeapTree(nodes,FixFirst(t)) */
        h = rotate_right_rb(nodes, h) ;
    }

    /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(FixSecond(t)) && HeapTree(nodes,FixSecond(t)) */
    /*@ 0 <= Root(FixSecond(t)) && HeapTree(nodes,FixSecond(t)) which implies
 0 <= Root(FixSecond(t)) && Root(FixSecond(t)) <= 2147483647 &&
 -2147483648 <= Value(FixSecond(t)) && Value(FixSecond(t)) <= 2147483647 &&
 0 <= Color(FixSecond(t)) && Color(FixSecond(t)) <= 1 &&
 Readable(Left(FixSecond(t)),Root(Left(FixSecond(t)))) && Readable(Right(FixSecond(t)),Root(Right(FixSecond(t)))) &&
 1 <= Count(FixSecond(t)) && 0 <= Count(Left(FixSecond(t))) && 0 <= Count(Right(FixSecond(t))) &&
 Count(FixSecond(t)) == 1+Count(Left(FixSecond(t)))+Count(Right(FixSecond(t))) &&
 store(field_addr(nodes + (Root(FixSecond(t)))*sizeof(RBNode), RBNode, val),int,Value(FixSecond(t))) *
 store(field_addr(nodes + (Root(FixSecond(t)))*sizeof(RBNode), RBNode, red),int,Color(FixSecond(t))) *
 store(field_addr(nodes + (Root(FixSecond(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(FixSecond(t)))) *
 store(field_addr(nodes + (Root(FixSecond(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(FixSecond(t)))) * HeapTree(nodes,Left(FixSecond(t))) * HeapTree(nodes,Right(FixSecond(t))) */
    if (is_red(nodes, nodes[h].left) /*@ where t = Left(FixSecond(t)) */  && is_red(nodes, nodes[h].right) /*@ where t = Right(FixSecond(t)) */ ) {

        /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(FixSecond(t)) && HeapTree(nodes,FixSecond(t)) */
        flip_colors_rb(nodes, h) ;
    }
    return h;
}

static int llrbt_insert_node(RBNode *nodes, int h, int val, int *used)

/*@ With t fresh cap
 Require h == Root(t) && 0 <= Count(t) && Count(t) <= fresh &&
 0 <= fresh && fresh < cap && cap <= 2147483647 &&
 HeapTree(nodes,t) * store(used,int,fresh) * Pool(nodes,fresh,cap)
 Ensure __return == Root(Insert(t,val,fresh)) &&
 fresh <= fresh+Count(Insert(t,val,fresh))-Count(t) &&
 fresh+Count(Insert(t,val,fresh))-Count(t) <= fresh+1 &&
 HeapTree(nodes,Insert(t,val,fresh)) *
 store(used,int,fresh+Count(Insert(t,val,fresh))-Count(t)) *
 Pool(nodes,fresh+Count(Insert(t,val,fresh))-Count(t),cap) */

{
    if (h < 0) return new_rb_node(nodes, used, val, 1);
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    if (val < nodes[h].val) {
        nodes[h].left = llrbt_insert_node(nodes, nodes[h].left, val, used) /*@ where t = Left(t) */ ;
    } else if (val > nodes[h].val) {
        nodes[h].right = llrbt_insert_node(nodes, nodes[h].right, val, used) /*@ where t = Right(t) */ ;
    }

    /*@ Assert nodes == nodes@pre && used == used@pre && val == val@pre && exists u,
      h == Root(u) && Insert(t,val,fresh) == Fixup(u) && Count(u) == Count(Insert(t,val,fresh)) &&
      HeapTree(nodes,u) * store(used,int,fresh+Count(u)-Count(t)) * Pool(nodes,fresh+Count(u)-Count(t),cap) */
    return fixup_rb(nodes, h) ;
}

static int move_red_left(RBNode *nodes, int h)

/*@ With t Require 0 <= h && h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(MoveRedLeft(t)) && HeapTree(nodes,MoveRedLeft(t)) */

{
    flip_colors_rb(nodes, h) ;
    /*@ 0 <= Root(FlipColors(t)) && HeapTree(nodes,FlipColors(t)) which implies
 0 <= Root(FlipColors(t)) && Root(FlipColors(t)) <= 2147483647 &&
 -2147483648 <= Value(FlipColors(t)) && Value(FlipColors(t)) <= 2147483647 &&
 0 <= Color(FlipColors(t)) && Color(FlipColors(t)) <= 1 &&
 Readable(Left(FlipColors(t)),Root(Left(FlipColors(t)))) && Readable(Right(FlipColors(t)),Root(Right(FlipColors(t)))) &&
 1 <= Count(FlipColors(t)) && 0 <= Count(Left(FlipColors(t))) && 0 <= Count(Right(FlipColors(t))) &&
 Count(FlipColors(t)) == 1+Count(Left(FlipColors(t)))+Count(Right(FlipColors(t))) &&
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, val),int,Value(FlipColors(t))) *
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, red),int,Color(FlipColors(t))) *
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(FlipColors(t)))) *
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(FlipColors(t)))) * HeapTree(nodes,Left(FlipColors(t))) * HeapTree(nodes,Right(FlipColors(t))) */

    /*@ HeapTree(nodes,Right(FlipColors(t))) which implies
 (Root(Right(FlipColors(t))) == -1 && Right(FlipColors(t)) == Empty && nodes == nodes@pre && emp) ||
 (0 <= Root(Right(FlipColors(t))) && 0 <= Color(Right(FlipColors(t))) && Color(Right(FlipColors(t))) <= 1 &&
  -2147483648 <= Value(Right(FlipColors(t))) && Value(Right(FlipColors(t))) <= 2147483647 && Root(Right(FlipColors(t))) <= 2147483647 &&
  Readable(Left(Right(FlipColors(t))),Root(Left(Right(FlipColors(t))))) &&
  store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, val),int,Value(Right(FlipColors(t)))) *
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, red),int,Color(Right(FlipColors(t)))) *
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, left),int,Root(Left(Right(FlipColors(t))))) *
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, right),int,Root(Right(Right(FlipColors(t))))) * HeapTree(nodes,Left(Right(FlipColors(t)))) * HeapTree(nodes,Right(Right(FlipColors(t))))) */
    if (h >= 0 && nodes[h].right >= 0 && is_red(nodes, nodes[nodes[h].right].left) /*@ where t = Left(Right(FlipColors(t))) */ ) {

        /*@ 0 <= Root(Right(FlipColors(t))) && Root(Right(FlipColors(t))) <= 2147483647 &&
 -2147483648 <= Value(Right(FlipColors(t))) && Value(Right(FlipColors(t))) <= 2147483647 && 0 <= Color(Right(FlipColors(t))) && Color(Right(FlipColors(t))) <= 1 &&
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, val),int,Value(Right(FlipColors(t)))) *
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, red),int,Color(Right(FlipColors(t)))) *
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, left),int,Root(Left(Right(FlipColors(t))))) *
 store(field_addr(nodes + (Root(Right(FlipColors(t))))*sizeof(RBNode), RBNode, right),int,Root(Right(Right(FlipColors(t))))) * HeapTree(nodes,Left(Right(FlipColors(t)))) * HeapTree(nodes,Right(Right(FlipColors(t))))
 which implies HeapTree(nodes,Right(FlipColors(t))) */
        nodes[h].right = rotate_right_rb(nodes, nodes[h].right) /*@ where t = Right(FlipColors(t)) */ ;
        /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(WithRight(FlipColors(t),RotateRight(Right(FlipColors(t))))) && HeapTree(nodes,WithRight(FlipColors(t),RotateRight(Right(FlipColors(t))))) */

        h = rotate_left_rb(nodes, h) ;

        flip_colors_rb(nodes, h) ;
    }
    return h;
}

static int move_red_right(RBNode *nodes, int h)

/*@ With t Require 0 <= h && h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(MoveRedRight(t)) && HeapTree(nodes,MoveRedRight(t)) */

{
    flip_colors_rb(nodes, h) ;
    /*@ 0 <= Root(FlipColors(t)) && HeapTree(nodes,FlipColors(t)) which implies
 0 <= Root(FlipColors(t)) && Root(FlipColors(t)) <= 2147483647 &&
 -2147483648 <= Value(FlipColors(t)) && Value(FlipColors(t)) <= 2147483647 &&
 0 <= Color(FlipColors(t)) && Color(FlipColors(t)) <= 1 &&
 Readable(Left(FlipColors(t)),Root(Left(FlipColors(t)))) && Readable(Right(FlipColors(t)),Root(Right(FlipColors(t)))) &&
 1 <= Count(FlipColors(t)) && 0 <= Count(Left(FlipColors(t))) && 0 <= Count(Right(FlipColors(t))) &&
 Count(FlipColors(t)) == 1+Count(Left(FlipColors(t)))+Count(Right(FlipColors(t))) &&
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, val),int,Value(FlipColors(t))) *
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, red),int,Color(FlipColors(t))) *
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(FlipColors(t)))) *
 store(field_addr(nodes + (Root(FlipColors(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(FlipColors(t)))) * HeapTree(nodes,Left(FlipColors(t))) * HeapTree(nodes,Right(FlipColors(t))) */

    if (h >= 0 && is_red(nodes, left_of(nodes, nodes[h].left) /*@ where t = Left(FlipColors(t)) */ ) /*@ where t = Left(FlipColors(t)) */ ) {

        /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(FlipColors(t)) && HeapTree(nodes,FlipColors(t)) */
        h = rotate_right_rb(nodes, h) ;

        flip_colors_rb(nodes, h) ;
    }
    return h;
}

static int min_node(RBNode *nodes, int h)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(MinNode(t)) && HeapTree(nodes,t) */

{
    int cur = h;

    /*@ Inv Assert nodes == nodes@pre && exists focus,
      cur == Root(focus) && MinNode(focus) == MinNode(t) &&
      TreeFrame(nodes,t,focus) *
      ((focus == Empty && cur == -1 && emp) ||
       (0 <= cur && cur <= 2147483647 &&
        -2147483648 <= Value(focus) && Value(focus) <= 2147483647 && 0 <= Color(focus) && Color(focus) <= 1 &&
        store(field_addr(nodes + (cur)*sizeof(RBNode), RBNode, val),int,Value(focus)) *
 store(field_addr(nodes + (cur)*sizeof(RBNode), RBNode, red),int,Color(focus)) *
 store(field_addr(nodes + (cur)*sizeof(RBNode), RBNode, left),int,Root(Left(focus))) *
 store(field_addr(nodes + (cur)*sizeof(RBNode), RBNode, right),int,Root(Right(focus))) * HeapTree(nodes,Left(focus)) * HeapTree(nodes,Right(focus)))) */
    while (cur >= 0 && nodes[cur].left >= 0) {

        cur = nodes[cur].left;

    }

    return cur;
}

static int delete_min_node(RBNode *nodes, int h)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(DeleteMinCore(t)) && 0 <= Count(DeleteMinCore(t)) && Count(DeleteMinCore(t)) <= Count(t) &&
 HeapTree(nodes,DeleteMinCore(t)) * Retired(nodes,Count(t)-Count(DeleteMinCore(t))) */

{
        if (h < 0) return -1;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    if (nodes[h].left < 0) return -1;
    if (!is_red(nodes, nodes[h].left) /*@ where t = Left(t) */  && !is_red(nodes, left_of(nodes, nodes[h].left) /*@ where t = Left(t) */ ) /*@ where t = Left(t) */ ) {

        /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(t) && HeapTree(nodes,t) */
        h = move_red_left(nodes, h) ;
    }

    /*@ Assert nodes == nodes@pre && 0 <= h && h == Root(MinShift(t)) && HeapTree(nodes,MinShift(t)) */
    /*@ 0 <= Root(MinShift(t)) && HeapTree(nodes,MinShift(t)) which implies
 0 <= Root(MinShift(t)) && Root(MinShift(t)) <= 2147483647 &&
 -2147483648 <= Value(MinShift(t)) && Value(MinShift(t)) <= 2147483647 &&
 0 <= Color(MinShift(t)) && Color(MinShift(t)) <= 1 &&
 Readable(Left(MinShift(t)),Root(Left(MinShift(t)))) && Readable(Right(MinShift(t)),Root(Right(MinShift(t)))) &&
 1 <= Count(MinShift(t)) && 0 <= Count(Left(MinShift(t))) && 0 <= Count(Right(MinShift(t))) &&
 Count(MinShift(t)) == 1+Count(Left(MinShift(t)))+Count(Right(MinShift(t))) &&
 store(field_addr(nodes + (Root(MinShift(t)))*sizeof(RBNode), RBNode, val),int,Value(MinShift(t))) *
 store(field_addr(nodes + (Root(MinShift(t)))*sizeof(RBNode), RBNode, red),int,Color(MinShift(t))) *
 store(field_addr(nodes + (Root(MinShift(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(MinShift(t)))) *
 store(field_addr(nodes + (Root(MinShift(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(MinShift(t)))) * HeapTree(nodes,Left(MinShift(t))) * HeapTree(nodes,Right(MinShift(t))) */
    nodes[h].left = delete_min_node(nodes, nodes[h].left) /*@ where t = Left(MinShift(t)) */ ;

    /*@ Assert nodes == nodes@pre && exists u,
      h == Root(u) && DeleteMinCore(t) == Fixup(u) && Count(u) == Count(DeleteMinCore(t)) &&
      HeapTree(nodes,u) * Retired(nodes,Count(t)-Count(u)) */
    return fixup_rb(nodes, h) ;
}

static int llrbt_delete_node(RBNode *nodes, int h, int val)

/*@ With t Require h == Root(t) && HeapTree(nodes,t)
 Ensure __return == Root(DeleteCore(t,val)) && 0 <= Count(DeleteCore(t,val)) && Count(DeleteCore(t,val)) <= Count(t) &&
 HeapTree(nodes,DeleteCore(t,val)) * Retired(nodes,Count(t)-Count(DeleteCore(t,val))) */

{
        if (h < 0) return -1;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    if (val < nodes[h].val) {
        if (nodes[h].left >= 0 && !is_red(nodes, nodes[h].left) /*@ where t = Left(t) */  && !is_red(nodes, left_of(nodes, nodes[h].left) /*@ where t = Left(t) */ ) /*@ where t = Left(t) */ ) {

            /*@ Assert nodes == nodes@pre && val == val@pre && val == val@pre && 0 <= h && h == Root(t) && HeapTree(nodes,t) */
            h = move_red_left(nodes, h) ;
        }

        /*@ Assert nodes == nodes@pre && val == val@pre && val == val@pre && 0 <= h && h == Root(ShiftLeft(t)) && HeapTree(nodes,ShiftLeft(t)) */
        /*@ 0 <= Root(ShiftLeft(t)) && HeapTree(nodes,ShiftLeft(t)) which implies
 0 <= Root(ShiftLeft(t)) && Root(ShiftLeft(t)) <= 2147483647 &&
 -2147483648 <= Value(ShiftLeft(t)) && Value(ShiftLeft(t)) <= 2147483647 &&
 0 <= Color(ShiftLeft(t)) && Color(ShiftLeft(t)) <= 1 &&
 Readable(Left(ShiftLeft(t)),Root(Left(ShiftLeft(t)))) && Readable(Right(ShiftLeft(t)),Root(Right(ShiftLeft(t)))) &&
 1 <= Count(ShiftLeft(t)) && 0 <= Count(Left(ShiftLeft(t))) && 0 <= Count(Right(ShiftLeft(t))) &&
 Count(ShiftLeft(t)) == 1+Count(Left(ShiftLeft(t)))+Count(Right(ShiftLeft(t))) &&
 store(field_addr(nodes + (Root(ShiftLeft(t)))*sizeof(RBNode), RBNode, val),int,Value(ShiftLeft(t))) *
 store(field_addr(nodes + (Root(ShiftLeft(t)))*sizeof(RBNode), RBNode, red),int,Color(ShiftLeft(t))) *
 store(field_addr(nodes + (Root(ShiftLeft(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(ShiftLeft(t)))) *
 store(field_addr(nodes + (Root(ShiftLeft(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(ShiftLeft(t)))) * HeapTree(nodes,Left(ShiftLeft(t))) * HeapTree(nodes,Right(ShiftLeft(t))) */
        nodes[h].left = llrbt_delete_node(nodes, nodes[h].left, val) /*@ where t = Left(ShiftLeft(t)) */ ;
    } else {
        if (is_red(nodes, nodes[h].left) /*@ where t = Left(t) */ ) {

            /*@ Assert nodes == nodes@pre && val == val@pre && val == val@pre && 0 <= h && h == Root(t) && HeapTree(nodes,t) */
            h = rotate_right_rb(nodes, h) ;
        }

        /*@ Assert nodes == nodes@pre && val == val@pre && val == val@pre && 0 <= h && h == Root(TurnRight(t)) && HeapTree(nodes,TurnRight(t)) */
        /*@ 0 <= Root(TurnRight(t)) && HeapTree(nodes,TurnRight(t)) which implies
 0 <= Root(TurnRight(t)) && Root(TurnRight(t)) <= 2147483647 &&
 -2147483648 <= Value(TurnRight(t)) && Value(TurnRight(t)) <= 2147483647 &&
 0 <= Color(TurnRight(t)) && Color(TurnRight(t)) <= 1 &&
 Readable(Left(TurnRight(t)),Root(Left(TurnRight(t)))) && Readable(Right(TurnRight(t)),Root(Right(TurnRight(t)))) &&
 1 <= Count(TurnRight(t)) && 0 <= Count(Left(TurnRight(t))) && 0 <= Count(Right(TurnRight(t))) &&
 Count(TurnRight(t)) == 1+Count(Left(TurnRight(t)))+Count(Right(TurnRight(t))) &&
 store(field_addr(nodes + (Root(TurnRight(t)))*sizeof(RBNode), RBNode, val),int,Value(TurnRight(t))) *
 store(field_addr(nodes + (Root(TurnRight(t)))*sizeof(RBNode), RBNode, red),int,Color(TurnRight(t))) *
 store(field_addr(nodes + (Root(TurnRight(t)))*sizeof(RBNode), RBNode, left),int,Root(Left(TurnRight(t)))) *
 store(field_addr(nodes + (Root(TurnRight(t)))*sizeof(RBNode), RBNode, right),int,Root(Right(TurnRight(t)))) * HeapTree(nodes,Left(TurnRight(t))) * HeapTree(nodes,Right(TurnRight(t))) */
        if (val == nodes[h].val && nodes[h].right < 0) {
            return -1;
        }
        if (nodes[h].right >= 0 && !is_red(nodes, nodes[h].right) /*@ where t = Right(TurnRight(t)) */  && !is_red(nodes, left_of(nodes, nodes[h].right) /*@ where t = Right(TurnRight(t)) */ ) /*@ where t = Right(TurnRight(t)) */ ) {

            /*@ Assert nodes == nodes@pre && val == val@pre && val == val@pre && 0 <= h && h == Root(TurnRight(t)) && HeapTree(nodes,TurnRight(t)) */
            h = move_red_right(nodes, h) ;
        }

        /*@ Assert nodes == nodes@pre && val == val@pre && val == val@pre && 0 <= h && h == Root(ShiftRight(TurnRight(t))) && HeapTree(nodes,ShiftRight(TurnRight(t))) */
        /*@ 0 <= Root(ShiftRight(TurnRight(t))) && HeapTree(nodes,ShiftRight(TurnRight(t))) which implies
 0 <= Root(ShiftRight(TurnRight(t))) && Root(ShiftRight(TurnRight(t))) <= 2147483647 &&
 -2147483648 <= Value(ShiftRight(TurnRight(t))) && Value(ShiftRight(TurnRight(t))) <= 2147483647 &&
 0 <= Color(ShiftRight(TurnRight(t))) && Color(ShiftRight(TurnRight(t))) <= 1 &&
 Readable(Left(ShiftRight(TurnRight(t))),Root(Left(ShiftRight(TurnRight(t))))) && Readable(Right(ShiftRight(TurnRight(t))),Root(Right(ShiftRight(TurnRight(t))))) &&
 1 <= Count(ShiftRight(TurnRight(t))) && 0 <= Count(Left(ShiftRight(TurnRight(t)))) && 0 <= Count(Right(ShiftRight(TurnRight(t)))) &&
 Count(ShiftRight(TurnRight(t))) == 1+Count(Left(ShiftRight(TurnRight(t))))+Count(Right(ShiftRight(TurnRight(t)))) &&
 store(field_addr(nodes + (Root(ShiftRight(TurnRight(t))))*sizeof(RBNode), RBNode, val),int,Value(ShiftRight(TurnRight(t)))) *
 store(field_addr(nodes + (Root(ShiftRight(TurnRight(t))))*sizeof(RBNode), RBNode, red),int,Color(ShiftRight(TurnRight(t)))) *
 store(field_addr(nodes + (Root(ShiftRight(TurnRight(t))))*sizeof(RBNode), RBNode, left),int,Root(Left(ShiftRight(TurnRight(t))))) *
 store(field_addr(nodes + (Root(ShiftRight(TurnRight(t))))*sizeof(RBNode), RBNode, right),int,Root(Right(ShiftRight(TurnRight(t))))) * HeapTree(nodes,Left(ShiftRight(TurnRight(t)))) * HeapTree(nodes,Right(ShiftRight(TurnRight(t)))) */
        if (val == nodes[h].val) {

            int x = min_node(nodes, nodes[h].right) /*@ where t = Right(ShiftRight(TurnRight(t))) */ ;

            if (x >= 0) {
                /*@ x == Root(MinNode(Right(ShiftRight(TurnRight(t))))) && 0 <= x && HeapTree(nodes,Right(ShiftRight(TurnRight(t)))) which implies
                  x == Root(MinNode(Right(ShiftRight(TurnRight(t))))) && store(field_addr(nodes + (x)*sizeof(RBNode), RBNode, val),int,Value(MinNode(Right(ShiftRight(TurnRight(t)))))) * MinValueRest(nodes,Right(ShiftRight(TurnRight(t)))) */
                nodes[h].val = nodes[x].val;

                /*@ x == Root(MinNode(Right(ShiftRight(TurnRight(t))))) && store(field_addr(nodes + (x)*sizeof(RBNode), RBNode, val),int,Value(MinNode(Right(ShiftRight(TurnRight(t)))))) * MinValueRest(nodes,Right(ShiftRight(TurnRight(t))))
                  which implies x == Root(MinNode(Right(ShiftRight(TurnRight(t))))) && HeapTree(nodes,Right(ShiftRight(TurnRight(t)))) */
                nodes[h].right = delete_min_node(nodes, nodes[h].right) /*@ where t = Right(ShiftRight(TurnRight(t))) */ ;
            }
        } else {

            nodes[h].right = llrbt_delete_node(nodes, nodes[h].right, val) /*@ where t = Right(ShiftRight(TurnRight(t))) */ ;
        }
    }

    /*@ Assert exists u, nodes == nodes@pre && val == val@pre && val == val@pre &&
      h == Root(u) && DeleteCore(t,val) == Fixup(u) && Count(u) == Count(DeleteCore(t,val)) &&
      HeapTree(nodes,u) * Retired(nodes,Count(t)-Count(u)) */
    return fixup_rb(nodes, h) ;
}

static void preorder_rb_pairs(RBNode *nodes, int root, int *out, int *len)

/*@ With t old start cap
 Require root == Root(t) && 0 <= start && start+2*Count(t) <= cap && cap <= 2147483647 &&
 Zlength(old) == cap && HeapTree(nodes,t) * IntArray::full(out,cap,old) * store(len,int,start)
 Ensure Zlength(Written(old,start,Preorder(t))) == cap && HeapTree(nodes,t) * IntArray::full(out,cap,Written(old,start,Preorder(t))) *
 store(len,int,start+2*Count(t)) */

{
        if (root < 0) return;
    /*@ 0 <= Root(t) && HeapTree(nodes,t) which implies
 0 <= Root(t) && Root(t) <= 2147483647 &&
 -2147483648 <= Value(t) && Value(t) <= 2147483647 &&
 0 <= Color(t) && Color(t) <= 1 &&
 Readable(Left(t),Root(Left(t))) && Readable(Right(t),Root(Right(t))) &&
 1 <= Count(t) && 0 <= Count(Left(t)) && 0 <= Count(Right(t)) &&
 Count(t) == 1+Count(Left(t))+Count(Right(t)) &&
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, val),int,Value(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, red),int,Color(t)) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, left),int,Root(Left(t))) *
 store(field_addr(nodes + (Root(t))*sizeof(RBNode), RBNode, right),int,Root(Right(t))) * HeapTree(nodes,Left(t)) * HeapTree(nodes,Right(t)) */

    out[*len] = nodes[root].val;
    *len = *len + 1;

    out[*len] = nodes[root].red;
    *len = *len + 1;

    preorder_rb_pairs(nodes, nodes[root].left, out, len) /*@ where t = Left(t), cap = cap */ ;

    preorder_rb_pairs(nodes, nodes[root].right, out, len) /*@ where t = Right(t), cap = cap */ ;
}

int algoveri_llrbt_delete(int val, int *a, int n, int *out, RBNode *nodes, int *used)
/*@ With keys old Require 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) * store(used,int,0) * Pool(nodes,0,n+1)
 Ensure __return == 2*Count(DeleteFinal(keys,val)) && LLRBT(DeleteFinal(keys,val)) && Color(DeleteFinal(keys,val)) == 0 &&
 DeleteResult(Build(keys),DeleteFinal(keys,val),val) && IntArray::full(a,n,keys) *
 IntArray::full(out,2*(n+1),Written(old,0,Preorder(DeleteFinal(keys,val)))) * store(used,int,Count(Build(keys))) *
 HeapTree(nodes,DeleteFinal(keys,val)) * Retired(nodes,Count(Build(keys))-Count(DeleteFinal(keys,val))) * Pool(nodes,Count(Build(keys)),n+1) */
{
    int root = -1;

    /*@ Inv Assert val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre && val == val@pre && 0 <= i && i <= n && 0 <= n && n <= 1073741822 &&
      Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
      root == Root(Build(sublist(0,i,keys))) &&
      0 <= Count(Build(sublist(0,i,keys))) && Count(Build(sublist(0,i,keys))) <= i &&
      IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
      store(used,int,Count(Build(sublist(0,i,keys)))) *
      HeapTree(nodes,Build(sublist(0,i,keys))) * Pool(nodes,Count(Build(sublist(0,i,keys))),n+1) */
    for (int i = 0; i < n; i++) {
        root = llrbt_insert_node(nodes, root, a[i], used) /*@ where t = Build(sublist(0,i,keys)), fresh = Count(Build(sublist(0,i,keys))), cap = n+1 */ ;
        /*@ Assert
          val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 
          0 <= i && i < n && root == Root(BuildInsert(keys,i)) &&
          0 <= Count(BuildInsert(keys,i)) && Count(BuildInsert(keys,i)) <= i+1 &&
          IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
          store(used,int,Count(BuildInsert(keys,i))) * HeapTree(nodes,BuildInsert(keys,i)) * Pool(nodes,Count(BuildInsert(keys,i)),n+1) */

        if (root >= 0) /*@ 0 <= Root(BuildInsert(keys,i)) && HeapTree(nodes,BuildInsert(keys,i)) which implies
 0 <= Root(BuildInsert(keys,i)) && Root(BuildInsert(keys,i)) <= 2147483647 &&
 -2147483648 <= Value(BuildInsert(keys,i)) && Value(BuildInsert(keys,i)) <= 2147483647 &&
 0 <= Color(BuildInsert(keys,i)) && Color(BuildInsert(keys,i)) <= 1 &&
 Readable(Left(BuildInsert(keys,i)),Root(Left(BuildInsert(keys,i)))) && Readable(Right(BuildInsert(keys,i)),Root(Right(BuildInsert(keys,i)))) &&
 1 <= Count(BuildInsert(keys,i)) && 0 <= Count(Left(BuildInsert(keys,i))) && 0 <= Count(Right(BuildInsert(keys,i))) &&
 Count(BuildInsert(keys,i)) == 1+Count(Left(BuildInsert(keys,i)))+Count(Right(BuildInsert(keys,i))) &&
 store(field_addr(nodes + (Root(BuildInsert(keys,i)))*sizeof(RBNode), RBNode, val),int,Value(BuildInsert(keys,i))) *
 store(field_addr(nodes + (Root(BuildInsert(keys,i)))*sizeof(RBNode), RBNode, red),int,Color(BuildInsert(keys,i))) *
 store(field_addr(nodes + (Root(BuildInsert(keys,i)))*sizeof(RBNode), RBNode, left),int,Root(Left(BuildInsert(keys,i)))) *
 store(field_addr(nodes + (Root(BuildInsert(keys,i)))*sizeof(RBNode), RBNode, right),int,Root(Right(BuildInsert(keys,i)))) * HeapTree(nodes,Left(BuildInsert(keys,i))) * HeapTree(nodes,Right(BuildInsert(keys,i))) */
            nodes[root].red = 0;
    }

    /*@ Assert val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && val == val@pre && root == Root(Build(keys)) &&
      0 <= Count(Build(keys)) && Count(Build(keys)) <= n &&
      IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
      store(used,int,Count(Build(keys))) * HeapTree(nodes,Build(keys)) * Pool(nodes,Count(Build(keys)),n+1) */
    if (root >= 0) {
        /*@ 0 <= Root(Build(keys)) && HeapTree(nodes,Build(keys)) which implies
 0 <= Root(Build(keys)) && Root(Build(keys)) <= 2147483647 &&
 -2147483648 <= Value(Build(keys)) && Value(Build(keys)) <= 2147483647 &&
 0 <= Color(Build(keys)) && Color(Build(keys)) <= 1 &&
 Readable(Left(Build(keys)),Root(Left(Build(keys)))) && Readable(Right(Build(keys)),Root(Right(Build(keys)))) &&
 1 <= Count(Build(keys)) && 0 <= Count(Left(Build(keys))) && 0 <= Count(Right(Build(keys))) &&
 Count(Build(keys)) == 1+Count(Left(Build(keys)))+Count(Right(Build(keys))) &&
 store(field_addr(nodes + (Root(Build(keys)))*sizeof(RBNode), RBNode, val),int,Value(Build(keys))) *
 store(field_addr(nodes + (Root(Build(keys)))*sizeof(RBNode), RBNode, red),int,Color(Build(keys))) *
 store(field_addr(nodes + (Root(Build(keys)))*sizeof(RBNode), RBNode, left),int,Root(Left(Build(keys)))) *
 store(field_addr(nodes + (Root(Build(keys)))*sizeof(RBNode), RBNode, right),int,Root(Right(Build(keys)))) * HeapTree(nodes,Left(Build(keys))) * HeapTree(nodes,Right(Build(keys))) */

        if (!is_red(nodes, nodes[root].left) /*@ where t = Left(Build(keys)) */  && !is_red(nodes, nodes[root].right) /*@ where t = Right(Build(keys)) */ ) {
            nodes[root].red = 1;
        }

        /*@ Assert val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && val == val@pre && root == Root(ReadyToDelete(Build(keys))) &&
          IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
          store(used,int,Count(Build(keys))) * HeapTree(nodes,ReadyToDelete(Build(keys))) * Pool(nodes,Count(Build(keys)),n+1) */
        root = llrbt_delete_node(nodes, root, val) ;
        if (root >= 0) /*@ 0 <= Root(DeleteCore(ReadyToDelete(Build(keys)),val)) && HeapTree(nodes,DeleteCore(ReadyToDelete(Build(keys)),val)) which implies
 0 <= Root(DeleteCore(ReadyToDelete(Build(keys)),val)) && Root(DeleteCore(ReadyToDelete(Build(keys)),val)) <= 2147483647 &&
 -2147483648 <= Value(DeleteCore(ReadyToDelete(Build(keys)),val)) && Value(DeleteCore(ReadyToDelete(Build(keys)),val)) <= 2147483647 &&
 0 <= Color(DeleteCore(ReadyToDelete(Build(keys)),val)) && Color(DeleteCore(ReadyToDelete(Build(keys)),val)) <= 1 &&
 Readable(Left(DeleteCore(ReadyToDelete(Build(keys)),val)),Root(Left(DeleteCore(ReadyToDelete(Build(keys)),val)))) && Readable(Right(DeleteCore(ReadyToDelete(Build(keys)),val)),Root(Right(DeleteCore(ReadyToDelete(Build(keys)),val)))) &&
 1 <= Count(DeleteCore(ReadyToDelete(Build(keys)),val)) && 0 <= Count(Left(DeleteCore(ReadyToDelete(Build(keys)),val))) && 0 <= Count(Right(DeleteCore(ReadyToDelete(Build(keys)),val))) &&
 Count(DeleteCore(ReadyToDelete(Build(keys)),val)) == 1+Count(Left(DeleteCore(ReadyToDelete(Build(keys)),val)))+Count(Right(DeleteCore(ReadyToDelete(Build(keys)),val))) &&
 store(field_addr(nodes + (Root(DeleteCore(ReadyToDelete(Build(keys)),val)))*sizeof(RBNode), RBNode, val),int,Value(DeleteCore(ReadyToDelete(Build(keys)),val))) *
 store(field_addr(nodes + (Root(DeleteCore(ReadyToDelete(Build(keys)),val)))*sizeof(RBNode), RBNode, red),int,Color(DeleteCore(ReadyToDelete(Build(keys)),val))) *
 store(field_addr(nodes + (Root(DeleteCore(ReadyToDelete(Build(keys)),val)))*sizeof(RBNode), RBNode, left),int,Root(Left(DeleteCore(ReadyToDelete(Build(keys)),val)))) *
 store(field_addr(nodes + (Root(DeleteCore(ReadyToDelete(Build(keys)),val)))*sizeof(RBNode), RBNode, right),int,Root(Right(DeleteCore(ReadyToDelete(Build(keys)),val)))) * HeapTree(nodes,Left(DeleteCore(ReadyToDelete(Build(keys)),val))) * HeapTree(nodes,Right(DeleteCore(ReadyToDelete(Build(keys)),val))) */
            nodes[root].red = 0;
    }

    /*@ Assert val == val@pre && a == a@pre && n == n@pre && out == out@pre && nodes == nodes@pre && used == used@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && val == val@pre && root == Root(DeleteFinal(keys,val)) &&
      0 <= Count(DeleteFinal(keys,val)) && Count(DeleteFinal(keys,val)) <= n &&
      LLRBT(DeleteFinal(keys,val)) && Color(DeleteFinal(keys,val)) == 0 &&
      DeleteResult(Build(keys),DeleteFinal(keys,val),val) &&
      IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) *
      store(used,int,Count(Build(keys))) * HeapTree(nodes,DeleteFinal(keys,val)) *
      Retired(nodes,Count(Build(keys))-Count(DeleteFinal(keys,val))) * Pool(nodes,Count(Build(keys)),n+1) */
    int len = 0;
    preorder_rb_pairs(nodes, root, out, &len) /*@ where t = DeleteFinal(keys,val), cap = 2*(n+1) */ ;
    return len;
}
