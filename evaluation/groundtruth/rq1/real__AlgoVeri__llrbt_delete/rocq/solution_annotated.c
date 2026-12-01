typedef struct RBNode {
    int val;
    int red;
    int left;
    int right;
} RBNode;

/*@ Extern Coq (Tree :: *) */
/*@ Extern Coq (Empty : Tree) (Node : Z -> Z -> Z -> Tree -> Tree -> Tree)
 (Root : Tree -> Z) (Key : Tree -> Z) (Color : Tree -> Z) (Count : Tree -> Z)
 (Present : Tree -> Prop) (Left : Tree -> Tree) (Right : Tree -> Tree)
 (RotateLeft : Tree -> Tree) (RotateRight : Tree -> Tree) (FlipColors : Tree -> Tree)
 (First : Tree -> Tree) (Second : Tree -> Tree) (Fixup : Tree -> Tree)
 (Prepared : Tree -> Z -> Z -> Tree) (Insert : Tree -> Z -> Z -> Tree)
 (Advance : Tree -> Z -> Z -> Z) (RedFlag : Tree -> Z -> Prop)
 (Built : list Z -> Z -> Tree) (Build : list Z -> Tree) (Final : list Z -> Z -> Tree)
 (Preorder : Tree -> list Z) (Written : list Z -> Z -> list Z -> list Z)
 (LLRBT : Tree -> Prop) (InsertResult : Tree -> Tree -> Z -> Prop)
 (HeapTree : Z -> Tree -> Assertion) (Opened : Z -> Tree -> Assertion) (Pool : Z -> Z -> Z -> Assertion) */
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.heap_lemmas */

/*@ Extern Coq (LeftPath :: *) */
/*@ Extern Coq (Top : LeftPath) (Step : Z -> Z -> Z -> Tree -> LeftPath -> LeftPath)
 (Plug : LeftPath -> Tree -> Tree) (HeapContext : Z -> LeftPath -> Z -> Assertion)
 (CursorRoot : Tree -> Z -> Prop) (CursorTag : Tree -> Assertion) (RootRemainder : Z -> Tree -> Assertion) (Retired : Z -> Z -> Assertion)
 (MoveRedLeft : Tree -> Tree) (MoveRedRight : Tree -> Tree) (MinNode : Tree -> Tree)
 (WithRight : Tree -> Tree -> Tree) (WithLeft : Tree -> Tree -> Tree) (WithValue : Tree -> Z -> Tree)
 (ShiftLeft : Tree -> Tree) (TurnRight : Tree -> Tree) (RightCurrent : Tree -> Tree)
 (ReadyToDelete : Tree -> Tree) (MinShift : Tree -> Tree)
 (DeleteAt : Tree -> Z -> Z -> Tree) (DeleteMinAt : Tree -> Z -> Tree)
 (MinPrepared : Tree -> Z -> Tree) (DeletePrepared : Tree -> Z -> Z -> Tree)
 (DeleteContinues : Tree -> Z -> Prop) (DeleteFinal : list Z -> Z -> Tree) (DeleteResult : Tree -> Tree -> Z -> Prop) */

static int new_rb_node(RBNode *nodes, int *used, int val, int red)
/*@ With fresh limit Require 0 <= fresh && fresh < limit && limit <= 2147483647 && 0 <= red && red <= 1 &&
 store(used,int,fresh) * Pool(nodes,fresh,limit)
 Ensure __return == fresh && store(used,int,fresh+1) * HeapTree(nodes,Node(fresh,val,red,Empty,Empty)) * Pool(nodes,fresh+1,limit) */
{
    int idx = *used;

/*@ Assert nodes == nodes@pre && used == used@pre && val == val@pre && red == red@pre && idx == fresh && 0 <= fresh && fresh < limit && limit <= 2147483647 && 0 <= red && red <= 1 && store(used,int,fresh) * undef_data_at(&((nodes+idx)->val),int) * undef_data_at(&((nodes+idx)->red),int) * undef_data_at(&((nodes+idx)->left),int) * undef_data_at(&((nodes+idx)->right),int) * Pool(nodes,fresh+1,limit) */
    nodes[idx].val = val;
    nodes[idx].red = red;
    nodes[idx].left = -1;
    nodes[idx].right = -1;
    *used = idx + 1;
    return idx;
}

static int is_red(RBNode *nodes, int idx)
/*@ With (tree : Tree) Require idx == Root(tree) && HeapTree(nodes,tree)
 Ensure RedFlag(tree,__return) && HeapTree(nodes,tree) */
{
    if (idx < 0) return 0;

/*@ Assert nodes == nodes@pre && idx == idx@pre && idx == Root(tree) && Present(tree) && 0 <= idx && idx <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+idx)->val),int,Key(tree)) * store(&((nodes+idx)->red),int,Color(tree)) * store(&((nodes+idx)->left),int,Root(Left(tree))) * store(&((nodes+idx)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    return nodes[idx].red != 0;
}

static int left_of(RBNode *nodes, int idx)
/*@ With (tree : Tree) Require idx == Root(tree) && HeapTree(nodes,tree) Ensure __return == Root(Left(tree)) && HeapTree(nodes,Left(tree)) * RootRemainder(nodes,tree) */
{
    if (idx < 0) return -1;

/*@ Assert nodes == nodes@pre && idx == idx@pre && idx == Root(tree) && Present(tree) && 0 <= idx && idx <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+idx)->val),int,Key(tree)) * store(&((nodes+idx)->red),int,Color(tree)) * store(&((nodes+idx)->left),int,Root(Left(tree))) * store(&((nodes+idx)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    return nodes[idx].left;
}

static int rotate_left_rb(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && HeapTree(nodes,tree)
 Ensure __return == Root(RotateLeft(tree)) && HeapTree(nodes,RotateLeft(tree)) */
{
    if (h < 0) return h;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    int x = nodes[h].right;
    if (x < 0) return h;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && x == Root(Right(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && 0 <= x && x <= 2147483647 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * store(&((nodes+x)->val),int,Key(Right(tree))) * store(&((nodes+x)->red),int,Color(Right(tree))) * store(&((nodes+x)->left),int,Root(Left(Right(tree)))) * store(&((nodes+x)->right),int,Root(Right(Right(tree)))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Left(Right(tree))) * HeapTree(nodes,Right(Right(tree))) */
    nodes[h].right = nodes[x].left;
    nodes[x].left = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static int rotate_right_rb(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && HeapTree(nodes,tree)
 Ensure __return == Root(RotateRight(tree)) && HeapTree(nodes,RotateRight(tree)) */
{
    if (h < 0) return h;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    int x = nodes[h].left;
    if (x < 0) return h;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && x == Root(Left(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && 0 <= x && x <= 2147483647 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * store(&((nodes+x)->val),int,Key(Left(tree))) * store(&((nodes+x)->red),int,Color(Left(tree))) * store(&((nodes+x)->left),int,Root(Left(Left(tree)))) * store(&((nodes+x)->right),int,Root(Right(Left(tree)))) * HeapTree(nodes,Right(tree)) * HeapTree(nodes,Left(Left(tree))) * HeapTree(nodes,Right(Left(tree))) */
    nodes[h].left = nodes[x].right;
    nodes[x].right = h;
    nodes[x].red = nodes[h].red;
    nodes[h].red = 1;
    return x;
}

static void flip_colors_rb(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && HeapTree(nodes,tree)
 Ensure HeapTree(nodes,FlipColors(tree)) */
{
    if (h < 0) return;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    if (nodes[h].left < 0) return;
    if (nodes[h].right < 0) return;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && 0 <= h && h <= 2147483647 && 0 <= Root(Left(tree)) && Root(Left(tree)) <= 2147483647 && Root(Right(tree)) <= 2147483647 && 0 <= Root(Right(tree)) && 0 <= Color(tree) && Color(tree) <= 1 && 0 <= Color(Left(tree)) && Color(Left(tree)) <= 1 && 0 <= Color(Right(tree)) && Color(Right(tree)) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * store(&((nodes+Root(Left(tree)))->val),int,Key(Left(tree))) * store(&((nodes+Root(Left(tree)))->red),int,Color(Left(tree))) * store(&((nodes+Root(Left(tree)))->left),int,Root(Left(Left(tree)))) * store(&((nodes+Root(Left(tree)))->right),int,Root(Right(Left(tree)))) * store(&((nodes+Root(Right(tree)))->val),int,Key(Right(tree))) * store(&((nodes+Root(Right(tree)))->red),int,Color(Right(tree))) * store(&((nodes+Root(Right(tree)))->left),int,Root(Left(Right(tree)))) * store(&((nodes+Root(Right(tree)))->right),int,Root(Right(Right(tree)))) * HeapTree(nodes,Left(Left(tree))) * HeapTree(nodes,Right(Left(tree))) * HeapTree(nodes,Left(Right(tree))) * HeapTree(nodes,Right(Right(tree))) */
    nodes[h].red = 1 - nodes[h].red;
    nodes[nodes[h].left].red = 1 - nodes[nodes[h].left].red;
    nodes[nodes[h].right].red = 1 - nodes[nodes[h].right].red;
}

static int fixup_rb(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && HeapTree(nodes,tree)
 Ensure __return == Root(Fixup(tree)) && HeapTree(nodes,Fixup(tree)) */
{
    if (h < 0) return h;

/*@ Assert nodes == nodes@pre && h == Root(tree) && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    if (is_red(nodes, nodes[h].right) /*@ where tree=Right(tree) */ && !is_red(nodes, nodes[h].left) /*@ where tree=Left(tree) */) {

/*@ Assert nodes == nodes@pre && h == Root(tree) && Present(tree) && 0 <= h && h <= 2147483647 && First(tree) == RotateLeft(tree) && HeapTree(nodes,tree) */
        h = rotate_left_rb(nodes, h) /*@ where tree=tree */;
    }

/*@ Assert nodes == nodes@pre && h == Root(First(tree)) && Present(First(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(First(tree)) && Color(First(tree)) <= 1 && store(&((nodes+h)->val),int,Key(First(tree))) * store(&((nodes+h)->red),int,Color(First(tree))) * store(&((nodes+h)->left),int,Root(Left(First(tree)))) * store(&((nodes+h)->right),int,Root(Right(First(tree)))) * HeapTree(nodes,Left(First(tree))) * HeapTree(nodes,Right(First(tree))) */
    if (is_red(nodes, nodes[h].left) /*@ where tree=Left(First(tree)) */ && is_red(nodes, left_of(nodes, nodes[h].left) /*@ where tree=Left(First(tree)) */) /*@ where tree=Left(Left(First(tree))) */) {

/*@ Assert nodes == nodes@pre && h == Root(First(tree)) && Present(First(tree)) && 0 <= h && h <= 2147483647 && Second(tree) == RotateRight(First(tree)) && HeapTree(nodes,First(tree)) */
        h = rotate_right_rb(nodes, h) /*@ where tree=First(tree) */;
    }

/*@ Assert nodes == nodes@pre && h == Root(Second(tree)) && Present(Second(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(Second(tree)) && Color(Second(tree)) <= 1 && store(&((nodes+h)->val),int,Key(Second(tree))) * store(&((nodes+h)->red),int,Color(Second(tree))) * store(&((nodes+h)->left),int,Root(Left(Second(tree)))) * store(&((nodes+h)->right),int,Root(Right(Second(tree)))) * HeapTree(nodes,Left(Second(tree))) * HeapTree(nodes,Right(Second(tree))) */
    if (is_red(nodes, nodes[h].left) /*@ where tree=Left(Second(tree)) */ && is_red(nodes, nodes[h].right) /*@ where tree=Right(Second(tree)) */) {

/*@ Assert nodes == nodes@pre && h == Root(Second(tree)) && Present(Second(tree)) && 0 <= h && h <= 2147483647 && Fixup(tree) == FlipColors(Second(tree)) && HeapTree(nodes,Second(tree)) */
        flip_colors_rb(nodes, h) /*@ where tree=Second(tree) */;
    }
    return h;
}

static int llrbt_insert_node(RBNode *nodes, int h, int val, int *used)
/*@ With (tree : Tree) fresh limit Require h == Root(tree) && 0 <= fresh && fresh < limit && limit <= 2147483647 &&
 HeapTree(nodes,tree) * store(used,int,fresh) * Pool(nodes,fresh,limit)
 Ensure __return == Root(Insert(tree,val,fresh)) && fresh <= Advance(tree,val,fresh) && Advance(tree,val,fresh) <= fresh+1 &&
 HeapTree(nodes,Insert(tree,val,fresh)) * store(used,int,Advance(tree,val,fresh)) * Pool(nodes,Advance(tree,val,fresh),limit) */
{
    if (h < 0) return new_rb_node(nodes, used, val, 1);

/*@ Assert nodes == nodes@pre && used == used@pre && h == h@pre && val == val@pre && h == Root(tree) && 0 <= fresh && fresh < limit && limit <= 2147483647 && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) * store(used,int,fresh) * Pool(nodes,fresh,limit) */
    if (val < nodes[h].val) {
        nodes[h].left = llrbt_insert_node(nodes, nodes[h].left, val, used) /*@ where tree=Left(tree), fresh=fresh, limit=limit */;
    } else if (val > nodes[h].val) {
        nodes[h].right = llrbt_insert_node(nodes, nodes[h].right, val, used) /*@ where tree=Right(tree), fresh=fresh, limit=limit */;
    }

/*@ Assert nodes == nodes@pre && used == used@pre && h == h@pre && val == val@pre && h == Root(Prepared(tree,val,fresh)) && 0 <= fresh && fresh < limit && limit <= 2147483647 && fresh <= Advance(tree,val,fresh) && Advance(tree,val,fresh) <= fresh+1 && HeapTree(nodes,Prepared(tree,val,fresh)) * store(used,int,Advance(tree,val,fresh)) * Pool(nodes,Advance(tree,val,fresh),limit) */
    return fixup_rb(nodes, h) /*@ where tree=Prepared(tree,val,fresh) */;
}

static int move_red_left(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && HeapTree(nodes,tree) Ensure __return == Root(MoveRedLeft(tree)) && HeapTree(nodes,MoveRedLeft(tree)) */
{
    flip_colors_rb(nodes, h) /*@ where tree=tree */;

/*@ Assert nodes == nodes@pre && h == Root(FlipColors(tree)) && ((FlipColors(tree) == Empty && h == -1 && emp) || (Present(FlipColors(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(FlipColors(tree)) && Color(FlipColors(tree)) <= 1 && Right(FlipColors(tree)) == Empty && Root(Right(FlipColors(tree))) == -1 && store(&((nodes+h)->val),int,Key(FlipColors(tree))) * store(&((nodes+h)->red),int,Color(FlipColors(tree))) * store(&((nodes+h)->left),int,Root(Left(FlipColors(tree)))) * store(&((nodes+h)->right),int,Root(Right(FlipColors(tree)))) * HeapTree(nodes,Left(FlipColors(tree))) * HeapTree(nodes,Right(FlipColors(tree)))) || (Present(FlipColors(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(FlipColors(tree)) && Color(FlipColors(tree)) <= 1 && Present(Right(FlipColors(tree))) && 0 <= Root(Right(FlipColors(tree))) && Root(Right(FlipColors(tree))) <= 2147483647 && 0 <= Color(Right(FlipColors(tree))) && Color(Right(FlipColors(tree))) <= 1 && store(&((nodes+h)->val),int,Key(FlipColors(tree))) * store(&((nodes+h)->red),int,Color(FlipColors(tree))) * store(&((nodes+h)->left),int,Root(Left(FlipColors(tree)))) * store(&((nodes+h)->right),int,Root(Right(FlipColors(tree)))) * HeapTree(nodes,Left(FlipColors(tree))) * store(&((nodes+Root(Right(FlipColors(tree))))->val),int,Key(Right(FlipColors(tree)))) * store(&((nodes+Root(Right(FlipColors(tree))))->red),int,Color(Right(FlipColors(tree)))) * store(&((nodes+Root(Right(FlipColors(tree))))->left),int,Root(Left(Right(FlipColors(tree))))) * store(&((nodes+Root(Right(FlipColors(tree))))->right),int,Root(Right(Right(FlipColors(tree))))) * HeapTree(nodes,Left(Right(FlipColors(tree)))) * HeapTree(nodes,Right(Right(FlipColors(tree)))))) */
    if (h >= 0 && nodes[h].right >= 0 && is_red(nodes, nodes[nodes[h].right].left) /*@ where tree=Left(Right(FlipColors(tree))) */) {

/*@ Assert nodes == nodes@pre && h == Root(FlipColors(tree)) && Present(FlipColors(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(FlipColors(tree)) && Color(FlipColors(tree)) <= 1 && MoveRedLeft(tree) == FlipColors(RotateLeft(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree)))))) && store(&((nodes+h)->val),int,Key(FlipColors(tree))) * store(&((nodes+h)->red),int,Color(FlipColors(tree))) * store(&((nodes+h)->left),int,Root(Left(FlipColors(tree)))) * store(&((nodes+h)->right),int,Root(Right(FlipColors(tree)))) * HeapTree(nodes,Left(FlipColors(tree))) * HeapTree(nodes,Right(FlipColors(tree))) */
        nodes[h].right = rotate_right_rb(nodes, nodes[h].right) /*@ where tree=Right(FlipColors(tree)) */;

/*@ Assert nodes == nodes@pre && h == Root(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree))))) && MoveRedLeft(tree) == FlipColors(RotateLeft(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree)))))) && Present(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree))))) && HeapTree(nodes,WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree))))) */
        h = rotate_left_rb(nodes, h) /*@ where tree=WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree)))) */;

/*@ Assert nodes == nodes@pre && h == Root(RotateLeft(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree)))))) && MoveRedLeft(tree) == FlipColors(RotateLeft(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree)))))) && HeapTree(nodes,RotateLeft(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree)))))) */
        flip_colors_rb(nodes, h) /*@ where tree=RotateLeft(WithRight(FlipColors(tree),RotateRight(Right(FlipColors(tree))))) */;
    }
    return h;
}

static int move_red_right(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && HeapTree(nodes,tree) Ensure __return == Root(MoveRedRight(tree)) && HeapTree(nodes,MoveRedRight(tree)) */
{
    flip_colors_rb(nodes, h) /*@ where tree=tree */;

/*@ Assert nodes == nodes@pre && h == Root(FlipColors(tree)) && ((FlipColors(tree) == Empty && h == -1 && emp) || (Present(FlipColors(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(FlipColors(tree)) && Color(FlipColors(tree)) <= 1 && store(&((nodes+h)->val),int,Key(FlipColors(tree))) * store(&((nodes+h)->red),int,Color(FlipColors(tree))) * store(&((nodes+h)->left),int,Root(Left(FlipColors(tree)))) * store(&((nodes+h)->right),int,Root(Right(FlipColors(tree)))) * HeapTree(nodes,Left(FlipColors(tree))) * HeapTree(nodes,Right(FlipColors(tree))))) */
    if (h >= 0 && is_red(nodes, left_of(nodes, nodes[h].left) /*@ where tree=Left(FlipColors(tree)) */) /*@ where tree=Left(Left(FlipColors(tree))) */) {

/*@ Assert nodes == nodes@pre && h == Root(FlipColors(tree)) && Present(FlipColors(tree)) && MoveRedRight(tree) == FlipColors(RotateRight(FlipColors(tree))) && HeapTree(nodes,FlipColors(tree)) */
        h = rotate_right_rb(nodes, h) /*@ where tree=FlipColors(tree) */;

/*@ Assert nodes == nodes@pre && h == Root(RotateRight(FlipColors(tree))) && MoveRedRight(tree) == FlipColors(RotateRight(FlipColors(tree))) && HeapTree(nodes,RotateRight(FlipColors(tree))) */
        flip_colors_rb(nodes, h) /*@ where tree=RotateRight(FlipColors(tree)) */;
    }
    return h;
}

static int min_node(RBNode *nodes, int h)
/*@ With (tree : Tree) Require h == Root(tree) && Present(tree) && 0 <= h && h <= 2147483647 && HeapTree(nodes,tree)
 Ensure exists (path : LeftPath), __return == Root(MinNode(tree)) && Plug(path,MinNode(tree)) == tree && Present(MinNode(tree)) && 0 <= __return && __return <= 2147483647 && 0 <= Color(MinNode(tree)) && Color(MinNode(tree)) <= 1 && store(&((nodes+__return)->val),int,Key(MinNode(tree))) * store(&((nodes+__return)->red),int,Color(MinNode(tree))) * store(&((nodes+__return)->left),int,Root(Left(MinNode(tree)))) * store(&((nodes+__return)->right),int,Root(Right(MinNode(tree)))) * HeapTree(nodes,Left(MinNode(tree))) * HeapTree(nodes,Right(MinNode(tree))) * HeapContext(nodes,path,__return) */
{
    int cur = h;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && cur == h && Present(tree) && Present(tree) && 0 <= cur && cur <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && CursorTag(tree) * store(&((nodes+cur)->val),int,Key(tree)) * store(&((nodes+cur)->red),int,Color(tree)) * store(&((nodes+cur)->left),int,Root(Left(tree))) * store(&((nodes+cur)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) * HeapContext(nodes,Top,cur) */

/*@ Assert exists (focus : Tree) (path : LeftPath), nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && CursorRoot(focus,cur) && Plug(path,focus) == tree && MinNode(focus) == MinNode(tree) && Present(focus) && 0 <= cur && cur <= 2147483647 && 0 <= Color(focus) && Color(focus) <= 1 && CursorTag(focus) * store(&((nodes+cur)->val),int,Key(focus)) * store(&((nodes+cur)->red),int,Color(focus)) * store(&((nodes+cur)->left),int,Root(Left(focus))) * store(&((nodes+cur)->right),int,Root(Right(focus))) * HeapTree(nodes,Left(focus)) * HeapTree(nodes,Right(focus)) * HeapContext(nodes,path,cur) */
    /*@ Inv exists (focus : Tree) (path : LeftPath), nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && CursorRoot(focus,cur) && Plug(path,focus) == tree && MinNode(focus) == MinNode(tree) && Present(focus) && 0 <= cur && cur <= 2147483647 && 0 <= Color(focus) && Color(focus) <= 1 && CursorTag(focus) * store(&((nodes+cur)->val),int,Key(focus)) * store(&((nodes+cur)->red),int,Color(focus)) * store(&((nodes+cur)->left),int,Root(Left(focus))) * store(&((nodes+cur)->right),int,Root(Right(focus))) * HeapTree(nodes,Left(focus)) * HeapTree(nodes,Right(focus)) * HeapContext(nodes,path,cur) */
    while (cur >= 0 && nodes[cur].left >= 0) {
        /*@ Given focus path */
        cur = nodes[cur].left;
/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && cur == Root(Left(focus)) && Plug(Step(Root(focus),Key(focus),Color(focus),Right(focus),path),Left(focus)) == tree && MinNode(Left(focus)) == MinNode(tree) && Present(Left(focus)) && 0 <= cur && cur <= 2147483647 && 0 <= Color(Left(focus)) && Color(Left(focus)) <= 1 && CursorTag(Left(focus)) * store(&((nodes+cur)->val),int,Key(Left(focus))) * store(&((nodes+cur)->red),int,Color(Left(focus))) * store(&((nodes+cur)->left),int,Root(Left(Left(focus)))) * store(&((nodes+cur)->right),int,Root(Right(Left(focus)))) * HeapTree(nodes,Left(Left(focus))) * HeapTree(nodes,Right(Left(focus))) * HeapContext(nodes,Step(Root(focus),Key(focus),Color(focus),Right(focus),path),cur) */

/*@ Assert exists (next_focus : Tree) (next_path : LeftPath), nodes == nodes@pre && h == h@pre && h == Root(tree) && Present(tree) && CursorRoot(next_focus,cur) && Plug(next_path,next_focus) == tree && MinNode(next_focus) == MinNode(tree) && Present(next_focus) && 0 <= cur && cur <= 2147483647 && 0 <= Color(next_focus) && Color(next_focus) <= 1 && CursorTag(next_focus) * store(&((nodes+cur)->val),int,Key(next_focus)) * store(&((nodes+cur)->red),int,Color(next_focus)) * store(&((nodes+cur)->left),int,Root(Left(next_focus))) * store(&((nodes+cur)->right),int,Root(Right(next_focus))) * HeapTree(nodes,Left(next_focus)) * HeapTree(nodes,Right(next_focus)) * HeapContext(nodes,next_path,cur) */

    }
    /*@ Given focus path */
    return cur;
}

static int delete_min_node(RBNode *nodes, int h)
/*@ With (tree : Tree) fuel Require h == Root(tree) && Count(tree) < fuel && HeapTree(nodes,tree) Ensure __return == Root(DeleteMinAt(tree,fuel)) && HeapTree(nodes,DeleteMinAt(tree,fuel)) * Retired(nodes,Count(tree)-Count(DeleteMinAt(tree,fuel))) */
{
    if (h < 0) return -1;

/*@ Assert nodes == nodes@pre && h == h@pre && h == Root(tree) && Count(tree) < fuel && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    if (nodes[h].left < 0) return -1;
    if (!is_red(nodes, nodes[h].left) /*@ where tree=Left(tree) */ && !is_red(nodes, left_of(nodes, nodes[h].left) /*@ where tree=Left(tree) */) /*@ where tree=Left(Left(tree)) */) {

/*@ Assert nodes == nodes@pre && h == Root(tree) && Count(tree) < fuel && Present(Left(tree)) && MinShift(tree) == MoveRedLeft(tree) && HeapTree(nodes,tree) */
        h = move_red_left(nodes, h) /*@ where tree=tree */;
    }

/*@ Assert nodes == nodes@pre && h == Root(MinShift(tree)) && Count(tree) < fuel && Present(Left(tree)) && Count(MinShift(tree)) == Count(tree) && Count(Left(MinShift(tree))) < fuel-1 && Present(MinShift(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(MinShift(tree)) && Color(MinShift(tree)) <= 1 && store(&((nodes+h)->val),int,Key(MinShift(tree))) * store(&((nodes+h)->red),int,Color(MinShift(tree))) * store(&((nodes+h)->left),int,Root(Left(MinShift(tree)))) * store(&((nodes+h)->right),int,Root(Right(MinShift(tree)))) * HeapTree(nodes,Left(MinShift(tree))) * HeapTree(nodes,Right(MinShift(tree))) */
    nodes[h].left = delete_min_node(nodes, nodes[h].left) /*@ where tree=Left(MinShift(tree)), fuel=fuel-1 */;

/*@ Assert nodes == nodes@pre && h == Root(MinPrepared(tree,fuel)) && Count(tree) < fuel && Present(Left(tree)) && HeapTree(nodes,MinPrepared(tree,fuel)) * Retired(nodes,Count(tree)-Count(MinPrepared(tree,fuel))) */
    return fixup_rb(nodes, h) /*@ where tree=MinPrepared(tree,fuel) */;
}

static int llrbt_delete_node(RBNode *nodes, int h, int val)
/*@ With (tree : Tree) fuel Require h == Root(tree) && Count(tree) < fuel && HeapTree(nodes,tree) Ensure __return == Root(DeleteAt(tree,val,fuel)) && HeapTree(nodes,DeleteAt(tree,val,fuel)) * Retired(nodes,Count(tree)-Count(DeleteAt(tree,val,fuel))) */
{
    if (h < 0) return -1;

/*@ Assert nodes == nodes@pre && h == h@pre && val == val@pre && h == Root(tree) && Count(tree) < fuel && Present(tree) && 0 <= h && h <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+h)->val),int,Key(tree)) * store(&((nodes+h)->red),int,Color(tree)) * store(&((nodes+h)->left),int,Root(Left(tree))) * store(&((nodes+h)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
    if (val < nodes[h].val) {
        if (nodes[h].left >= 0 && !is_red(nodes, nodes[h].left) /*@ where tree=Left(tree) */ && !is_red(nodes, left_of(nodes, nodes[h].left) /*@ where tree=Left(tree) */) /*@ where tree=Left(Left(tree)) */) {

/*@ Assert nodes == nodes@pre && h == Root(tree) && val == val@pre && Present(tree) && val < Key(tree) && Count(tree) < fuel && ShiftLeft(tree) == MoveRedLeft(tree) && HeapTree(nodes,tree) */
            h = move_red_left(nodes, h) /*@ where tree=tree */;
        }

/*@ Assert nodes == nodes@pre && h == Root(ShiftLeft(tree)) && val == val@pre && val < Key(tree) && Count(tree) < fuel && Count(ShiftLeft(tree)) == Count(tree) && Count(Left(ShiftLeft(tree))) < fuel-1 && Present(ShiftLeft(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(ShiftLeft(tree)) && Color(ShiftLeft(tree)) <= 1 && store(&((nodes+h)->val),int,Key(ShiftLeft(tree))) * store(&((nodes+h)->red),int,Color(ShiftLeft(tree))) * store(&((nodes+h)->left),int,Root(Left(ShiftLeft(tree)))) * store(&((nodes+h)->right),int,Root(Right(ShiftLeft(tree)))) * HeapTree(nodes,Left(ShiftLeft(tree))) * HeapTree(nodes,Right(ShiftLeft(tree))) */
        nodes[h].left = llrbt_delete_node(nodes, nodes[h].left, val) /*@ where tree=Left(ShiftLeft(tree)), fuel=fuel-1 */;
    } else {
        if (is_red(nodes, nodes[h].left) /*@ where tree=Left(tree) */) {

/*@ Assert nodes == nodes@pre && h == Root(tree) && val == val@pre && Present(tree) && Key(tree) <= val && Count(tree) < fuel && TurnRight(tree) == RotateRight(tree) && HeapTree(nodes,tree) */
            h = rotate_right_rb(nodes, h) /*@ where tree=tree */;
        }

/*@ Assert nodes == nodes@pre && h == Root(TurnRight(tree)) && val == val@pre && Key(tree) <= val && Count(tree) < fuel && Count(TurnRight(tree)) == Count(tree) && Present(TurnRight(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(TurnRight(tree)) && Color(TurnRight(tree)) <= 1 && store(&((nodes+h)->val),int,Key(TurnRight(tree))) * store(&((nodes+h)->red),int,Color(TurnRight(tree))) * store(&((nodes+h)->left),int,Root(Left(TurnRight(tree)))) * store(&((nodes+h)->right),int,Root(Right(TurnRight(tree)))) * HeapTree(nodes,Left(TurnRight(tree))) * HeapTree(nodes,Right(TurnRight(tree))) */
        if (val == nodes[h].val && nodes[h].right < 0) {
            return -1;
        }
        if (nodes[h].right >= 0 && !is_red(nodes, nodes[h].right) /*@ where tree=Right(TurnRight(tree)) */ && !is_red(nodes, left_of(nodes, nodes[h].right) /*@ where tree=Right(TurnRight(tree)) */) /*@ where tree=Left(Right(TurnRight(tree))) */) {

/*@ Assert nodes == nodes@pre && h == Root(TurnRight(tree)) && val == val@pre && Present(TurnRight(tree)) && Key(tree) <= val && DeleteContinues(tree,val) && Count(tree) < fuel && RightCurrent(tree) == MoveRedRight(TurnRight(tree)) && HeapTree(nodes,TurnRight(tree)) */
            h = move_red_right(nodes, h) /*@ where tree=TurnRight(tree) */;
        }

/*@ Assert nodes == nodes@pre && h == Root(RightCurrent(tree)) && val == val@pre && Key(tree) <= val && DeleteContinues(tree,val) && Count(tree) < fuel && Count(RightCurrent(tree)) == Count(tree) && Present(RightCurrent(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(RightCurrent(tree)) && Color(RightCurrent(tree)) <= 1 && store(&((nodes+h)->val),int,Key(RightCurrent(tree))) * store(&((nodes+h)->red),int,Color(RightCurrent(tree))) * store(&((nodes+h)->left),int,Root(Left(RightCurrent(tree)))) * store(&((nodes+h)->right),int,Root(Right(RightCurrent(tree)))) * HeapTree(nodes,Left(RightCurrent(tree))) * HeapTree(nodes,Right(RightCurrent(tree))) */
        if (val == nodes[h].val) {

/*@ Assert nodes == nodes@pre && h == Root(RightCurrent(tree)) && val == val@pre && Key(tree) <= val && DeleteContinues(tree,val) && val == Key(RightCurrent(tree)) && Count(tree) < fuel && Count(Right(RightCurrent(tree))) < fuel-1 && Present(Right(RightCurrent(tree))) && 0 <= Root(Right(RightCurrent(tree))) && Root(Right(RightCurrent(tree))) <= 2147483647 && Present(RightCurrent(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(RightCurrent(tree)) && Color(RightCurrent(tree)) <= 1 && store(&((nodes+h)->val),int,Key(RightCurrent(tree))) * store(&((nodes+h)->red),int,Color(RightCurrent(tree))) * store(&((nodes+h)->left),int,Root(Left(RightCurrent(tree)))) * store(&((nodes+h)->right),int,Root(Right(RightCurrent(tree)))) * HeapTree(nodes,Left(RightCurrent(tree))) * HeapTree(nodes,Right(RightCurrent(tree))) */
            int x = min_node(nodes, nodes[h].right) /*@ where tree=Right(RightCurrent(tree)) */;
            /*@ Given path */
            if (x >= 0) {
                nodes[h].val = nodes[x].val;

/*@ Assert nodes == nodes@pre && h == Root(RightCurrent(tree)) && val == val@pre && Key(tree) <= val && DeleteContinues(tree,val) && val == Key(RightCurrent(tree)) && x == Root(MinNode(Right(RightCurrent(tree)))) && Count(tree) < fuel && Count(Right(RightCurrent(tree))) < fuel-1 && -2147483648 <= Key(MinNode(Right(RightCurrent(tree)))) && Key(MinNode(Right(RightCurrent(tree)))) <= 2147483647 && Present(RightCurrent(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(RightCurrent(tree)) && Color(RightCurrent(tree)) <= 1 && store(&((nodes+h)->val),int,Key(MinNode(Right(RightCurrent(tree))))) * store(&((nodes+h)->red),int,Color(RightCurrent(tree))) * store(&((nodes+h)->left),int,Root(Left(RightCurrent(tree)))) * store(&((nodes+h)->right),int,Root(Right(RightCurrent(tree)))) * HeapTree(nodes,Left(RightCurrent(tree))) * HeapTree(nodes,Right(RightCurrent(tree))) */
                nodes[h].right = delete_min_node(nodes, nodes[h].right) /*@ where tree=Right(RightCurrent(tree)), fuel=fuel-1 */;
            }
        } else {

/*@ Assert nodes == nodes@pre && h == Root(RightCurrent(tree)) && val == val@pre && Key(tree) <= val && DeleteContinues(tree,val) && val != Key(RightCurrent(tree)) && Count(tree) < fuel && Count(Right(RightCurrent(tree))) < fuel-1 && Present(RightCurrent(tree)) && 0 <= h && h <= 2147483647 && 0 <= Color(RightCurrent(tree)) && Color(RightCurrent(tree)) <= 1 && store(&((nodes+h)->val),int,Key(RightCurrent(tree))) * store(&((nodes+h)->red),int,Color(RightCurrent(tree))) * store(&((nodes+h)->left),int,Root(Left(RightCurrent(tree)))) * store(&((nodes+h)->right),int,Root(Right(RightCurrent(tree)))) * HeapTree(nodes,Left(RightCurrent(tree))) * HeapTree(nodes,Right(RightCurrent(tree))) */
            nodes[h].right = llrbt_delete_node(nodes, nodes[h].right, val) /*@ where tree=Right(RightCurrent(tree)), fuel=fuel-1 */;
        }
    }

/*@ Assert nodes == nodes@pre && h == Root(DeletePrepared(tree,val,fuel)) && val == val@pre && DeleteContinues(tree,val) && Count(tree) < fuel && HeapTree(nodes,DeletePrepared(tree,val,fuel)) * Retired(nodes,Count(tree)-Count(DeletePrepared(tree,val,fuel))) */
    return fixup_rb(nodes, h) /*@ where tree=DeletePrepared(tree,val,fuel) */;
}

static void preorder_rb_pairs(RBNode *nodes, int root, int *out, int *len)
/*@ With (tree : Tree) start limit old Require root == Root(tree) && 0 <= start && start+2*Count(tree) <= limit &&
 limit <= 2147483647 && Zlength(old) == limit && HeapTree(nodes,tree) * store(len,int,start) * IntArray::full(out,limit,old)
 Ensure HeapTree(nodes,tree) * store(len,int,start+2*Count(tree)) * IntArray::full(out,limit,Written(old,start,Preorder(tree))) */
{
    if (root < 0) return;

/*@ Assert nodes == nodes@pre && root == root@pre && out == out@pre && len == len@pre && root == Root(tree) && 0 <= start && start+2*Count(tree) <= limit && limit <= 2147483647 && Zlength(old) == limit && start < limit && Present(tree) && 0 <= root && root <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+root)->val),int,Key(tree)) * store(&((nodes+root)->red),int,Color(tree)) * store(&((nodes+root)->left),int,Root(Left(tree))) * store(&((nodes+root)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) * store(len,int,start) * IntArray::full(out,limit,old) */
    out[*len] = nodes[root].val;
    *len = *len + 1;

/*@ Assert nodes == nodes@pre && root == root@pre && out == out@pre && len == len@pre && root == Root(tree) && 0 <= start && start+2*Count(tree) <= limit && limit <= 2147483647 && Zlength(old) == limit && start+1 < limit && Present(tree) && 0 <= root && root <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+root)->val),int,Key(tree)) * store(&((nodes+root)->red),int,Color(tree)) * store(&((nodes+root)->left),int,Root(Left(tree))) * store(&((nodes+root)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) * store(len,int,start+1) * IntArray::full(out,limit,Written(old,start,cons(Key(tree),nil))) */
    out[*len] = nodes[root].red;
    *len = *len + 1;

/*@ Assert nodes == nodes@pre && root == root@pre && out == out@pre && len == len@pre && root == Root(tree) && 0 <= start && start+2*Count(tree) <= limit && limit <= 2147483647 && Zlength(old) == limit && start+2+2*Count(Left(tree)) <= limit && Present(tree) && 0 <= root && root <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+root)->val),int,Key(tree)) * store(&((nodes+root)->red),int,Color(tree)) * store(&((nodes+root)->left),int,Root(Left(tree))) * store(&((nodes+root)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) * store(len,int,start+2) * IntArray::full(out,limit,Written(old,start,cons(Key(tree),cons(Color(tree),nil)))) */
    preorder_rb_pairs(nodes, nodes[root].left, out, len) /*@ where tree=Left(tree), start=start+2, limit=limit, old=Written(old,start,cons(Key(tree),cons(Color(tree),nil))) */;

/*@ Assert nodes == nodes@pre && root == root@pre && out == out@pre && len == len@pre && root == Root(tree) && 0 <= start && start+2*Count(tree) <= limit && limit <= 2147483647 && Zlength(old) == limit && start+2+2*Count(Left(tree))+2*Count(Right(tree)) <= limit && Present(tree) && 0 <= root && root <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+root)->val),int,Key(tree)) * store(&((nodes+root)->red),int,Color(tree)) * store(&((nodes+root)->left),int,Root(Left(tree))) * store(&((nodes+root)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) * store(len,int,start+2+2*Count(Left(tree))) * IntArray::full(out,limit,Written(old,start,app(cons(Key(tree),cons(Color(tree),nil)),Preorder(Left(tree))))) */
    preorder_rb_pairs(nodes, nodes[root].right, out, len) /*@ where tree=Right(tree), start=start+2+2*Count(Left(tree)), limit=limit, old=Written(old,start,app(cons(Key(tree),cons(Color(tree),nil)),Preorder(Left(tree)))) */;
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
    /*@ Inv Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= i && i <= n && 0 <= Count(Built(keys,i)) && Count(Built(keys,i)) <= i && root == Root(Built(keys,i)) && HeapTree(nodes,Built(keys,i)) * store(used,int,Count(Built(keys,i))) * Pool(nodes,Count(Built(keys,i)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
    for (int i = 0; i < n; i++) {
        root = llrbt_insert_node(nodes, root, a[i], used) /*@ where tree=Built(keys,i), fresh=Count(Built(keys,i)), limit=n+1 */;

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= i && i < n && 0 <= Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) <= i+1 && root == Root(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && Present(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && 0 <= root && root <= 2147483647 && 0 <= Color(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && Color(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) <= 1 && store(&((nodes+root)->val),int,Key(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * store(&((nodes+root)->red),int,Color(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * store(&((nodes+root)->left),int,Root(Left(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))))) * store(&((nodes+root)->right),int,Root(Right(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))))) * HeapTree(nodes,Left(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * HeapTree(nodes,Right(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * store(used,int,Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * Pool(nodes,Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
        if (root >= 0) nodes[root].red = 0;
    }

    if (root >= 0) {

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && root == Root(Build(keys)) && 0 <= Count(Build(keys)) && Count(Build(keys)) <= n && Present(Build(keys)) && 0 <= root && root <= 2147483647 && 0 <= Color(Build(keys)) && Color(Build(keys)) <= 1 && store(&((nodes+root)->val),int,Key(Build(keys))) * store(&((nodes+root)->red),int,Color(Build(keys))) * store(&((nodes+root)->left),int,Root(Left(Build(keys)))) * store(&((nodes+root)->right),int,Root(Right(Build(keys)))) * HeapTree(nodes,Left(Build(keys))) * HeapTree(nodes,Right(Build(keys))) * store(used,int,Count(Build(keys))) * Pool(nodes,Count(Build(keys)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
        if (!is_red(nodes, nodes[root].left) /*@ where tree=Left(Build(keys)) */ && !is_red(nodes, nodes[root].right) /*@ where tree=Right(Build(keys)) */) {
            nodes[root].red = 1;
        }

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && root == Root(ReadyToDelete(Build(keys))) && 0 <= Count(Build(keys)) && Count(Build(keys)) <= n && Count(ReadyToDelete(Build(keys))) == Count(Build(keys)) && HeapTree(nodes,ReadyToDelete(Build(keys))) * store(used,int,Count(Build(keys))) * Pool(nodes,Count(Build(keys)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
        root = llrbt_delete_node(nodes, root, val) /*@ where tree=ReadyToDelete(Build(keys)), fuel=Count(Build(keys))+1 */;

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && root == Root(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1)) && 0 <= Count(Build(keys)) && Count(Build(keys)) <= n && ((DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1) == Empty && root == -1 && emp) || (Present(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1)) && 0 <= root && root <= 2147483647 && 0 <= Color(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1)) && Color(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1)) <= 1 && store(&((nodes+root)->val),int,Key(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1))) * store(&((nodes+root)->red),int,Color(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1))) * store(&((nodes+root)->left),int,Root(Left(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1)))) * store(&((nodes+root)->right),int,Root(Right(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1)))) * HeapTree(nodes,Left(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1))) * HeapTree(nodes,Right(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1))))) * Retired(nodes,Count(Build(keys))-Count(DeleteAt(ReadyToDelete(Build(keys)),val,Count(Build(keys))+1))) * store(used,int,Count(Build(keys))) * Pool(nodes,Count(Build(keys)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
        if (root >= 0) nodes[root].red = 0;
    }

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && root == Root(DeleteFinal(keys,val)) && 0 <= Count(DeleteFinal(keys,val)) && Count(DeleteFinal(keys,val)) <= n && 0 <= Count(Build(keys)) && Count(Build(keys)) <= n && LLRBT(DeleteFinal(keys,val)) && Color(DeleteFinal(keys,val)) == 0 && DeleteResult(Build(keys),DeleteFinal(keys,val),val) && HeapTree(nodes,DeleteFinal(keys,val)) * Retired(nodes,Count(Build(keys))-Count(DeleteFinal(keys,val))) * store(used,int,Count(Build(keys))) * Pool(nodes,Count(Build(keys)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
    int len = 0;
    preorder_rb_pairs(nodes, root, out, &len) /*@ where tree=DeleteFinal(keys,val), start=0, limit=2*(n+1), old=old */;
    return len;
}
