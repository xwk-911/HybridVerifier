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
/*@ Import Coq Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.helper_lib */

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
/*@ With (tree : Tree) Require idx == Root(tree) && 0 <= idx && idx <= 2147483647 && Present(tree) && HeapTree(nodes,tree)
 Ensure __return == Root(Left(tree)) && Present(tree) && 0 <= idx && idx <= 2147483647 && 0 <= Color(tree) && Color(tree) <= 1 && store(&((nodes+idx)->val),int,Key(tree)) * store(&((nodes+idx)->red),int,Color(tree)) * store(&((nodes+idx)->left),int,Root(Left(tree))) * store(&((nodes+idx)->right),int,Root(Right(tree))) * HeapTree(nodes,Left(tree)) * HeapTree(nodes,Right(tree)) */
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

int algoveri_llrbt_insert(int val, int *a, int n, int *out, RBNode *nodes, int *used)
/*@ With keys old Require 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) &&
 IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) * store(used,int,0) * Pool(nodes,0,n+1)
 Ensure __return == 2*Count(Final(keys,val)) && LLRBT(Final(keys,val)) && Color(Final(keys,val)) == 0 &&
 InsertResult(Build(keys),Final(keys,val),val) && IntArray::full(a,n,keys) *
 IntArray::full(out,2*(n+1),Written(old,0,Preorder(Final(keys,val)))) * store(used,int,Count(Final(keys,val))) *
 HeapTree(nodes,Final(keys,val)) * Pool(nodes,Count(Final(keys,val)),n+1) */
{
    int root = -1;
    /*@ Inv Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= i && i <= n && 0 <= Count(Built(keys,i)) && Count(Built(keys,i)) <= i && root == Root(Built(keys,i)) && HeapTree(nodes,Built(keys,i)) * store(used,int,Count(Built(keys,i))) * Pool(nodes,Count(Built(keys,i)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
    for (int i = 0; i < n; i++) {
        root = llrbt_insert_node(nodes, root, a[i], used) /*@ where tree=Built(keys,i), fresh=Count(Built(keys,i)), limit=n+1 */;

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= i && i < n && 0 <= Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) <= i+1 && root == Root(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && Present(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && 0 <= root && root <= 2147483647 && 0 <= Color(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) && Color(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))) <= 1 && store(&((nodes+root)->val),int,Key(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * store(&((nodes+root)->red),int,Color(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * store(&((nodes+root)->left),int,Root(Left(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))))) * store(&((nodes+root)->right),int,Root(Right(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))))) * HeapTree(nodes,Left(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * HeapTree(nodes,Right(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * store(used,int,Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i))))) * Pool(nodes,Count(Insert(Built(keys,i),Znth(i,keys,0),Count(Built(keys,i)))),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
        if (root >= 0) nodes[root].red = 0;
    }

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= Count(Build(keys)) && Count(Build(keys)) <= n && root == Root(Build(keys)) && HeapTree(nodes,Build(keys)) * store(used,int,Count(Build(keys))) * Pool(nodes,Count(Build(keys)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
    root = llrbt_insert_node(nodes, root, val, used) /*@ where tree=Build(keys), fresh=Count(Build(keys)), limit=n+1 */;
/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && 0 <= Count(Insert(Build(keys),val,Count(Build(keys)))) && Count(Insert(Build(keys),val,Count(Build(keys)))) <= n+1 && root == Root(Insert(Build(keys),val,Count(Build(keys)))) && Present(Insert(Build(keys),val,Count(Build(keys)))) && 0 <= root && root <= 2147483647 && 0 <= Color(Insert(Build(keys),val,Count(Build(keys)))) && Color(Insert(Build(keys),val,Count(Build(keys)))) <= 1 && store(&((nodes+root)->val),int,Key(Insert(Build(keys),val,Count(Build(keys))))) * store(&((nodes+root)->red),int,Color(Insert(Build(keys),val,Count(Build(keys))))) * store(&((nodes+root)->left),int,Root(Left(Insert(Build(keys),val,Count(Build(keys)))))) * store(&((nodes+root)->right),int,Root(Right(Insert(Build(keys),val,Count(Build(keys)))))) * HeapTree(nodes,Left(Insert(Build(keys),val,Count(Build(keys))))) * HeapTree(nodes,Right(Insert(Build(keys),val,Count(Build(keys))))) * store(used,int,Count(Insert(Build(keys),val,Count(Build(keys))))) * Pool(nodes,Count(Insert(Build(keys),val,Count(Build(keys)))),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
    if (root >= 0) nodes[root].red = 0;
    int len = 0;

/*@ Assert nodes == nodes@pre && used == used@pre && a == a@pre && out == out@pre && n == n@pre && val == val@pre && 0 <= n && n <= 1073741822 && Zlength(keys) == n && Zlength(old) == 2*(n+1) && root == Root(Final(keys,val)) && 0 <= Count(Final(keys,val)) && Count(Final(keys,val)) <= n+1 && LLRBT(Final(keys,val)) && Color(Final(keys,val)) == 0 && InsertResult(Build(keys),Final(keys,val),val) && len == 0 && HeapTree(nodes,Final(keys,val)) * store(used,int,Count(Final(keys,val))) * Pool(nodes,Count(Final(keys,val)),n+1) * IntArray::full(a,n,keys) * IntArray::full(out,2*(n+1),old) */
    preorder_rb_pairs(nodes, root, out, &len) /*@ where tree=Final(keys,val), start=0, limit=2*(n+1), old=old */;
    return len;
}
