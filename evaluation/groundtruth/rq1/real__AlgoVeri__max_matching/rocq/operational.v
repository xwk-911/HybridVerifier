(* Explicit mathematical states for the original C arrays.  These definitions
   introduce no assumptions: preservation is required by the native VCs. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition EdgeList := list Edge.
Definition EmptyEdges : EdgeList := [].
Definition EmptyInts : list Z := [].
Definition StackSize (stack:list Z) (top:Z) : Prop := Zlength stack=top.
Definition Zeros (n:Z) : list Z := repeat 0 (Z.to_nat n).
Definition Unseen (n:Z) : list Z := repeat (-1) (Z.to_nat n).
Definition GraphEdges (us vs:list Z) : Graph := combine us vs.
Definition Inputs (left right:Z) (us vs:list Z) : Prop :=
  Zlength us=Zlength vs /\ Forall (Vertex left) us /\ Forall (Vertex right) vs.
Definition Answer (left right:Z) (us vs:list Z) (result:Z) : Prop :=
  MaximumAnswer left right (GraphEdges us vs) result.

Definition edge_dec (a b:Edge) : {a=b}+{a<>b}.
Proof. decide equality;apply Z.eq_dec. Defined.

Definition Matrix (left right:Z) (edges:Graph) (matrix:list Z) : Prop :=
  Zlength matrix=left*right /\ forall x r,
    Vertex left x -> Vertex right r ->
    Znth (x*right+r) matrix 0 = if in_dec edge_dec (x,r) edges then 1 else 0.
Definition BuildState (left right:Z) (us vs:list Z) (upto:Z) (matrix:list Z) : Prop :=
  Matrix left right (GraphEdges (sublist 0 upto us) (sublist 0 upto vs)) matrix.

Fixpoint Mate (pairs:EdgeList) (r:Z) : Z :=
  match pairs with
  | [] => -1
  | (x,s)::tail => if Z.eqb s r then x else Mate tail r
  end.
Definition RArray (right:Z) (values:list Z) (pairs:EdgeList) : Prop :=
  Zlength values=right /\ forall r,Vertex right r -> Znth r values 0=Mate pairs r.
Definition OuterState (left right:Z) (us vs:list Z) (root result:Z)
    (matrix values:list Z) : Prop :=
  Matrix left right (GraphEdges us vs) matrix /\ exists pairs,
    Maximum (GraphEdges us vs) root right pairs /\
    RArray right values pairs /\ result=Z.of_nat(length pairs).
Definition OldState (left right:Z) (us vs:list Z) (root result:Z)
    (matrix values:list Z) (pairs:EdgeList) : Prop :=
  Matrix left right (GraphEdges us vs) matrix /\
  Maximum (GraphEdges us vs) root right pairs /\
  RArray right values pairs /\ result=Z.of_nat(length pairs).

Definition SeenRights (right:Z) (seen:list Z) : list Z :=
  filter (fun r=>Z.eqb (Znth r seen 0) 1) (Vertices right).
Definition ParentPath (parents:list Z) (path:EdgeList) : Prop :=
  Forall (fun e=>Znth (snd e) parents (-1)=fst e) path.
Definition LastRight (path:EdgeList) : Z := snd (last path (0,-1)).
Definition LastLeft (path:EdgeList) : Z := fst (last path (0,-1)).
Definition DropLast (path:EdgeList) : EdgeList := firstn (Nat.pred(length path)) path.
Definition BeforeRight (path:EdgeList) : Z := LastRight (DropLast path).
Definition PushDone (pending done:EdgeList) : EdgeList := last pending (0,-1)::done.

Definition RowClosed (edges:Graph) (seen:list Z) (right x upto:Z) : Prop :=
  forall r,Vertex right r -> r<upto -> In (x,r) edges -> In r (SeenRights right seen).
Definition FramesClosed (edges:Graph) (right:Z) (seen stack next:list Z) : Prop :=
  forall i,0<=i<Zlength stack ->
    RowClosed edges seen right (Znth i stack 0) (Znth i next 0).
Definition Forest (edges:Graph) (root right:Z) (old:EdgeList)
    (seen parents:list Z) : Prop :=
  forall x,Reached root old (SeenRights right seen) x ->
    exists path,ActivePath edges root right old (SeenRights right seen) x path /\ ParentPath parents path.
Definition SuccessPath (edges:Graph) (root right:Z) (old:EdgeList)
    (parents:list Z) (augment:Z) (path:EdgeList) : Prop :=
  Matching edges (root+1) right path /\ Alternating old root path /\
  ParentPath parents path /\ LastRight path=augment.

Record SearchState (edges:Graph) (root right:Z) (old:EdgeList)
    (seen parents stack next finished:list Z) (augment:Z) : Prop := {
  search_seen_length : Zlength seen=right;
  search_seen_values : Forall (fun b=>b=0 \/ b=1) seen;
  search_parent_length : Zlength parents=right;
  search_parent_range : Forall (fun x=>-1<=x<=root) parents;
  search_parent_edges : forall r,Vertex right r ->
    In r (SeenRights right seen) -> In (Znth r parents (-1),r) edges;
  search_parent_unseen : forall r,Vertex right r ->
    ~In r (SeenRights right seen) -> Znth r parents (-1) = -1;
  search_seen_matched : forall r,In r (SeenRights right seen) ->
    0<=Mate old r \/ r=augment;
  search_success : 0<=augment -> Vertex right augment /\
    Mate old augment = -1 /\ exists path,SuccessPath edges root right old parents augment path;
  search_flag : -1<=augment<right \/ (augment = -1 /\ right=0);
  search_forest : Forest edges root right old seen parents;
  search_stack_lengths : Zlength stack=Zlength next;
  search_stack_nodup : NoDup stack;
  search_stack_valid : Forall (Vertex (root+1)) stack;
  search_stack_reached : Forall (Reached root old (SeenRights right seen)) stack;
  search_next_range : Forall (fun r=>0<=r<=right) next;
  search_frames_closed : FramesClosed edges right seen stack next;
  search_finished_reached : Forall (Reached root old (SeenRights right seen)) finished;
  search_finished_closed : forall x,In x finished -> RowClosed edges seen right x right;
  search_cover : forall x,Reached root old (SeenRights right seen) x ->
    In x stack \/ In x finished
}.

Definition RowState (edges:Graph) (root right:Z) (old:EdgeList)
    (seen parents stack next finished:list Z) (x upto:Z) : Prop :=
  SearchState edges root right old seen parents stack next finished (-1) /\
  0<Zlength stack /\ Znth (Zlength stack-1) stack 0=x /\
  Znth (Zlength next-1) next 0=upto.
Definition ScanNext (next:list Z) (upto:Z) : list Z :=
  replace_Znth (Zlength next-1) upto next.
Definition RowOpen (edges:Graph) (root right:Z) (old:EdgeList)
    (seen parents stack next finished:list Z) (x upto:Z) : Prop :=
  RowState edges root right old seen parents stack (ScanNext next upto) finished x upto /\
  Znth (Zlength next-1) next 0=upto+1.
(* The newly discovered mate is represented in the ghost stack before the
   next two C stores physically append it.  Requiring the old stack to cover
   this new left would make the pre-push assertion unprovable. *)
Definition PushReady (edges:Graph) (root right:Z) (old:EdgeList)
    (seen parents stack next finished:list Z) (x r:Z) : Prop :=
  SearchState edges root right old seen parents
    (stack++[Mate old r]) (next++[0]) finished (-1) /\
  0<Zlength stack /\ Znth (Zlength stack-1) stack 0=x /\
  Znth (Zlength next-1) next 0=r+1.
Definition RowResult (edges:Graph) (root right:Z) (old:EdgeList)
    (seen parents stack next finished:list Z) (x advanced augment:Z) : Prop :=
  SearchState edges root right old seen parents stack next finished augment /\
  (advanced=0 /\ augment<0 ->
    0<Zlength stack /\ Znth (Zlength stack-1) stack 0=x /\
    Znth (Zlength next-1) next 0=right).

Definition SearchExit (edges:Graph) (root right:Z) (old:EdgeList)
    (parents:list Z) (augment:Z) : Prop :=
  (augment = -1 /\ Maximum edges (root+1) right old) \/
  (Vertex right augment /\ exists path,SuccessPath edges root right old parents augment path).

Definition AugmentState (edges:Graph) (root right:Z) (old path pending done:EdgeList)
    (parents values:list Z) (cursor:Z) : Prop :=
  SuccessPath edges root right old parents (LastRight path) path /\
  path=pending++done /\ RArray right values (ReverseFlip old done) /\
  cursor=LastRight pending.
Definition UniqueLeft (right:Z) (values:list Z) (x target:Z) : Prop :=
  -1<=target /\ (target<right \/ target = -1) /\
  forall r,Vertex right r -> (Znth r values 0=x <-> r=target).
Definition ScannedTarget (target upto next_r:Z) : Prop :=
  next_r = if (Z.leb 0 target && Z.ltb target upto)%bool then target else -1.
Definition ScanState (edges:Graph) (root right:Z) (old path pending done:EdgeList)
    (parents values:list Z) (cursor x upto next_r:Z) : Prop :=
  AugmentState edges root right old path pending done parents values cursor /\
  x=LastLeft pending /\ UniqueLeft right values x (BeforeRight pending) /\
  ScannedTarget (BeforeRight pending) upto next_r.
