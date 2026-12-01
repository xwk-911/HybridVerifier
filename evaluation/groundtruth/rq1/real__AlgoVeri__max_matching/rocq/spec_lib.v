(* Mathematical boundary of the upstream Dafny specification: a finite set of
   graph edges, disjoint on both sides, with maximum cardinality.  Edge lists
   use unique endpoint projections, so their length is their set cardinality.
   Prefix is the number of left vertices admitted by the outer C loop. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
Import ListNotations.
Local Open Scope Z_scope.

Definition Edge := (Z * Z)%type.
Definition Graph := list Edge.
Definition Vertex (count x : Z) : Prop := 0 <= x < count.
Definition GraphWF (left right : Z) (edges : Graph) : Prop :=
  Forall (fun e => Vertex left (fst e) /\ Vertex right (snd e)) edges.

Record Matching (edges : Graph) (prefix right : Z) (pairs : list Edge) : Prop := {
  matching_edges : Forall (fun e => In e edges /\
    Vertex prefix (fst e) /\ Vertex right (snd e)) pairs;
  matching_left_unique : NoDup (map fst pairs);
  matching_right_unique : NoDup (map snd pairs)
}.

Definition Maximum (edges : Graph) (prefix right : Z)
    (pairs : list Edge) : Prop :=
  Matching edges prefix right pairs /\
  forall other, Matching edges prefix right other ->
    (length other <= length pairs)%nat.

Definition MaximumAnswer (left right : Z) (edges : Graph) (answer : Z) : Prop :=
  0 <= answer /\ exists pairs,
    Maximum edges left right pairs /\ answer = Z.of_nat (length pairs).

Definition RightSeen (rights : list Z) (e : Edge) : bool :=
  if in_dec Z.eq_dec (snd e) rights then true else false.
Definition Inside (rights : list Z) (pairs : list Edge) : list Edge :=
  filter (RightSeen rights) pairs.
Definition Outside (rights : list Z) (pairs : list Edge) : list Edge :=
  filter (fun e => negb (RightSeen rights e)) pairs.

(* A failed DFS certificate.  Reached left vertices contain the new root.
   All their neighbours have been seen; every seen right vertex is matched
   to a reached old left vertex.  This is a search result to be established
   from the C loop, not a precondition assumed of arbitrary input graphs. *)
Record FailedSearch (edges : Graph) (root : Z) (old : list Edge)
    (rights : list Z) (reached : Z -> Prop) : Prop := {
  failed_root : reached root;
  failed_closed : forall x r, reached x -> In (x,r) edges -> In r rights;
  failed_mates_reached : forall x r,
    In (x,r) old -> In r rights -> reached x;
  failed_rights_matched : forall r, In r rights ->
    exists x, In (x,r) old
}.

Definition RemoveRight (r : Z) (pairs : list Edge) : list Edge :=
  filter (fun e => negb (Z.eqb (snd e) r)) pairs.

(* Selected edges in root-to-free-right order.  Between consecutive selected
   edges, the old matching connects the previous right to the next left. *)
Fixpoint Alternating (old : list Edge) (root : Z) (path : list Edge) : Prop :=
  match path with
  | [] => False
  | (x,r) :: tail => x = root /\
      match tail with
      | [] => ~ In r (map snd old)
      | (y,s) :: rest => In (y,r) old /\ Alternating old y tail
      end
  end.

(* Simultaneously replace old edges on the selected path.  This definition
   produces the final matching; the C loop performs the same replacements in
   reverse order, which still needs a separate native implementation proof. *)
Fixpoint FlipChain (old path : list Edge) : list Edge :=
  match path with
  | [] => old
  | e :: tail => e :: FlipChain (RemoveRight (snd e) old) tail
  end.

Fixpoint ReverseFlip (old path : list Edge) : list Edge :=
  match path with
  | [] => old
  | e :: tail => e :: RemoveRight (snd e) (ReverseFlip old tail)
  end.

Definition Reached (root : Z) (old : list Edge) (seen : list Z) (x : Z) : Prop :=
  x = root \/ exists r, In r seen /\ In (x,r) old.

Definition Vertices (count : Z) : list Z :=
  map Z.of_nat (seq 0 (Z.to_nat count)).

Fixpoint OpenPath (old : list Edge) (root : Z) (path : list Edge)
    (current : Z) : Prop :=
  match path with
  | [] => root = current
  | (x,r)::tail => x = root /\
      exists next, In (next,r) old /\ OpenPath old next tail current
  end.

(* Ghost path attached to an active DFS frame.  At this stage old is unchanged:
   only seen, stack positions, and parent_right are updated by the search. *)
Record ActivePath (edges : Graph) (root right : Z) (old : list Edge)
    (seen : list Z) (current : Z) (path : list Edge) : Prop := {
  active_matching : Matching edges (root+1) right path;
  active_open : OpenPath old root path current;
  active_current_valid : Vertex (root+1) current;
  active_current_fresh : ~ In current (map fst path);
  active_path_reached : forall x, In x (map fst path) -> Reached root old seen x;
  active_current_reached : Reached root old seen current;
  active_path_seen : incl (map snd path) seen
}.
