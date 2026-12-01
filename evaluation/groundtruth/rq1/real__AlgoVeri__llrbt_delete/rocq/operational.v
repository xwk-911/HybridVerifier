Require Import Coq.ZArith.ZArith Coq.Lists.List.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export spec_lib balance_audit.
Import ListNotations.
Local Open Scope Z_scope.
Definition Key(t:Tree):Z:=match t with Empty=>0|Node _ k _ _ _=>k end.
Definition Present(t:Tree):Prop:=t<>Empty.
Definition Count(t:Tree):Z:=Z.of_nat(Size t).
Definition RedFlag(t:Tree)(code:Z):Prop:=code=if IsRed t then 1 else 0.
Definition SetLeft(t l:Tree):Tree:=match t with Empty=>Empty|Node i k c _ r=>Node i k c l r end.
Definition SetRight(t r:Tree):Tree:=match t with Empty=>Empty|Node i k c l _=>Node i k c l r end.
Definition First(t:Tree):Tree:=if andb(IsRed(Right t))(negb(IsRed(Left t)))then RotateLeft t else t.
Definition Second(t:Tree):Tree:=let first:=First t in
 if andb(IsRed(Left first))(IsRed(Left(Left first)))then RotateRight first else first.
Definition Prepared(t:Tree)(x fresh:Z):Tree:=match t with
 |Empty=>Node fresh x 1 Empty Empty
 |Node i k c l r=>if Z.ltb x k then Node i k c(Insert l x fresh)r
   else if Z.ltb k x then Node i k c l(Insert r x fresh)else t end.
Definition Advance(t:Tree)(x fresh:Z):Z:=fresh+Count(Insert t x fresh)-Count t.
Definition Built(keys:list Z)(i:Z):Tree:=Build(sublist 0 i keys).
Definition Final(keys:list Z)(x:Z):Tree:=Blacken(Insert(Build keys)x(Count(Build keys))).
Definition Written(old:list Z)(start:Z)(values:list Z):list Z:=
 sublist 0 start old++values++sublist(start+Zlength values)(Zlength old)old.

Definition DeleteAt(t:Tree)(x fuel:Z):Tree:=DeleteFuel(Z.to_nat fuel)t x.
Definition DeleteMinAt(t:Tree)(fuel:Z):Tree:=DeleteMinFuel(Z.to_nat fuel)t.
Definition MinShift(t:Tree):Tree:=if andb(negb(IsRed(Left t)))(negb(IsRed(Left(Left t))))then MoveRedLeft t else t.
Definition MinPrepared(t:Tree)(fuel:Z):Tree:=WithLeft(MinShift t)(DeleteMinAt(Left(MinShift t))(fuel-1)).
Definition RightCurrent(t:Tree):Tree:=ShiftRight(TurnRight t).
Definition DeletePrepared(t:Tree)(x fuel:Z):Tree:=
 if Z.ltb x(Key t)then WithLeft(ShiftLeft t)(DeleteAt(Left(ShiftLeft t))x(fuel-1))
 else let current:=RightCurrent t in
 if Z.eqb x(Key current)then
  if Nonempty(MinNode(Right current))then
   WithValue(WithRight current(DeleteMinAt(Right current)(fuel-1)))(Key(MinNode(Right current)))
  else current
 else WithRight current(DeleteAt(Right current)x(fuel-1)).
Inductive LeftPath:Type:=Top:LeftPath|Step:Z->Z->Z->Tree->LeftPath->LeftPath.
Fixpoint Plug(path:LeftPath)(focus:Tree):Tree:=match path with
 |Top=>focus|Step i k c r outer=>Plug outer(Node i k c focus r)end.
Definition CursorRoot(tree:Tree)(cursor:Z):Prop:=cursor=Root tree.
Definition DeleteContinues(tree:Tree)(x:Z):Prop:=x<Key tree\/
 (Key tree<=x/\(x<>Key(TurnRight tree)\/Nonempty(Right(TurnRight tree))=true)).
