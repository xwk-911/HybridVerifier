Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
Import ListNotations.
Local Open Scope Z_scope.

Inductive Tree:Type:=Empty:Tree|Node:Z->Z->Z->Tree->Tree->Tree.
Definition Root(t:Tree):Z:=match t with Empty=> -1|Node i _ _ _ _=>i end.
Definition Color(t:Tree):Z:=match t with Empty=>0|Node _ _ c _ _=>c end.
Definition IsRed(t:Tree):bool:=negb(Z.eqb(Color t)0).
Definition Left(t:Tree):Tree:=match t with Empty=>Empty|Node _ _ _ l _=>l end.
Definition Right(t:Tree):Tree:=match t with Empty=>Empty|Node _ _ _ _ r=>r end.
Fixpoint Elements(t:Tree):list Z:=match t with Empty=>[]|Node _ k _ l r=>Elements l++k::Elements r end.
Fixpoint Size(t:Tree):nat:=match t with Empty=>O|Node _ _ _ l r=>S(Size l+Size r)end.
Definition SetColor(t:Tree)(c:Z):Tree:=match t with Empty=>Empty|Node i k _ l r=>Node i k c l r end.
Definition Blacken(t:Tree):Tree:=SetColor t 0.
Definition RotateLeft(t:Tree):Tree:=match t with
 |Node i k c a(Node j v _ b d)=>Node j v c(Node i k 1 a b)d
 |_=>t end.
Definition RotateRight(t:Tree):Tree:=match t with
 |Node i k c(Node j v _ a b)d=>Node j v c a(Node i k 1 b d)
 |_=>t end.
Definition FlipColors(t:Tree):Tree:=match t with
 |Node i k c(Node j v lc a b)(Node q w rc d e)=>
  Node i k(1-c)(Node j v(1-lc)a b)(Node q w(1-rc)d e)
 |_=>t end.
Definition Fixup(t:Tree):Tree:=
 let first:=if andb(IsRed(Right t))(negb(IsRed(Left t)))then RotateLeft t else t in
 let second:=if andb(IsRed(Left first))(IsRed(Left(Left first)))then RotateRight first else first in
 if andb(IsRed(Left second))(IsRed(Right second))then FlipColors second else second.
Fixpoint Insert(t:Tree)(x fresh:Z):Tree:=match t with
 |Empty=>Node fresh x 1 Empty Empty
 |Node i k c l r=>Fixup(if Z.ltb x k then Node i k c(Insert l x fresh)r
  else if Z.ltb k x then Node i k c l(Insert r x fresh)else t)end.
Definition BuildStep(t:Tree)(x:Z):Tree:=Blacken(Insert t x(Z.of_nat(Size t))).
Definition Build(keys:list Z):Tree:=fold_left BuildStep keys Empty.
Fixpoint Preorder(t:Tree):list Z:=match t with
 |Empty=>[]|Node _ k c l r=>k::c::(Preorder l++Preorder r)end.
Fixpoint Ordered(t:Tree):Prop:=match t with Empty=>True|Node _ k _ l r=>
 Ordered l /\ Ordered r /\ Forall(fun x=>x<k)(Elements l) /\ Forall(fun x=>k<x)(Elements r)end.
Fixpoint ColorsValid(t:Tree):Prop:=match t with Empty=>True|Node _ _ c l r=>
 (c=0\/c=1)/\ColorsValid l/\ColorsValid r end.
Fixpoint BlackHeight(t:Tree):option nat:=match t with
 |Empty=>Some 1%nat
 |Node _ _ c l r=>match BlackHeight l,BlackHeight r with
  |Some lh,Some rh=>if Nat.eqb lh rh then Some(if Z.eqb c 0 then S lh else lh)else None
  |_,_=>None end end.
Fixpoint RedRules(t:Tree):Prop:=match t with Empty=>True|Node _ _ _ l r=>
 RedRules l /\ RedRules r /\ IsRed r=false /\
 (IsRed l=true->IsRed(Left l)=false)end.
Definition LLRBT(t:Tree):Prop:=Ordered t/\ColorsValid t/\RedRules t/\exists h,BlackHeight t=Some h.
Definition InsertResult(before after:Tree)(x:Z):Prop:=LLRBT after/\
 (forall q,In q(Elements after)<->q=x\/In q(Elements before)).

(* Exact top-down deletion operations from the unchanged indexed C.
   Fuel is a mathematical recursion bound, not an execution cutoff: complete
   deletion uses one more than the original node count. *)
Definition Value(t:Tree):Z:=match t with Empty=>0|Node _ k _ _ _=>k end.
Definition Nonempty(t:Tree):bool:=match t with Empty=>false|_=>true end.
Definition WithLeft(t l:Tree):Tree:=match t with Empty=>Empty|Node i k c _ r=>Node i k c l r end.
Definition WithRight(t r:Tree):Tree:=match t with Empty=>Empty|Node i k c l _=>Node i k c l r end.
Definition WithValue(t:Tree)(k:Z):Tree:=match t with Empty=>Empty|Node i _ c l r=>Node i k c l r end.
Definition MoveRedLeft(t:Tree):Tree:=
 let first:=FlipColors t in
 if andb(Nonempty first)(andb(Nonempty(Right first))(IsRed(Left(Right first))))
 then FlipColors(RotateLeft(WithRight first(RotateRight(Right first))))else first.
Definition MoveRedRight(t:Tree):Tree:=
 let first:=FlipColors t in
 if andb(Nonempty first)(IsRed(Left(Left first)))
 then FlipColors(RotateRight first)else first.
Fixpoint MinNode(t:Tree):Tree:=match t with
 |Empty=>Empty|Node _ _ _ Empty _=>t|Node _ _ _ l _=>MinNode l end.
Definition ShiftLeft(t:Tree):Tree:=
 if andb(Nonempty(Left t))(andb(negb(IsRed(Left t)))(negb(IsRed(Left(Left t)))))
 then MoveRedLeft t else t.
Definition ShiftRight(t:Tree):Tree:=
 if andb(Nonempty(Right t))(andb(negb(IsRed(Right t)))(negb(IsRed(Left(Right t)))))
 then MoveRedRight t else t.
Definition TurnRight(t:Tree):Tree:=if IsRed(Left t)then RotateRight t else t.
Definition ReadyToDelete(t:Tree):Tree:=
 if andb(negb(IsRed(Left t)))(negb(IsRed(Right t)))then SetColor t 1 else t.
Fixpoint DeleteMinFuel(fuel:nat)(t:Tree):Tree:=match fuel with
 |O=>t
 |S remaining=>match t with
  |Empty=>Empty
  |Node _ _ _ Empty _=>Empty
  |_=>let shifted:=if andb(negb(IsRed(Left t)))(negb(IsRed(Left(Left t))))
      then MoveRedLeft t else t in
      Fixup(WithLeft shifted(DeleteMinFuel remaining(Left shifted)))end end.
Fixpoint DeleteFuel(fuel:nat)(t:Tree)(x:Z):Tree:=match fuel with
 |O=>t
 |S remaining=>match t with
  |Empty=>Empty
  |_=>if Z.ltb x(Value t)then
      let shifted:=ShiftLeft t in
      Fixup(WithLeft shifted(DeleteFuel remaining(Left shifted)x))
     else let turned:=TurnRight t in
      if andb(Z.eqb x(Value turned))(negb(Nonempty(Right turned)))then Empty
      else let shifted:=ShiftRight turned in
       if Z.eqb x(Value shifted)then
        let minimum:=MinNode(Right shifted)in
        if Nonempty minimum then
         Fixup(WithValue(WithRight shifted(DeleteMinFuel remaining(Right shifted)))(Value minimum))
        else Fixup shifted
       else Fixup(WithRight shifted(DeleteFuel remaining(Right shifted)x))end end.
Definition Delete(t:Tree)(x:Z):Tree:=Blacken(DeleteFuel(S(Size t))(ReadyToDelete t)x).
Definition DeleteFinal(keys:list Z)(x:Z):Tree:=Delete(Build keys)x.
Definition DeleteResult(before after:Tree)(x:Z):Prop:=LLRBT after/\
 (forall q,In q(Elements after)<->In q(Elements before)/\q<>x).
