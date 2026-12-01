Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Lists.List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition BinaryValue(value:Z):Prop:=value=0 \/value=1.
Definition Binary(values:list Z):Prop:=Forall BinaryValue values.
Definition Index(bound value:Z):Prop:=0<=value<bound.
Definition Vertices(count:Z):list Z:=map Z.of_nat(seq 0(Z.to_nat count)).
Definition Row(cols:Z)(matrix:list Z)(row:Z):list Z:=map(fun col=>Znth(row*cols+col)matrix 0)(Vertices cols).
Definition AddGF2(a b:Z):Z:=(a+b)mod 2.
Definition MulGF2(a b:Z):Z:=(a*b)mod 2.
Fixpoint SourceDot(row x:list Z)(count:nat):Z:=
 match count with
 | O=>0
 | S k=>if andb(Z.ltb(Z.of_nat k)(Zlength row))(Z.ltb(Z.of_nat k)(Zlength x))
          then AddGF2(MulGF2(Znth(Z.of_nat k)row 0)(Znth(Z.of_nat k)x 0))(SourceDot row x k)
          else SourceDot row x k
 end.
Definition SourceSolution(rows cols:Z)(matrix rhs solution:list Z):Prop:=
 0<rows /\Zlength matrix=rows*cols /\Zlength rhs=rows /\Zlength solution=cols /\Binary solution /\
 forall row,Index rows row->SourceDot(Row cols matrix row)solution(Z.to_nat cols)=Znth row rhs 0.
Definition Inputs(rows cols:Z)(matrix rhs:list Z):Prop:=
 1<=rows<=100 /\1<=cols<=100 /\Zlength matrix=rows*cols /\Zlength rhs=rows /\Binary matrix /\Binary rhs.
Definition Answer(rows cols:Z)(matrix rhs solution:list Z)(result:Z):Prop:=
 (result=1 /\SourceSolution rows cols matrix rhs solution) \/
 (result=0 /\forall candidate,Zlength candidate=cols->Binary candidate->~SourceSolution rows cols matrix rhs candidate).
