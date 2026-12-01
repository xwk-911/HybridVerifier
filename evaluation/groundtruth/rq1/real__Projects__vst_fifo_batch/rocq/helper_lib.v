Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition Element(p a b next:Z):Assertion:=
 “p<>0” && &(p # "elem" ->ₛ "a") # Int |->a **
 &(p # "elem" ->ₛ "b") # Int |->b ** &(p # "elem" ->ₛ "next") # Ptr |->next.
Fixpoint PairSeg(p stop:Z)(xs ys:list Z){struct xs}:Assertion:=
 match xs,ys with
 |nil,nil=>“p=stop” &&emp
 |a::ax,b::ay=>EX(next:Z),“p<>stop” &&Element p a b next **PairSeg next stop ax ay
 |_,_=>“False” &&emp end.
Definition Contents(head tail:Z)(xs ys:list Z):Assertion:=
 match xs with
 |nil=>“and (head=0)(ys=nil)” &&emp
 |_=>EX(ax ay:list Z)(a b:Z),“and (xs=app ax(a::nil))(ys=app ay(b::nil))” &&
    PairSeg head tail ax ay **Element tail a b 0 end.
Definition Fifo(q:Z)(xs ys:list Z):Assertion:=
 EX(head tail:Z),&(q # "fifo" ->ₛ "head") # Ptr |->head **
 &(q # "fifo" ->ₛ "tail") # Ptr |->tail **Contents head tail xs ys.
