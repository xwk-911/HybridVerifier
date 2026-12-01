Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Inductive Tree := Empty | Node (id lo hi value:Z) (lt rt:Tree).
Definition Root t := match t with Empty => -1 | Node id _ _ _ _ _ => id end.
Definition Low t := match t with Empty => 0 | Node _ lo _ _ _ _ => lo end.
Definition High t := match t with Empty => 0 | Node _ _ hi _ _ _ => hi end.
Definition Value t := match t with Empty => 0 | Node _ _ _ v _ _ => v end.
Fixpoint View (t:Tree) : list (Z*Z) := match t with
 | Empty => nil
 | Node _ lo _ v Empty Empty => [(lo,v)]
 | Node _ _ _ _ lt rt => View lt ++ View rt end.
Definition Left t:=match t with Empty=>Empty|Node _ _ _ _ lt _=>lt end.
Definition Right t:=match t with Empty=>Empty|Node _ _ _ _ _ rt=>rt end.
Fixpoint Valid(t:Tree):Prop:=match t with
|Empty=>False
|Node _ lo hi v lt rt=>0<=lo<hi /\0<=v /\
 match lt,rt with
 |Empty,Empty=>hi=lo+1
 |Empty,_=>False|_,Empty=>False
 |_,_=> Valid lt /\Valid rt /\Low lt=lo /\High lt=(lo+hi)/2 /\Low rt=(lo+hi)/2 /\High rt=hi /\v=Z.max(Value lt)(Value rt) end end.
Definition QueryResult(t:Tree)(ql qr result:Z):Prop:=
 (forall k x,In(k,x)(View t)->ql<=k<qr->x<=result) /\
 ((result = -2147483648 /\forall k x,In(k,x)(View t)->~ql<=k<qr) \/
 (0<=result /\exists k,In(k,result)(View t) /\ql<=k<qr)).
Definition Fields (nodes id lo hi v l r:Z) : Assertion :=
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "low") # Int |-> lo **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "high") # Int |-> hi **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "val") # Int |-> v **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "left") # Int |-> l **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "right") # Int |-> r.
Definition UndefNode (nodes id:Z) : Assertion :=
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "low") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "high") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "val") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "left") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "right") # Int |->_ .
Fixpoint PoolN (nodes start:Z) (n:nat) : Assertion :=
 match n with O => emp | S n => UndefNode nodes start ** PoolN nodes (start+1) n end.
Definition Pool (nodes start cap:Z) : Assertion :=PoolN nodes start (Z.to_nat(cap-start)).
Fixpoint HeapTree (nodes:Z) (t:Tree) : Assertion :=match t with
 | Empty => emp
 | Node id lo hi v lt rt =>
 “0<=id /\id<=2147483647” &&
 (Fields nodes id lo hi v (Root lt) (Root rt) ** HeapTree nodes lt ** HeapTree nodes rt) end.

Definition ArrayTree(aa:list Z)(lo hi:Z)(t:Tree):Prop:=Valid t /\Low t=lo /\High t=hi /\
 forall k x,In(k,x)(View t)<->lo<=k<hi /\x=Znth k aa 0.
Definition Nonneg(aa:list Z)(lo hi:Z):Prop:=forall k,lo<=k<hi->0<=Znth k aa 0.
Definition Zmax:=Z.max.
