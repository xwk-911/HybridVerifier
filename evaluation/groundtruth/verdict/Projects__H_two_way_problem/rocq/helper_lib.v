Require Import Coq.ZArith.ZArith Coq.Lists.List.
From AUXLib Require Import ListLib.
From PVbench.Projects.H_two_way_problem.rocq Require Import spec_lib abi_audit.
Local Open Scope Z_scope.
Definition U32(x:Z):Z:=x mod 4294967296.
Definition Idx(x:Z):Z:=if Z.eqb x 4294967295 then -1 else x.
Definition Cut(x:Z):Z:=Idx x+1.
Definition Grow(x:Z):Z:=Z.lor x 63.
Definition Max2(x y:Z):Z:=Z.max x y.
Definition Memory(value initial:Z):Prop:=or (value=0) (value=initial).
Definition EqRange(a b:list Z)(off lo hi:Z):Prop:=
 forall j,lo<=j<hi->Znth j b 0=Znth(off+j)a 0.
Definition PeriodRange(a:list Z)(lo hi p:Z):Prop:=
 forall j,lo<=j /\ j+p<hi->Znth j a 0=Znth(j+p)a 0.
Definition MinimalPeriodRange(a:list Z)(lo hi p:Z):Prop:=
 forall q,1<=q<p->~PeriodRange a lo hi q.
(* Prefix ties are deliberately unresolved while the scan is incomplete. *)
Definition WeakLexGe(a:list Z)(direction start other stop:Z):Prop:=
 forall q,0<=q /\ start+q<stop /\ other+q<stop->
 (forall j,0<=j<q->Znth(start+j)a 0=Znth(other+j)a 0)->
 direction*Znth(start+q)a 0>=direction*Znth(other+q)a 0.
Definition LexGe(a:list Z)(direction start other:Z):Prop:=
 WeakLexGe a direction start other (Zlength a) /\
 ((forall j,0<=j<Z.min(Zlength a-start)(Zlength a-other)->
  Znth(start+j)a 0=Znth(other+j)a 0)->start<=other).
Definition Scan(a:list Z)(direction len ip jp k p:Z):Prop:=
 0<=ip<=4294967295 /\ -1<=Idx ip<jp /\ 0<=jp<len /\ 1<=k<=p /\
 jp+k<=len /\ p<=len /\ len=Zlength a /\ (jp-Idx ip) mod p=0 /\
 (forall j,1<=j<k->Znth(Idx ip+j)a 0=Znth(jp+j)a 0) /\
 PeriodRange a (Cut ip) (jp+k) p /\
 MinimalPeriodRange a (Cut ip) (jp+k) p /\
 (forall s,0<=s<=jp->WeakLexGe a direction(Cut ip)s(jp+k)) /\
 (forall s,0<=s<Cut ip->LexGe a direction(Cut ip)s).
Definition Suffix(a:list Z)(direction ip p:Z):Prop:=
 0<=ip<=4294967295 /\ 0<=Cut ip<Zlength a /\ 1<=p<=Zlength a-Cut ip /\
 PeriodRange a(Cut ip)(Zlength a)p /\
 MinimalPeriodRange a(Cut ip)(Zlength a)p /\
 (forall s,0<=s<Zlength a->LexGe a direction(Cut ip)s).
Definition Candidate(a:list Z)(ms p:Z):Prop:=
 exists i j pi pj,
 Suffix a 1 i pi /\ Suffix a (-1) j pj /\
 ((Cut j>Cut i /\ ms=j /\ p=pj)\/(Cut j<=Cut i /\ ms=i /\ p=pi)).
Definition Plan(a:list Z)(ms p memory:Z):Prop:=
 exists original_p, Candidate a ms original_p /\
 ((sublist 0(Cut ms)a=sublist original_p(original_p+Cut ms)a /\
   p=original_p /\ memory=Zlength a-p)\/
  (sublist 0(Cut ms)a<>sublist original_p(original_p+Cut ms)a /\
   p=Z.max(Idx ms)(Zlength a-Idx ms-1)+1 /\ memory=0)).
Definition NoEarlier(hay needle:list Z)(off:Z):Prop:=
 forall j,0<=j<off->~substring_at hay needle j.
Definition LastShift(a:list Z)(byte:Z):Z:=snd(fold_left
 (fun state x=>(fst state+1,if Z.eqb x byte then fst state+1 else snd state))a(0,0)).
Definition Prepared(a:list Z)(len:Z)(bits shifts:list Z):Prop:=
 Zlength bits=8 /\ Zlength shifts=256 /\
 (forall byte,0<=byte<256->
  (Z.testbit(Znth(byte/32)bits 0)(byte mod 32)=true<->In byte(sublist 0 len a)) /\
  Znth byte shifts 0=LastShift(sublist 0 len a)byte).
