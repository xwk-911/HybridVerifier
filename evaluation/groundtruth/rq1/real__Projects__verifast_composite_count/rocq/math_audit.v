Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbench.Projects.verifast_composite_count.rocq Require Import spec_lib.
Local Open Scope Z_scope.
Lemma size_nonnegative:forall t,0<=Size t.
Proof. induction t;cbn[Size];lia. Qed.
Lemma total_at_least:forall c amount,amount<=Total c amount.
Proof.
 induction c as[|outer IH id sibling|outer IH id sibling];intros amount;cbn[Total];try lia;
 pose proof(size_nonnegative sibling);specialize(IH(1+amount+Size sibling));lia.
Qed.
Lemma fits_parent:forall c amount,c<>Top->Fits c amount->Fits(Outer c)(1+amount+Size(Sibling c)).
Proof.
 intros c amount Hnon Hfit;destruct c as[|outer id sibling|outer id sibling];try contradiction;
 unfold Fits in *;cbn[Outer Sibling Total]in *;destruct Hfit as[Hpositive Hwhole];split;
 try exact Hwhole;pose proof(size_nonnegative sibling);lia.
Qed.
Lemma next_count_bound:forall c amount,c<>Top->Fits c amount->0<=1+amount+Size(Sibling c)<=10000.
Proof.
 intros c amount Hnon Hfit;pose proof(fits_parent c amount Hnon Hfit)as H;
 unfold Fits in H;pose proof(total_at_least(Outer c)(1+amount+Size(Sibling c)));lia.
Qed.
Lemma count_path_length:forall c amount,Zlength(CountPath c amount)=Depth c+1.
Proof. induction c;intros amount;cbn[CountPath Depth];rewrite Zlength_cons;try rewrite IHc;try rewrite Zlength_nil;lia. Qed.
Lemma count_path_nonempty:forall c amount,CountPath c amount<>nil.
Proof. destruct c;intros;discriminate. Qed.
Lemma last_cons_nonempty:forall(x:Z)(xs:list Z),xs<>nil->last(x::xs)0=last xs 0.
Proof. intros x xs H;destruct xs;[contradiction|reflexivity]. Qed.
Lemma count_path_last:forall c amount,last(CountPath c amount)0=Total c amount.
Proof.
 induction c;intros amount;cbn[CountPath Total];try reflexivity;
 rewrite last_cons_nonempty by apply count_path_nonempty;apply IHc.
Qed.
Print Assumptions size_nonnegative.
Print Assumptions total_at_least.
Print Assumptions fits_parent.
Print Assumptions next_count_bound.
Print Assumptions count_path_length.
Print Assumptions count_path_nonempty.
Print Assumptions last_cons_nonempty.
Print Assumptions count_path_last.
