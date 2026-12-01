Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma array_entry_bounds values i lo hi:
  Forall(fun v=>lo<=v<=hi)values->0<=i<Zlength values->lo<=Znth i values 0<=hi.
Proof.
  intros Hfor Hi;apply(proj1(Forall_forall _ _)Hfor).
  unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma array_replace_forall(P:Z->Prop)values i value:
  Forall P values->P value->Forall P(replace_Znth i value values).
Proof.
  unfold replace_Znth;generalize(Z.to_nat i);induction values as[|x tail IH];intros k Hfor Hvalue;destruct k;cbn[replace_nth];try constructor.
  - exact Hvalue.
  - inversion Hfor;assumption.
  - inversion Hfor;assumption.
  - inversion Hfor;subst;apply IH;assumption.
Qed.
Lemma array_replace_length(values:list Z)(i value:Z):Zlength(replace_Znth i value values)=Zlength values.
Proof.
  unfold replace_Znth;rewrite !Zlength_correct;f_equal.
  generalize(Z.to_nat i);induction values as[|x tail IH];intros k;destruct k;cbn[replace_nth length];try reflexivity.
  f_equal;apply IH.
Qed.
Print Assumptions array_entry_bounds.
Print Assumptions array_replace_forall.
Print Assumptions array_replace_length.

Lemma proof_of_algoveri_edmond_karp_safety_wit_6:algoveri_edmond_karp_safety_wit_6.
Proof.
  unfold algoveri_edmond_karp_safety_wit_6;left;intros.
  match goal with H:BuildState _ _ _ _ _ _ |- _=>pose proof H as[Hlen[Hbounds Hmatrix]]end.
  pose proof(array_entry_bounds ek_matrix_2(Znth i us 0*n_pre+Znth i vs 0)0 100000 Hbounds ltac:(lia))as Hvalue.
  entailer!;nia.
Qed.
Lemma proof_of_algoveri_edmond_karp_safety_wit_37:algoveri_edmond_karp_safety_wit_37.
Proof.
  unfold algoveri_edmond_karp_safety_wit_37;left;intros.
  prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros.
  assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia).
  match goal with H:AugmentState _ _ _ _ _ _ _ _ _ _ _ _ _ |- _=>pose proof H as[[Hlen Hbounds]Hrest]end.
  pose proof(array_entry_bounds ek_current_13(Znth y ek_parents_11 0*n_pre+y)0 200000 Hbounds ltac:(rewrite Hsame;lia))as Hvalue.
  entailer!;nia.
Qed.
Lemma proof_of_algoveri_edmond_karp_safety_wit_40:algoveri_edmond_karp_safety_wit_40.
Proof.
  unfold algoveri_edmond_karp_safety_wit_40;left;intros.
  prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros.
  assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia).
  match goal with H:HalfState _ _ _ _ _ _ _ _ _ _ _ _ _ |- _=>destruct H as[before[Haug Hcurrent]]end.
  pose proof Haug as[[Hlen Hbounds]Hrest].
  assert(Hbefore:0<=MatrixOf n_pre before(ParentOf ek_parents_11 y)y<=200000).
  { unfold MatrixOf,ParentOf;apply array_entry_bounds;[exact Hbounds|nia]. }
  assert(Hnew:Forall(fun v=> -200000<=v<=200000)ek_current_14).
  { rewrite Hcurrent;apply array_replace_forall.
    - apply Forall_forall;intros a Ha;pose proof((proj1(Forall_forall _ _)Hbounds)a Ha)as Ha0;cbv beta in Ha0;lia.
    - lia. }
  assert(Hnewlen:Zlength ek_current_14=n_pre*n_pre).
  { rewrite Hcurrent,array_replace_length;exact Hlen. }
  pose proof(array_entry_bounds ek_current_14(y*n_pre+Znth y ek_parents_11 0)(-200000)200000 Hnew ltac:(rewrite Hsame;lia))as Hvalue.
  entailer!;nia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_safety_wit_6.
Print Assumptions proof_of_algoveri_edmond_karp_safety_wit_37.
Print Assumptions proof_of_algoveri_edmond_karp_safety_wit_40.
