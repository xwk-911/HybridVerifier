Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Import entry_lemmas vc_rotations.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.missing_i.

Lemma proof_of_algoveri_llrbt_insert_entail_wit_1:algoveri_llrbt_insert_entail_wit_1.
Proof. unfold algoveri_llrbt_insert_entail_wit_1;left;intros.
 rewrite built_zero,count_empty;cbn[Root HeapTree];entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_insert_entail_wit_2:algoveri_llrbt_insert_entail_wit_2.
Proof. unfold algoveri_llrbt_insert_entail_wit_2;left;intros.
 rewrite !advance_count in *;subst retval.
 rewrite(heap_open nodes_pre (Insert(Built keys i)(Znth i keys 0)(Count(Built keys i))) (insert_present _ _ _)).
 unfold NodeFields;Intros;entailer!;try apply insert_present;lia.
Qed.
Lemma proof_of_algoveri_llrbt_insert_entail_wit_3:algoveri_llrbt_insert_entail_wit_3.
Proof. unfold algoveri_llrbt_insert_entail_wit_3;right;intros.
 rewrite built_step by lia;rewrite !count_blacken,root_blacken;subst root.
 remember(Insert(Built keys i)(Znth i keys 0)(Count(Built keys i)))as current in *.
 destruct current as[|j k c l r];[contradiction|].
 cbn[Blacken SetColor Root Key Color Left Right HeapTree]in *;unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_insert_entail_wit_4:algoveri_llrbt_insert_entail_wit_4.
Proof. unfold algoveri_llrbt_insert_entail_wit_4;left;intros.
 assert(Hend:Built keys i=Build keys)by(apply built_end;lia).
 rewrite Hend in *;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_insert_entail_wit_5:algoveri_llrbt_insert_entail_wit_5.
Proof. unfold algoveri_llrbt_insert_entail_wit_5;left;intros.
 rewrite !advance_count in *;subst retval.
 rewrite(heap_open nodes_pre (Insert(Build keys)val_pre(Count(Build keys))) (insert_present _ _ _)).
 unfold NodeFields;Intros;entailer!;try apply insert_present;lia.
Qed.
Lemma proof_of_algoveri_llrbt_insert_entail_wit_6:algoveri_llrbt_insert_entail_wit_6.
Proof. unfold algoveri_llrbt_insert_entail_wit_6;right;intros.
 pose proof(final_correct keys val_pre)as[Hr[Hll Hc]].
 unfold Final in *;rewrite ?count_blacken,?root_blacken in *;subst root.
 remember(Insert(Build keys)val_pre(Count(Build keys)))as current in *.
 destruct current as[|j k c l r];[contradiction|].
 cbn[Blacken SetColor Root Key Color Left Right HeapTree]in *;unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_insert_return_wit_1:algoveri_llrbt_insert_return_wit_1.
Proof. unfold algoveri_llrbt_insert_return_wit_1;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_1:algoveri_llrbt_insert_partial_solve_wit_1.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_1;intros.
 sep_apply(IntArray.full_split_to_missing_i a_pre i n_pre keys 0 ltac:(lia));entailer!.
Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_2_pure:algoveri_llrbt_insert_partial_solve_wit_2_pure.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_2_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_2:algoveri_llrbt_insert_partial_solve_wit_2.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_2,algoveri_llrbt_insert_partial_solve_wit_2_aux;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_3_pure:algoveri_llrbt_insert_partial_solve_wit_3_pure.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_3_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_3:algoveri_llrbt_insert_partial_solve_wit_3.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_3,algoveri_llrbt_insert_partial_solve_wit_3_aux;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_4_pure:algoveri_llrbt_insert_partial_solve_wit_4_pure.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_4_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_insert_partial_solve_wit_4:algoveri_llrbt_insert_partial_solve_wit_4.
Proof. unfold algoveri_llrbt_insert_partial_solve_wit_4,algoveri_llrbt_insert_partial_solve_wit_4_aux;intros;subst len;entailer!;lia. Qed.
