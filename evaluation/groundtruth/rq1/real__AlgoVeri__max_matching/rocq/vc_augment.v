Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import helper_lib array_lemmas augment_array.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_algoveri_max_matching_entail_wit_24:algoveri_max_matching_entail_wit_24.
Proof.
  unfold algoveri_max_matching_entail_wit_24;right;intros.
  pose proof PreH18 as[Hmatrix[Hmax Hrest]].
  pose proof(augment_read _ _ _ _ _ _ _ _ _ _ (proj1 Hmax)PreH21 ltac:(lia))as[Hbounds[Hparent Hunique]].
  entailer!;tauto.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_28:algoveri_max_matching_entail_wit_28.
Proof.
  unfold algoveri_max_matching_entail_wit_28;right;intros.
  pose proof(augment_store _ _ _ _ _ _ _ _ _ _ PreH22 ltac:(lia))as Hstore.
  destruct(augment_self _ _ _ _ _ _ _ _ _ _ PreH22)as[Hself Hlast].
  Exists(DropLast mm_pending_37_2)(PushDone mm_pending_37_2 mm_done_38_2)
    result_2 left_2(LastRight mm_path_36)top_2.
  unfold Vertex in Hlast;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_29:algoveri_max_matching_entail_wit_29.
Proof.
  unfold algoveri_max_matching_entail_wit_29;right;intros.
  pose proof(augment_finished _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PreH18 PreH21 PreH1)as Hfinished.
  entailer!.
Qed.

Print Assumptions proof_of_algoveri_max_matching_entail_wit_24.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_28.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_29.
