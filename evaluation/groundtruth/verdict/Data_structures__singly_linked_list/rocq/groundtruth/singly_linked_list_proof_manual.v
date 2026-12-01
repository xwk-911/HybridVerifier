Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From PVbench.Data_structures.singly_linked_list.rocq.groundtruth Require Import singly_linked_list_goal.
From PVbench.Data_structures.singly_linked_list.rocq.groundtruth Require Import singly_linked_list_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import PVbench.Data_structures.singly_linked_list.rocq.groundtruth.proof_lib.
Local Open Scope sac.


Lemma proof_of_length_safety_wit_2 : length_safety_wit_2.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  split_pures.
  - dump_pre_spatial.
    pose proof PreH5 as Hlen.
    rewrite PreH1 in Hlen.
    rewrite PreH4 in Hlen.
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    rewrite PreH2.
    pose proof Zlength_nonneg l1.
    pose proof Zlength_nonneg l3.
    lia.
  - dump_pre_spatial.
    rewrite PreH2.
    pose proof Zlength_nonneg l1.
    lia.
Qed.

Lemma proof_of_length_entail_wit_1 : length_entail_wit_1.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  Exists nil l.
  split_pure_spatial.
  - simpl sllseg.
    split_pure_spatial.
    + cancel (sll p_pre l).
    + dump_pre_spatial.
      reflexivity.
  - split_pures.
    + dump_pre_spatial.
      simpl.
      reflexivity.
    + dump_pre_spatial.
      exact PreH1.
    + dump_pre_spatial.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_length_entail_wit_3 : length_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst l2_2.
  Exists (l1_2 ++ (pdata :: nil))%list l3.
  split_pure_spatial.
  - sep_apply (sllseg_len1 p pdata pnext); [ | easy ].
    sep_apply (sllseg_sllseg p_pre p pnext l1_2 (pdata :: nil)%list).
    cancel.
  - split_pures.
    + dump_pre_spatial.
      rewrite <- app_assoc.
      simpl.
      exact PreH1.
    + dump_pre_spatial.
      exact PreH5.
    + dump_pre_spatial.
      rewrite PreH2.
      rewrite Zlength_app.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
Qed.

Lemma proof_of_length_return_wit_1 : length_return_wit_1.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  subst p.
  sep_apply (sll_zero 0 l2); [ | reflexivity ].
  Intros_p Hl2.
  rewrite Hl2 in PreH1.
  rewrite app_nil_r in PreH1.
  subst l.
  split_pure_spatial.
  - apply sllseg_0_sll.
  - dump_pre_spatial.
    rewrite PreH3.
    reflexivity.
Qed.

Lemma proof_of_reverse_entail_wit_1 : reverse_entail_wit_1.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  Exists nil l.
  split_pure_spatial.
  - simpl sll.
    split_pure_spatial.
    + cancel (sll p_pre l).
    + dump_pre_spatial.
      reflexivity.
  - dump_pre_spatial.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_reverse_entail_wit_3 : reverse_entail_wit_3.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  Exists (vdata :: l1_2) l2_new.
  split_pure_spatial.
  - cancel (sll vnext l2_new).
    simpl sll.
    Exists w.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      exact PreH2.
  - dump_pre_spatial.
    subst l2_2.
    simpl.
    rewrite <- app_assoc.
    simpl.
    exact PreH1.
Qed.

Lemma proof_of_reverse_return_wit_1 : reverse_return_wit_1.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  sep_apply (sll_zero v l2); [ | tauto ].
  Intros_p Hl2.
  rewrite Hl2 in PreH1.
  rewrite app_nil_r in PreH1.
  subst l.
  rewrite rev_involutive.
  cancel (sll w l1).
Qed.

Lemma proof_of_append_entail_wit_2 : append_entail_wit_2.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  Exists xn.
  Exists nil.
  Exists a.
  Exists l1n.
  split_pure_spatial.
  - cancel ((&((x_pre)  # "list" ->ₛ "data")) # Int  |-> a).
    cancel ((&((x_pre)  # "list" ->ₛ "next")) # Ptr  |-> xn).
    cancel (sll xn l1n).
    cancel (sll y_pre l2).
    simpl sllseg.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      reflexivity.
  - split_pures.
    + dump_pre_spatial.
      simpl.
      symmetry.
      exact PreH2.
    + dump_pre_spatial.
      exact PreH1.
    + dump_pre_spatial.
      exact PreH1.
    + dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_append_entail_wit_4 : append_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst t_next_2 l1b_2.
  Exists unext.
  Exists (l1a_2 ++ (t_data_2 :: nil))%list.
  Exists udata.
  Exists l1b_new.
  split_pure_spatial.
  - sep_apply (sllseg_len1 t t_data_2 u); [ | tauto ].
    sep_apply (sllseg_sllseg x_pre).
    cancel.
  - split_pures.
    + dump_pre_spatial.
      rewrite <- app_assoc.
      simpl.
      exact PreH1.
    + dump_pre_spatial.
      exact PreH5.
    + dump_pre_spatial.
      exact PreH4.
    + dump_pre_spatial.
      reflexivity.
Qed.

Lemma proof_of_append_return_wit_2 : append_return_wit_2.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply (sll_zero 0 l1); [ | reflexivity ].
  Intros_p Hl1.
  rewrite Hl1 in *.
  subst l1.
  simpl.
  cancel (sll y_pre l2).
Qed.

Lemma proof_of_append_return_wit_1 : append_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst t_next.
  sep_apply (sll_zero u l1b); [ | tauto ].
  Intros_p Hl1b.
  rewrite Hl1b in *.
  sep_apply (sllseg_len1 t t_data y_pre); [ | tauto ].
  sep_apply (sllseg_sll t y_pre (t_data :: nil)%list l2).
  sep_apply (sllseg_sll x_pre t l1a (t_data :: l2)).
  subst l1.
  rewrite <- app_assoc.
  simpl.
  cancel.
Qed.
