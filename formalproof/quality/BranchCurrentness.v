From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame
  CallBoundary Expressions ConditionalEval SourceExec.
Import ListNotations.
Set Implicit Arguments.

(* Archived row175, mergeable-list point2, fragment+branches+paths, p4:
   native LOCAL h2 -> h2_577_addr, store(...,v_578_free,...), v_578_free=0.
   The accepted English says "h2 is nonnull on this path". Logical slot1
   below abstracts that unescaped local. It is not a C byte layout theorem,
   an English parser, or a proof that the actual void call matches this frame. *)
Definition current_h2_nonnull (w : world) :=
  exists value, wmem w 1 = Some (1,Some value) /\ value <> 0.
Definition null_local_world :=
  World (fun a => if Nat.eq_dec a 1 then Some (1,Some 0) else None)
    (fun a => a=1) (fun x => if Nat.eq_dec x 0 then Some 1 else None).
Definition null_local_state := State
  (Snapshot true [] [Storage (Cell (Lit 1) 1 (Some (Lit 0)))] []
    [(0,Lit 1)] [sprop_eq (Sym 578) (Lit 0)]) [].
Definition zero_valuation : valuation := fun _ => 0.
Definition branch_no_pred : pred_interpretation := fun _ _ => emp.
Definition nonnull_atom := NLAtom 900 [].
Definition branch_nl : nl_interpretation := fun _ _ w => current_h2_nonnull w.

Theorem stored_null_refutes_current_nonnull w :
  wmem w 1 = Some (1,Some 0) -> ~current_h2_nonnull w.
Proof. intros Null [value [Value Nonzero]]; rewrite Null in Value; inversion Value; subst; contradiction. Qed.

Theorem archived_null_slice_is_satisfiable :
  models branch_no_pred branch_nl zero_valuation null_local_state null_local_world.
Proof.
  unfold models,snapshot_models,null_local_state; cbn.
  split.
  - exists (fun a=>a=1); split; [intros a H; exact H|].
    exists (fun a=>a=1),(fun _=>False); split.
    + intros a _ Impossible; exact Impossible.
    + split; [intro a; cbn; tauto|]. split.
      * unfold data_at; cbn; split; [lia|]. split; [reflexivity|intro a; tauto].
      * unfold emp,empty; tauto.
  - split; [constructor|]. split.
    + constructor; [reflexivity|constructor].
    + split; [constructor; [reflexivity|constructor]|constructor].
Qed.

Theorem accepted_nonnull_clause_falsifies_this_slice :
  ~ models branch_no_pred branch_nl zero_valuation
      (with_eta null_local_state [nonnull_atom]) null_local_world.
Proof.
  intros [_ [_ [_ [_ Clauses]]]]. inversion Clauses as [|? ? Claim _]; subst.
  apply (@stored_null_refutes_current_nonnull null_local_world); [reflexivity|exact Claim].
Qed.

Definition archived_nonnull_vc :=
  HVC 188 (freeze null_local_state) (fun _ w => current_h2_nonnull w).
Theorem archived_nonnull_goal_is_not_valid :
  ~vc_valid branch_no_pred branch_nl archived_nonnull_vc.
Proof.
  intro Valid; pose proof (Valid zero_valuation null_local_world
    archived_null_slice_is_satisfiable) as Claim.
  apply (@stored_null_refutes_current_nonnull null_local_world); [reflexivity|exact Claim].
Qed.

Theorem framed_call_keeps_null_local before consumed after :
  wmem before 1 = Some (1,Some 0) -> wperm before 1 -> ~consumed 1 ->
  call_frame_effect before consumed after -> wmem after 1 = Some (1,Some 0).
Proof.
  intros Null Owned NotConsumed Frame.
  pose proof (call_frame_memory Frame (conj Owned NotConsumed)) as Equal.
  rewrite <-Equal; exact Null.
Qed.

Theorem framed_call_cannot_create_nonnull before consumed after :
  wmem before 1 = Some (1,Some 0) -> wperm before 1 -> ~consumed 1 ->
  call_frame_effect before consumed after -> ~current_h2_nonnull after.
Proof. intros; apply stored_null_refutes_current_nonnull; eapply framed_call_keeps_null_local; eauto. Qed.

Theorem null_symbol_cannot_select_nonnull rho :
  rho 578 = 0 -> ~prop_meaning (truthy (Sym 578)) rho.
Proof. cbn; intros Zero Nonzero; apply Nonzero; exact Zero. Qed.

Theorem null_source_guard_executes_else rho w yes :
  source_runs rho w (SIf (CAtom (EValue (Lit 0))) yes SSkip) w.
Proof. apply Run_if_false; [constructor; constructor|constructor]. Qed.

Theorem null_source_guard_has_no_true_value rho w value :
  cevaluates rho w (CAtom (EValue (Lit 0))) value -> value=0.
Proof.
  intro Eval; eapply cevaluates_deterministic; [exact Eval|constructor; constructor].
Qed.

Print Assumptions stored_null_refutes_current_nonnull.
Print Assumptions archived_null_slice_is_satisfiable.
Print Assumptions accepted_nonnull_clause_falsifies_this_slice.
Print Assumptions archived_nonnull_goal_is_not_valid.
Print Assumptions framed_call_keeps_null_local.
Print Assumptions framed_call_cannot_create_nonnull.
Print Assumptions null_symbol_cannot_select_nonnull.
Print Assumptions null_source_guard_executes_else.
Print Assumptions null_source_guard_has_no_true_value.
