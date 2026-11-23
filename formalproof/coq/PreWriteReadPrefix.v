From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
  Expressions BranchCPS ConditionalEval PredicateConsume ProductionBinders HeapWellFormed EvalWellFormed
  WriteCPS AssignmentCPS MemoryFrame HybridEffects DelayedFrameRetention.
Import ListNotations.
Set Implicit Arguments.

(* This is the actual address-then-value CPS prefix of exec_assignment. It
   stops before write_cps: evaluating an address may itself read memory and
   introduce fresh observations. Neither the write nor a POST NL update is
   part of the frozen prefix. BranchCPS still checks every alternative. *)
Definition assignment_read_prefix check s lhs rhs n log
    (K : answer -> answer -> bool * list hybrid_vc) :=
  addr_cps check s lhs n log (fun a =>
    ceval Executing check (output_state a) rhs (next_symbol a) (output_log a)
      (K a)).

Definition prefix_keeps_log (K : answer -> answer -> bool * list hybrid_vc) :=
  forall a, kont_keeps_log (K a).

Theorem assignment_uses_this_read_prefix pred check upd code loc s lhs rhs T n log Q :
  exec_assignment pred check upd code loc s lhs rhs T n log Q =
  assignment_read_prefix check s lhs rhs n log (fun a v =>
    write_cps pred check upd code s (output_state v)
      (WriteEvent loc (output_value a) T (output_value v))
      (output_log v) (Q (next_symbol v))).
Proof. reflexivity. Qed.

Theorem assignment_read_prefix_keeps_log check s lhs rhs n log K vc :
  prefix_keeps_log K -> In vc log ->
  In vc (snd (assignment_read_prefix check s lhs rhs n log K)).
Proof.
  intros Keep Member; unfold assignment_read_prefix.
  apply addr_keeps_log; [|exact Member].
  intros a v InLog; apply ceval_keeps_log; [apply Keep|exact InLog].
Qed.

(* The cut valuation extends the entry valuation; it is NOT an arbitrary
   existential chosen later to make a separation formula true. The concrete
   world w is shared by the entry, address prefix and value prefix. *)
Theorem assignment_read_prefix_sound pred nl rho check s w lhs rhs n log K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (lvalue_vars lhs) -> below n (cexpr_vars rhs) ->
  prefix_keeps_log K ->
  assignment_read_prefix check s lhs rhs n log K = (true,final) ->
  log_valid pred nl final ->
  exists rho' a v local_final,
    agrees_below n rho rho' /\ n <= next_symbol v /\
    bounded_state (next_symbol v) (output_state v) /\
    below (next_symbol v) (term_vars (output_value a)) /\
    below (next_symbol v) (term_vars (output_value v)) /\
    models pred nl rho' (output_state v) w /\ heap_wf (freeze (output_state v)) /\
    addresses rho w lhs (denote rho' (output_value a)) /\
    cevaluates rho w rhs (denote rho' (output_value v)) /\
    K a v = (true,local_final) /\ log_valid pred nl local_final.
Proof.
  intros Sound Model Wf Bound Lhs Rhs Keep Run Valid.
  unfold assignment_read_prefix in Run.
  assert (kont_keeps_log (fun a =>
    ceval Executing check (output_state a) rhs (next_symbol a) (output_log a) (K a))) as OuterKeep.
  { intros a vc Member; apply ceval_keeps_log; [apply Keep|exact Member]. }
  destruct (@addr_sound pred nl rho check s w lhs n log _ final
    Sound Model Wf Bound Lhs OuterKeep Run Valid)
    as (rho1 & a & done1 & Agree1 & Le1 & Bound1 & Value1 & Model1 & Wf1 & Addr & Run1 & Valid1).
  assert (below (next_symbol a) (cexpr_vars rhs)) as Rhs1 by (eapply below_mono; eauto).
  destruct (@ceval_sound_wf rhs pred nl rho1 Executing check (output_state a) w
    (next_symbol a) (output_log a) (K a) done1 Sound Model1 Wf1 Bound1 Rhs1
    ltac:(discriminate) (Keep a) Run1 Valid1)
    as (rho2 & v & done2 & Agree2 & Le2 & Bound2 & Value2 & Model2 & Wf2 & Eval & Run2 & Valid2).
  assert (denote rho1 (output_value a) = denote rho2 (output_value a)) as AddressStable.
  { apply term_agree; intros x Member; symmetry; apply Agree2, Value1, Member. }
  exists rho2,a,v,done2.
  split; [intros x Old; transitivity (rho1 x); [apply Agree2|apply Agree1]; lia|].
  split; [lia|]. split; [exact Bound2|].
  split; [eapply below_mono; eauto|]. split; [exact Value2|].
  split; [exact Model2|]. split; [exact Wf2|].
  split; [rewrite <- AddressStable; exact Addr|].
  split; [|auto].
  eapply cevaluates_agree; [|exact Eval].
  intros x Member; apply Agree1, Rhs, Member.
Qed.

Definition prefix_retention_vc loc origin pred r events retained v :=
  retention_vc loc (freeze (output_state v)) origin pred r events retained.

Definition assignment_prefix_retention check s lhs rhs n log loc origin pred r events retained
    (K : answer -> answer -> list hybrid_vc -> bool * list hybrid_vc) :=
  assignment_read_prefix check s lhs rhs n log (fun a v =>
    K a v (prefix_retention_vc loc origin pred r events retained v :: output_log v)).

Definition prefix_retention_keeps_log
    (K : answer -> answer -> list hybrid_vc -> bool * list hybrid_vc) :=
  forall a v log vc, In vc log -> In vc (snd (K a v log)).

Theorem prefix_retention_has_prewrite_antecedent loc origin pred r events retained v :
  antecedent (prefix_retention_vc loc origin pred r events retained v) = freeze (output_state v).
Proof. reflexivity. Qed.

Theorem prefix_retention_keeps_incoming_vcs check s lhs rhs n log loc origin pred r events retained K vc :
  prefix_retention_keeps_log K -> In vc log ->
  In vc (snd (assignment_prefix_retention check s lhs rhs n log loc origin pred r events retained K)).
Proof.
  intros Keep Member; unfold assignment_prefix_retention.
  apply assignment_read_prefix_keeps_log; [|exact Member].
  intros a v u InLog; apply Keep; cbn; auto.
Qed.

Theorem prefix_retention_cannot_hide_invalid_incoming_vc check s lhs rhs n log loc origin pred nl r events retained K vc :
  prefix_retention_keeps_log K -> In vc log -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (assignment_prefix_retention check s lhs rhs n log loc origin pred r events retained K)).
Proof.
  intros Keep Member Invalid Valid; apply Invalid.
  apply Forall_forall with (x:=vc) in Valid; [exact Valid|].
  eapply prefix_retention_keeps_incoming_vcs; eauto.
Qed.

(* Extract the cut AND the retention obligation from the same successful
   continuation. The proof uses final log validity to recover all prefix read
   checks. It does not assume that a generated POST NL proves those checks. *)
Theorem prefix_retention_sound_cut pred nl rho check s w lhs rhs n log loc origin r events retained K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (lvalue_vars lhs) -> below n (cexpr_vars rhs) ->
  prefix_retention_keeps_log K ->
  assignment_prefix_retention check s lhs rhs n log loc origin pred r events retained K = (true,final) ->
  log_valid pred nl final ->
  exists rho' a v local_final,
    agrees_below n rho rho' /\ n <= next_symbol v /\
    bounded_state (next_symbol v) (output_state v) /\
    below (next_symbol v) (term_vars (output_value a)) /\
    below (next_symbol v) (term_vars (output_value v)) /\
    models pred nl rho' (output_state v) w /\ heap_wf (freeze (output_state v)) /\
    addresses rho w lhs (denote rho' (output_value a)) /\
    cevaluates rho w rhs (denote rho' (output_value v)) /\
    K a v (prefix_retention_vc loc origin pred r events retained v :: output_log v) = (true,local_final) /\
    log_valid pred nl local_final /\
    retention_goal origin pred rho' r events retained w.
Proof.
  intros Sound Model Wf Bound Lhs Rhs Keep Run Valid.
  unfold assignment_prefix_retention in Run.
  assert (prefix_keeps_log (fun a v => K a v
    (prefix_retention_vc loc origin pred r events retained v :: output_log v))) as Keep1.
  { intros a v vc Member; apply Keep; cbn; auto. }
  destruct (@assignment_read_prefix_sound pred nl rho check s w lhs rhs n log _ final
    Sound Model Wf Bound Lhs Rhs Keep1 Run Valid)
    as (rho' & a & v & done & Agree & Le & Bs & Ba & Bv & M & Hw & Addr & Eval & End & Good).
  exists rho',a,v,done.
  split; [exact Agree|]. split; [exact Le|]. split; [exact Bs|].
  split; [exact Ba|]. split; [exact Bv|]. split; [exact M|].
  split; [exact Hw|]. split; [exact Addr|]. split; [exact Eval|].
  split; [exact End|]. split; [exact Good|].
  assert (In (prefix_retention_vc loc origin pred r events retained v) done) as Member.
  { pose proof (Keep a v (prefix_retention_vc loc origin pred r events retained v :: output_log v)
      (prefix_retention_vc loc origin pred r events retained v)
      (or_introl eq_refl)) as InFinal; rewrite End in InFinal; exact InFinal. }
  apply Forall_forall with (x:=prefix_retention_vc loc origin pred r events retained v) in Good;
    [exact (Good rho' w M)|exact Member].
Qed.

(* These effects and the current symbolic state must be derived from actual
   execution under the CUT valuation, including every later write/free/call.
   Native representation/footprint correspondence is still an explicit
   implementation obligation; this theorem does not certify a C snapshot. *)
Theorem prewrite_retention_restores_under_cut_binding origin pred rho r events retained w after current :
  predicates_local pred -> traced_frame events w after ->
  retained = h (freeze current) ->
  retention_goal origin pred rho r events retained w ->
  symbolic_models pred rho (freeze current) after ->
  symbolic_models pred rho (freeze (restore_retained origin r current)) after.
Proof.
  intros Local Trace Retained Goal Current; subst retained.
  destruct origin; [eapply restore_owned_from_all_effects|eapply restore_observed_from_all_effects]; eauto.
Qed.

Theorem prewrite_candidate_binding_cannot_be_rechosen pred rho rho' n r m p :
  below n (resource_vars r) -> agrees_below n rho rho' ->
  (resource_meaning pred rho r m p <-> resource_meaning pred rho' r m p).
Proof. intros Scoped Agree; apply resource_agree; intros x Member; symmetry; apply Agree, Scoped, Member. Qed.

Theorem prewrite_value_is_actual rhs rho w rho' v actual :
  cevaluates rho w rhs (denote rho' (output_value v)) ->
  cevaluates rho w rhs actual -> denote rho' (output_value v) = actual.
Proof. intros Prefix Actual; eapply cevaluates_deterministic; eauto. Qed.

Theorem prewrite_goal_binding_cannot_be_rechosen rho rho' n goal :
  below n (prop_vars goal) -> agrees_below n rho rho' ->
  (prop_meaning goal rho <-> prop_meaning goal rho').
Proof. intros Scoped Agree; apply prop_stable; intros x Member; symmetry; apply Agree, Scoped, Member. Qed.

Theorem prewrite_later_target_write_blocks_retention origin pred rho a T old events suffix retained w :
  ~ retention_goal origin pred rho (Storage (Cell a T (Some old)))
      (events ++ Wrote (denote rho a) :: suffix) retained w.
Proof.
  intro Goal.
  assert (exists p, resource_meaning pred rho (Storage (Cell a T (Some old))) (wmem w) p /\
    (forall b, p b -> events_preserve (events ++ Wrote (denote rho a) :: suffix) b)) as Candidate.
  { destruct origin; cbn [retention_goal] in Goal.
    - destruct Goal as [p [_ [Resource [Away _]]]]; exists p; auto.
    - destruct Goal as [p [_ [Resource Away]]]; exists p; auto. }
  destruct Candidate as [p [[_ [_ Shape]] Away]].
  eapply later_write_forbids_old_resource; [apply Shape; reflexivity|exact Away].
Qed.

Print Assumptions assignment_uses_this_read_prefix.
Print Assumptions assignment_read_prefix_keeps_log.
Print Assumptions assignment_read_prefix_sound.
Print Assumptions prefix_retention_has_prewrite_antecedent.
Print Assumptions prefix_retention_keeps_incoming_vcs.
Print Assumptions prefix_retention_cannot_hide_invalid_incoming_vc.
Print Assumptions prefix_retention_sound_cut.
Print Assumptions prewrite_retention_restores_under_cut_binding.
Print Assumptions prewrite_candidate_binding_cannot_be_rechosen.
Print Assumptions prewrite_value_is_actual.
Print Assumptions prewrite_goal_binding_cannot_be_rechosen.
Print Assumptions prewrite_later_target_write_blocks_retention.
