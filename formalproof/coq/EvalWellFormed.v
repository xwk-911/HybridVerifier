From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume StorageConsume HeapWellFormed.
Import ListNotations.
Set Implicit Arguments.
Definition heap_wfb s := forallb is_storage (hopt s) &&
  (isHybrid s || match hopt s with [] => true | _ => false end).
Lemma storage_only_bool hs : forallb is_storage hs = true <-> storage_only hs.
Proof.
  induction hs as [|r hs IH]; cbn; [split; [intro; constructor|intro; reflexivity]|].
  rewrite andb_true_iff,IH; unfold storage_only at 2; rewrite Forall_cons_iff.
  destruct r; cbn; unfold storage_only; intuition discriminate.
Qed.
Lemma heap_wfb_spec s : heap_wfb s = true <-> heap_wf s.
Proof.
  unfold heap_wfb,heap_wf; rewrite andb_true_iff,storage_only_bool.
  destruct (isHybrid s), (hopt s); cbn; intuition discriminate.
Qed.
Definition well_formed_kont (K : kont) : kont := fun out =>
  if heap_wfb (freeze (output_state out)) then K out else (false,output_log out).
Lemma well_formed_kont_keeps K : kont_keeps_log K -> kont_keeps_log (well_formed_kont K).
Proof. intros Keep out v H; unfold well_formed_kont; destruct (heap_wfb (freeze (output_state out))); auto. Qed.
Theorem ceval_sound_wf e pred nl rho mode check s w n log K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (cexpr_vars e) ->
  (mode = Producing -> exists v, cevaluates rho w e v) -> kont_keeps_log K ->
  ceval mode check s e n log K = (true,final) -> log_valid pred nl final ->
  exists rho' out local_final,
    agrees_below n rho rho' /\ n <= next_symbol out /\
    bounded_state (next_symbol out) (output_state out) /\
    below (next_symbol out) (term_vars (output_value out)) /\
    models pred nl rho' (output_state out) w /\ heap_wf (freeze (output_state out)) /\
    cevaluates rho w e (denote rho' (output_value out)) /\
    K out = (true,local_final) /\ log_valid pred nl local_final.
Proof.
  intros Sound Model Wf Bs Be Frame Keep Run Valid.
  assert (ceval mode check s e n log K = ceval mode check s e n log (well_formed_kont K)) as Eq.
  { apply ceval_only_calls_well_formed; [exact Wf|]. intros out Wo.
    unfold well_formed_kont; apply heap_wfb_spec in Wo; rewrite Wo; reflexivity. }
  rewrite Eq in Run.
  destruct (@ceval_sound e pred nl rho mode check s w n log (well_formed_kont K) final
    Sound Model Bs Be Frame (well_formed_kont_keeps Keep) Run Valid)
    as [rho' [out [local_final [Agree [Le [Bstate [Bvalue [M [Eval [Krun V]]]]]]]]]].
  unfold well_formed_kont in Krun; destruct (heap_wfb (freeze (output_state out))) eqn:Bound; [|discriminate].
  apply heap_wfb_spec in Bound; exists rho',out,local_final; tauto.
Qed.
