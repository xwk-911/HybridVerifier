From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS
  PredicateConsume PredicatePrecision ConsumeSplit ConsumeFrame ConditionalConsume
  QuantifiedAssertions QuantifiedControl ResourceProduction ProduceCPS MemoryFrame CallBoundary.
Import ListNotations.
Set Implicit Arguments.

(* Concrete external contract: the callee establishes its postcondition and
   preserves ownership not transferred by the precondition. This is an explicit
   interface assumption for a terminating external call, not source soundness. *)
Definition external_contract pred nl (step : world -> world -> Prop) pre post :=
  forall rho w pc, subperm pc (wperm w) ->
    formula_meaning pred rho [] pre (wmem w) pc ->
    (exists w', step w w') /\
    (forall w', step w w' -> exists pp, call_frame_effect w pc w' /\
      production_meaning pred nl rho w' post pp /\ subperm pp (wperm w') /\
      disjoint pp (subtract_perm (wperm w) pc)).

Definition contract_call pred cert check s pre plan post log Q :=
  consume_assertion pred cert check s pre plan log
    (fun residual local_log => produce_call_post check residual post local_log Q).

Theorem contract_call_keeps_log pred cert check s pre plan post log Q :
  preserves_log Q -> forall v, In v log ->
  In v (snd (contract_call pred cert check s pre plan post log Q)).
Proof.
  intros Keep; apply consume_assertion_keeps_log.
  intros residual local_log; apply produce_call_post_keeps_log,Keep.
Qed.

(* The returned model is a real model after the concrete call effect. In
   particular postcondition branching cannot use stale pre-call NL to make a
   branch-recovery VC vacuous. Argument evaluation and the caller's return
   destination are separate phases, not silently included in this theorem. *)
Theorem contract_call_sound pred nl rho cert check s w w' pre plan post step log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  external_contract pred nl step pre post -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  contract_call pred cert check s pre plan post log Q = (true,final) ->
  log_valid pred nl final -> step w w' ->
  exists out local_log after_log,
    models pred nl rho out w' /\ heap_wf (freeze out) /\
    Q out local_log = (true,after_log) /\
    log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Model Wf Keep Run Valid Step.
  assert (preserves_log (fun residual local_log =>
    produce_call_post check residual post local_log Q)) as KeepPost.
  { intros residual local_log; apply produce_call_post_keeps_log,Keep. }
  destruct (@consume_assertion_sound_wf pred nl rho cert check s w pre plan log
    (fun residual local_log => produce_call_post check residual post local_log Q)
    final Sound Policy Model Wf KeepPost Run Valid)
    as [pc [residual [post_log [post_final [Sub [Pre [Frame [Wfr [PostRun [Vl Vf]]]]]]]]]].
  destruct (Contract rho w pc Sub Pre) as [Terminates Outcomes].
  destruct (Outcomes w' Step) as [pp [Effect [Post [Subp Disjoint]]]].
  destruct (@produce_call_post_sound pred nl rho check residual w pc w' post pp post_log Q post_final
    Sound Local Effect Frame Wfr Post Subp Disjoint Keep PostRun Vf)
    as [po [Subo [out [pout [local_log [after_log [Mout [Wfo [Heap [Join [K [Vlocal Vafter]]]]]]]]]]]].
  exists out,local_log,after_log; tauto.
Qed.

(* An accepted call does not merely prove properties conditional on a possibly
   empty external step relation: a permitted concrete result also exists. *)
Theorem contract_call_has_result pred nl rho cert check s w pre plan post step log Q final :
  symcheck_sound check -> policy_sound pred cert ->
  external_contract pred nl step pre post -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  contract_call pred cert check s pre plan post log Q = (true,final) ->
  log_valid pred nl final -> exists w', step w w'.
Proof.
  intros Sound Policy Contract Model Wf Keep Run Valid.
  assert (preserves_log (fun residual local_log =>
    produce_call_post check residual post local_log Q)) as KeepPost.
  { intros residual local_log; apply produce_call_post_keeps_log,Keep. }
  destruct (@consume_assertion_sound_wf pred nl rho cert check s w pre plan log
    (fun residual local_log => produce_call_post check residual post local_log Q)
    final Sound Policy Model Wf KeepPost Run Valid)
    as [pc [residual [post_log [post_final [Sub [Pre Rest]]]]]].
  exact (proj1 (Contract rho w pc Sub Pre)).
Qed.

(* The result-specific form permits the return symbol to be interpreted by the
   actual callee result. It assumes only the concrete callee contract for that
   result, not that every valuation is a possible return value. *)
Definition external_result pred nl rho pre post w w' := forall pc,
  subperm pc (wperm w) -> formula_meaning pred rho [] pre (wmem w) pc ->
  exists pp, call_frame_effect w pc w' /\ production_meaning pred nl rho w' post pp /\
    subperm pp (wperm w') /\ disjoint pp (subtract_perm (wperm w) pc).

Theorem contract_call_at_result_sound pred nl rho cert check s w w' pre plan post log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  external_result pred nl rho pre post w w' -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  contract_call pred cert check s pre plan post log Q = (true,final) ->
  log_valid pred nl final ->
  exists out local_log after_log,
    models pred nl rho out w' /\ heap_wf (freeze out) /\
    Q out local_log = (true,after_log) /\
    log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Model Wf Keep Run Valid.
  assert (preserves_log (fun residual local_log =>
    produce_call_post check residual post local_log Q)) as KeepPost.
  { intros residual local_log; apply produce_call_post_keeps_log,Keep. }
  destruct (@consume_assertion_sound_wf pred nl rho cert check s w pre plan log
    (fun residual local_log => produce_call_post check residual post local_log Q)
    final Sound Policy Model Wf KeepPost Run Valid)
    as [pc [residual [post_log [post_final [Sub [Pre [Frame [Wfr [PostRun [Vl Vf]]]]]]]]]].
  destruct (Contract pc Sub Pre) as [pp [Effect [Post [Subp Disjoint]]]].
  destruct (@produce_call_post_sound pred nl rho check residual w pc w' post pp post_log Q post_final
    Sound Local Effect Frame Wfr Post Subp Disjoint Keep PostRun Vf)
    as [po [Subo [out [pout [local_log [after_log [Mout [Wfo [Heap [Join [K [Vlocal Vafter]]]]]]]]]]]].
  exists out,local_log,after_log; tauto.
Qed.

Lemma contract_call_precondition pred nl rho cert check s w pre plan post log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  contract_call pred cert check s pre plan post log Q = (true,final) -> log_valid pred nl final ->
  exists pc, subperm pc (wperm w) /\ formula_meaning pred rho [] pre (wmem w) pc.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  assert (preserves_log (fun residual local_log =>
    produce_call_post check residual post local_log Q)) as KeepPost.
  { intros residual local_log; apply produce_call_post_keeps_log,Keep. }
  destruct (@consume_assertion_sound_wf pred nl rho cert check s w pre plan log
    (fun residual local_log => produce_call_post check residual post local_log Q)
    final Sound Policy Model Wf KeepPost Run Valid)
    as [pc [residual [post_log [post_final [Sub [Pre Rest]]]]]].
  exists pc; tauto.
Qed.
