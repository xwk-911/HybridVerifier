From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds
  MemoryFrame WriteCPS WriteBounds CallBoundary ReturnCall FreshCall ConsumeBounds CallBounds
  Instantiation ContractInstantiation.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TemplateCall NLFootprintSupport ProjectedCallRelation.
From HybridQCP Require Import CheckedProjectedUpdate ProjectedUpdaterSupport.
Definition checked_projected_template_return demand pred check upd code before event (next : nat) returned log Q :=
  write_cps pred check empty_write_updater code returned returned (return_write event) log
    (fun written ll => checked_projected_update demand upd code before event written ll(Q next)).
Lemma checked_projected_template_return_keeps demand pred check upd code before event next returned log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (checked_projected_template_return demand pred check upd code before event next returned log Q)).
Proof. intros Keep; apply write_cps_keeps_log; intros st lt v H; apply checked_projected_update_keeps; [apply Keep|exact H]. Qed.
Theorem checked_projected_template_return_sound demand frame pred nl rho check upd code before event next returned w middle impl log Q final :
  symcheck_sound check -> predicates_local pred -> nl_demand_sound nl demand -> call_updater_sound pred nl (interpreted_call impl) upd ->
  call_updater_scoped upd -> models pred nl rho before w -> models pred nl rho returned middle ->
  interpreted_call(frame_projected_returns frame impl)rho event w middle -> heap_wf (freeze returned) ->
  bounded_state next before -> bounded_state next returned -> below next (terms_vars (call_arguments event)) ->
  below next (term_vars (call_destination event)) -> below next (term_vars (call_result event)) ->
  (forall next, preserves_log (Q next)) ->
  checked_projected_template_return demand pred check upd code before event next returned log Q = (true,final) -> log_valid pred nl final ->
  exists out w' local_log,
    concrete_write middle (denote rho (call_destination event)) (call_destination_type event) (denote rho (call_result event)) w' /\
    models pred nl rho out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Local Demand Update Scope Before Returned Step Wf Bb Br Bargs Bd Bv Keep Run Valid.
  set (K := fun written ll => checked_projected_update demand upd code before event written ll(Q next)).
  assert (preserves_log K) as KeepK by (intros st lt v H; apply checked_projected_update_keeps; [apply Keep|exact H]).
  destruct (@write_cps_sound_bounded pred nl rho check empty_write_updater code returned returned middle (return_write event)
    next log K final Sound Local (@empty_write_updater_sound pred nl) empty_write_updater_scoped Returned Returned Wf
    Br Br Bd Bv KeepK Run Valid) as [written [w' [ll [Write [M [W [B [Cell [End Vl]]]]]]]]].
  assert (symbolic_models pred rho (freeze written) w') as Symbolic.
  { destruct M as [H [O [G [P N]]]]; unfold symbolic_models; tauto. }
  destruct(@checked_projected_update_sound pred nl demand impl upd frame code before event written rho w middle w' ll(Q next)final
    Local Demand Update Before Step Write Symbolic(Keep next)End Valid)as[Updated[Support[logs[Continue LogsValid]]]].
  exists(update_call upd code before event written),w',logs.
  split; [exact Write|]. split; [exact Updated|]. split; [exact W|]. split.
  - apply update_call_bounded; assumption.
  - split; assumption.
Qed.
