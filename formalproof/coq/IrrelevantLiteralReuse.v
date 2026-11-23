From Coq Require Import List Arith Lia.
From HybridQCP Require Import DemandPrefix.
Import ListNotations.
Set Implicit Arguments.

(* S contains the complete actual semantic state/ledger. Equal local steps on
   every target-reaching location, not merely equal serialized snapshots, are
   the premise. Native literal/CFG extraction and adapter context completeness
   must justify it; file hashes or a saved control-slice JSON are not axioms. *)
Section PrefixReuse.
Context {S V : Type}.
Variables old_step current_step : S -> S -> Prop.
Variable edge : V -> V -> Prop.
Variable location : S -> V.
Variable target : V -> Prop.
Hypothesis old_simulates : forall s next, old_step s next ->
  demand_path edge (location s) (location next).
Hypothesis current_simulates : forall s next, current_step s next ->
  demand_path edge (location s) (location next).
Definition needed s := exists v, demand_path edge (location s) v /\ target v.
Hypothesis unchanged_needed : forall s next, needed s ->
  (old_step s next <-> current_step s next).

Inductive observed_prefix (step : S -> S -> Prop) : S -> list S -> S -> Prop :=
| Observe_here s : observed_prefix step s [s] s
| Observe_next s next trace last : step s next -> observed_prefix step next trace last ->
    observed_prefix step s (s::trace) last.

Lemma observed_prefix_path step s trace last :
  observed_prefix step s trace last -> demand_path step s last.
Proof. intro Run; induction Run; [constructor|econstructor; eauto]. Qed.

Lemma prefix_location_path step
  (Simulates : forall s next, step s next -> demand_path edge (location s) (location next))
  s trace last : observed_prefix step s trace last ->
  demand_path edge (location s) (location last).
Proof.
  intro Run; induction Run; [constructor|].
  eapply demand_path_compose; [apply Simulates; exact H|exact IHRun].
Qed.

Lemma needed_before_edge s next : demand_path edge (location s) (location next) ->
  needed next -> needed s.
Proof.
  intros Prefix [v [Tail Target]]; exists v; split; [eapply demand_path_compose; eauto|exact Target].
Qed.

Theorem old_target_trace_is_current s trace last :
  observed_prefix old_step s trace last -> target (location last) ->
  needed s /\ observed_prefix current_step s trace last.
Proof.
  intro Run; induction Run; intro Target.
  - split; [exists (location s); split; [constructor|exact Target]|constructor].
  - destruct (IHRun Target) as [Relevant Tail].
    assert (Start:needed s) by (eapply needed_before_edge; [apply old_simulates; exact H|exact Relevant]).
    split; [exact Start|]. econstructor; [apply (proj1 (@unchanged_needed s next Start)); exact H|exact Tail].
Qed.

Theorem current_target_trace_is_old s trace last :
  observed_prefix current_step s trace last -> target (location last) ->
  needed s /\ observed_prefix old_step s trace last.
Proof.
  intro Run; induction Run; intro Target.
  - split; [exists (location s); split; [constructor|exact Target]|constructor].
  - destruct (IHRun Target) as [Relevant Tail].
    assert (Start:needed s) by (eapply needed_before_edge; [apply current_simulates; exact H|exact Relevant]).
    split; [exact Start|]. econstructor; [apply (proj2 (@unchanged_needed s next Start)); exact H|exact Tail].
Qed.

Theorem every_target_arrival_and_trace_unchanged s trace last : target (location last) ->
  (observed_prefix old_step s trace last <-> observed_prefix current_step s trace last).
Proof.
  intro Target; split; intro Run.
  - exact (proj2 (old_target_trace_is_current Run Target)).
  - exact (proj2 (current_target_trace_is_old Run Target)).
Qed.

Theorem entire_trace_observations_unchanged {O:Type} (observe:S->O) s trace last :
  observed_prefix old_step s trace last -> target (location last) ->
  exists current_trace, observed_prefix current_step s current_trace last /\
    map observe current_trace = map observe trace.
Proof.
  intros Run Target; exists trace; split; [exact (proj2 (old_target_trace_is_current Run Target))|reflexivity].
Qed.

Theorem irrelevant_state_cannot_arrive step
  (Simulates:forall s next, step s next -> demand_path edge (location s) (location next))
  s trace last : ~needed s -> observed_prefix step s trace last -> ~target (location last).
Proof.
  intros NotNeeded Run Target; apply NotNeeded; exists (location last); split.
  - eapply prefix_location_path; eauto.
  - exact Target.
Qed.
End PrefixReuse.

(* Physical position alone is unsound: a later location5 reaches target3
   through a backedge. Ignoring it would invalidate local-step agreement. *)
Definition later_backedge a b := (a=3 /\ b=4) \/ (a=4 /\ b=5) \/ (a=5 /\ b=3).
Theorem later_position_can_be_prefix_relevant :
  3<5 /\ demand_path later_backedge 5 3.
Proof. split; [lia|econstructor; [unfold later_backedge; auto|constructor]]. Qed.

Print Assumptions observed_prefix_path.
Print Assumptions prefix_location_path.
Print Assumptions needed_before_edge.
Print Assumptions old_target_trace_is_current.
Print Assumptions current_target_trace_is_old.
Print Assumptions every_target_arrival_and_trace_unchanged.
Print Assumptions entire_trace_observations_unchanged.
Print Assumptions irrelevant_state_cannot_arrive.
Print Assumptions later_position_can_be_prefix_relevant.
