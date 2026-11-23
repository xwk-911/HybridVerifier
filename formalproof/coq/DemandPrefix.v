From Coq Require Import List Bool.
From HybridQCP Require Import ProgramPrefixMachine CallPrefixSafety.
Import ListNotations.
Set Implicit Arguments.

(* The graph may overapproximate feasible execution. The local simulation
   premise below is a compiler/CFG correspondence obligation, not a new axiom.
   In particular, removing a loop backedge requires a validated invariant
   summary. A native 'derived' flag does not discharge that obligation. *)
Inductive demand_path {S : Type} (step : S -> S -> Prop) : S -> S -> Prop :=
| DP_here s : demand_path step s s
| DP_next s middle last : step s middle -> demand_path step middle last ->
    demand_path step s last.

Section Pruning.
Context {S V : Type}.
Variable step : S -> S -> Prop.
Variable edge : V -> V -> Prop.
Variable location : S -> V.
Variable target : V -> Prop.
Hypothesis simulate_edge : forall s next, step s next ->
  demand_path edge (location s) (location next).

Definition demand_relevant s := exists v,
  demand_path edge (location s) v /\ target v.
Definition demand_kept_step s next :=
  step s next /\ demand_relevant s /\ demand_relevant next.

Lemma demand_path_compose a b c : demand_path edge a b ->
  demand_path edge b c -> demand_path edge a c.
Proof.
  intros First; induction First; intro Last; [exact Last|].
  econstructor; eauto.
Qed.

Lemma concrete_prefix_in_graph s last : demand_path step s last ->
  demand_path edge (location s) (location last).
Proof.
  intro Run; induction Run; [constructor|].
  eapply demand_path_compose; [apply simulate_edge; exact H|exact IHRun].
Qed.

Lemma demand_relevant_back s next : step s next -> demand_relevant next ->
  demand_relevant s.
Proof.
  intros Step [v [Tail Target]]. exists v; split; [|exact Target].
  eapply demand_path_compose; [apply simulate_edge; exact Step|exact Tail].
Qed.

(* Every concrete target-reaching prefix is retained, including every branch
   alternative. There is no path ordering or first-arrival premise. *)
Theorem target_prefix_retained s last : demand_path step s last ->
  target (location last) ->
  demand_relevant s /\ demand_path demand_kept_step s last.
Proof.
  intros Run; induction Run; intro Target.
  - split; [exists (location s); split; [constructor|exact Target]|constructor].
  - destruct (IHRun Target) as [Relevant Kept].
    assert (Start : demand_relevant s) by (eapply demand_relevant_back; eauto).
    split; [exact Start|]. eapply DP_next with (middle := middle).
    + unfold demand_kept_step; split; [exact H|split; assumption].
    + exact Kept.
Qed.

Theorem discarded_state_cannot_reach_target s : ~ demand_relevant s ->
  forall last, demand_path step s last -> ~ target (location last).
Proof.
  intros Irrelevant last Run Target.
  apply Irrelevant; exact (proj1 (target_prefix_retained Run Target)).
Qed.

(* A worklist filter must retain ALL relevant contexts. Filtering by location
   alone is insufficient unless every pending state is represented. *)
Variable keep : S -> bool.
Hypothesis keep_relevant : forall s, demand_relevant s -> keep s = true.
Theorem pending_target_context_retained pending s last : In s pending ->
  demand_path step s last -> target (location last) ->
  In s (filter keep pending).
Proof.
  intros Member Run Target. apply filter_In; split; [exact Member|].
  apply keep_relevant; exact (proj1 (target_prefix_retained Run Target)).
Qed.

Theorem empty_relevant_worklist_has_no_target pending :
  filter keep pending = [] -> forall s last, In s pending ->
  demand_path step s last -> ~ target (location last).
Proof.
  intros Empty s last Member Run Target.
  pose proof (pending_target_context_retained pending Member Run Target) as Kept.
  rewrite Empty in Kept; inversion Kept.
Qed.
End Pruning.

(* Instantiate the concrete side with the existing source-prefix machine.
   Actual PSTree edge generation, pending-slot enumeration and invariant
   summaries still need their own native correspondence argument. *)
Lemma source_call_prefix_is_demand_path M rho root n initial last :
  call_prefix (program_operational_machine M rho root) n initial last ->
  demand_path (@program_transition M rho) initial last.
Proof.
  intro Run; induction Run; [constructor|].
  econstructor; [exact H0|exact IHRun].
Qed.

Theorem source_prefix_retained M rho root n initial last
    (V : Type) (edge : V -> V -> Prop)
    (location : program_configuration M -> V) (target : V -> Prop) :
  (forall s next, @program_transition M rho s next ->
    demand_path edge (location s) (location next)) ->
  call_prefix (program_operational_machine M rho root) n initial last ->
  target (location last) ->
  demand_path (demand_kept_step (@program_transition M rho) edge location target)
    initial last.
Proof.
  intros Simulate Run Target.
  eapply (proj2 (@target_prefix_retained _ _ (@program_transition M rho)
    edge location target Simulate initial last
    (source_call_prefix_is_demand_path Run) Target)).
Qed.

Print Assumptions target_prefix_retained.
Print Assumptions discarded_state_cannot_reach_target.
Print Assumptions pending_target_context_retained.
Print Assumptions empty_relevant_worklist_has_no_target.
Print Assumptions source_prefix_retained.
