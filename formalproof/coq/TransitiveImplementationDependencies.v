From Coq Require Import List Bool Arith.
From HybridQCP Require Import QuantifiedAssertions TemplateCall ImplementationDependencies.
Import ListNotations.
Set Implicit Arguments.

(* A finite certificate for the OBSERVED graph. Proving that a native graph
   contains all actual calls is a separate interface. Unavailable/dynamic
   targets cannot be treated as complete bodies by the implementation. *)
Inductive body_reaches (edges : nat -> list nat) : nat -> nat -> Prop :=
  | Reach_same fn : body_reaches edges fn fn
  | Reach_call fn next target : In next (edges fn) ->
      body_reaches edges next target -> body_reaches edges fn target.

Definition closed_source_graph (edges : nat -> list nat) (root : nat) (nodes : list nat) :=
  In root nodes /\
  forall fn target, In fn nodes -> In target (edges fn) -> In target nodes.

Theorem closed_source_graph_covers_reachable_callees edges root nodes target :
  closed_source_graph edges root nodes -> body_reaches edges root target -> In target nodes.
Proof.
  intros [Root Closed] Reach.
  induction Reach as [fn|fn next target Call Reach IH].
  - exact Root.
  - apply IH; eapply Closed; eauto.
Qed.

Definition closure_revisions_match nodes (before current : proof_versions) :=
  forallb (fun fn => same_revision (before fn) (current fn)) nodes.

Theorem closure_revisions_match_spec nodes before current :
  closure_revisions_match nodes before current = true <->
  forall fn, In fn nodes -> before fn = current fn.
Proof.
  unfold closure_revisions_match; rewrite forallb_forall.
  split; intros Match fn Member; apply same_revision_complete; auto.
Qed.

Definition pending_source_implementations nodes (versions : proof_versions) :=
  map (fun fn => ImplementationJob fn (versions fn) false) nodes.
Definition invalidated_source_ancestors roots closure (before current : proof_versions) :=
  filter (fun job => negb (closure_revisions_match (closure (job_function job)) before current))
    (pending_source_implementations roots current).

Theorem every_transitive_implementation_remains_pending nodes versions fn :
  In fn nodes -> In (ImplementationJob fn (versions fn) false)
                   (pending_source_implementations nodes versions).
Proof.
  intro Member; unfold pending_source_implementations; apply in_map_iff.
  exists fn; split; [reflexivity|exact Member].
Qed.

Theorem transitive_jobs_are_current_and_unproved nodes versions job :
  In job (pending_source_implementations nodes versions) ->
  job_revision job = versions (job_function job) /\ job_proof_valid job = false.
Proof.
  intro Member; apply in_map_iff in Member as [fn [Equal Member]].
  subst job; split; reflexivity.
Qed.

Theorem changed_reachable_revision_invalidates_ancestor edges roots closure before current root target :
  In root roots -> closed_source_graph edges root (closure root) ->
  body_reaches edges root target -> before target <> current target ->
  In (ImplementationJob root (current root) false)
     (invalidated_source_ancestors roots closure before current).
Proof.
  intros Root Closed Reach Changed; apply filter_In; split.
  - apply every_transitive_implementation_remains_pending; exact Root.
  - cbn; apply negb_true_iff.
    destruct (closure_revisions_match (closure root) before current) eqn:Match;
      [|reflexivity].
    pose proof (proj1 (@closure_revisions_match_spec (closure root) before current) Match) as Agree.
    exfalso; apply Changed, Agree.
    eapply closed_source_graph_covers_reachable_callees; eauto.
Qed.

Theorem invalidated_source_roots_are_unproved roots closure before current job :
  In job (invalidated_source_ancestors roots closure before current) -> job_proof_valid job = false.
Proof.
  intro Member; apply filter_In in Member as [Member Changed].
  exact (proj2 (@transitive_jobs_are_current_and_unproved roots current job Member)).
Qed.

Definition unchanged_parent_revision : proof_versions := fun _ => ProofRevision 0 0 0.
Definition edited_child_revision : proof_versions :=
  fun fn => if Nat.eqb fn 1 then ProofRevision 1 0 0 else ProofRevision 0 0 0.

Theorem unchanged_parent_is_invalidated_by_changed_child :
  unchanged_parent_revision 0 = edited_child_revision 0 /\
  In (ImplementationJob 0 (edited_child_revision 0) false)
    (invalidated_source_ancestors [0] (fun _ => [0;1])
      unchanged_parent_revision edited_child_revision).
Proof. cbv; auto. Qed.

(* A fixed parent implementation template forwards to its helper. Changing
   the helper can falsify the parent's unchanged declared result contract.
   Source extraction and native C-call representation are not proved here. *)
Definition forwarding_implementation (helper : function_semantics) : function_semantics :=
  fun _ values before returned after => helper 0 values before returned after.

Theorem unchanged_forwarder_has_valid_old_contract pred fn :
  declared_contract pred (forwarding_implementation (constant_implementation 0))
    fn QEmp (constant_post 0).
Proof. apply constant_implementation_contract. Qed.

Theorem indirect_body_edit_breaks_parent_contract pred fn :
  ~ declared_contract pred (forwarding_implementation (constant_implementation 1))
      fn QEmp (constant_post 0).
Proof. apply changed_body_can_violate_same_declared_contract. Qed.

Theorem same_parent_revision_is_not_contract_evidence pred fn :
  same_revision (unchanged_parent_revision 0) (edited_child_revision 0) = true /\
  ~ declared_contract pred (forwarding_implementation (constant_implementation 1))
      fn QEmp (constant_post 0).
Proof.
  split; [reflexivity|apply indirect_body_edit_breaks_parent_contract].
Qed.

Print Assumptions closed_source_graph_covers_reachable_callees.
Print Assumptions closure_revisions_match_spec.
Print Assumptions every_transitive_implementation_remains_pending.
Print Assumptions transitive_jobs_are_current_and_unproved.
Print Assumptions changed_reachable_revision_invalidates_ancestor.
Print Assumptions invalidated_source_roots_are_unproved.
Print Assumptions unchanged_parent_is_invalidated_by_changed_child.
Print Assumptions unchanged_forwarder_has_valid_old_contract.
Print Assumptions indirect_body_edit_breaks_parent_contract.
Print Assumptions same_parent_revision_is_not_contract_evidence.
