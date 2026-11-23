From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes
  Expressions PredicateConsume PredicatePrecision QuantifiedAssertions ProductionBinders
  HeapWellFormed MemoryFrame WriteCPS WriteBounds SourceExec CallBoundary ReturnCall CallBounds
  CallArguments TemplateCall SourceCall ProgramExec.
Import ListNotations.
Set Implicit Arguments.

(* Actual caller execution inputs, rather than file hashes. A body/receipt
   version is deliberately not evidence for a declared_contract. External
   adapters must still declare every input affecting their semantic reply. *)
Record caller_context := CallerContext {
  caller_code : nat;
  caller_program : program;
  caller_specs : specification_table;
  caller_state : state;
  caller_fresh : nat;
  caller_log : list hybrid_vc
}.
Definition compute_caller pred cert check wu cu (Q : nat -> continuation) context :=
  exec_program pred cert check wu cu (caller_specs context) (caller_code context)
    (caller_state context) (caller_program context) (caller_fresh context)
    (caller_log context) Q.

Record caller_observation pred cert check wu cu Q := CallerObservation {
  observed_context : caller_context;
  observed_answer : bool * list hybrid_vc;
  observed_computation : compute_caller pred cert check wu cu Q observed_context = observed_answer
}.

Theorem matching_caller_observation_reuses_computation pred cert check wu cu Q current
    (entry : caller_observation pred cert check wu cu Q) :
  observed_context entry = current ->
  compute_caller pred cert check wu cu Q current = observed_answer entry.
Proof. intro Match; rewrite <- Match; apply observed_computation. Qed.

(* No old implementation occurs in this theorem. A cached analysis can only
   prove safety for CURRENT implementations if their semantic interfaces,
   including their declared contracts, and the retained VCs are valid now. *)
Theorem reused_caller_sound_for_current_implementations pred nl impl cert check wu cu Q
    current (entry : caller_observation pred cert check wu cu Q) w rho final :
  observed_context entry = current ->
  program_interfaces pred nl cert check wu cu (caller_specs current) impl ->
  models pred nl rho (caller_state current) w -> heap_wf (freeze (caller_state current)) ->
  bounded_state (caller_fresh current) (caller_state current) ->
  below (caller_fresh current) (program_vars (caller_specs current) (caller_program current)) ->
  (forall next, preserves_log (Q next)) ->
  observed_answer entry = (true,final) -> log_valid pred nl final ->
  program_result pred nl impl rho w (caller_fresh current) (caller_program current) Q.
Proof.
  intros Match Interfaces Model Wf Bound Vars Keep Run Valid.
  pose proof (@matching_caller_observation_reuses_computation pred cert check wu cu Q current entry Match) as Computed.
  rewrite Run in Computed; unfold compute_caller in Computed.
  eapply exec_program_sound; eauto.
Qed.

Theorem reused_caller_keeps_vcs pred cert check wu cu Q current
    (entry : caller_observation pred cert check wu cu Q) :
  observed_context entry = current -> (forall next, preserves_log (Q next)) ->
  forall vc, In vc (caller_log current) -> In vc (snd (observed_answer entry)).
Proof.
  intros Match Keep vc Member.
  pose proof (@matching_caller_observation_reuses_computation pred cert check wu cu Q current entry Match) as Computed.
  unfold compute_caller in Computed.
  pose proof (@exec_program_keeps_log (caller_program current) pred cert check wu cu
    (caller_specs current) (caller_code current) (caller_state current)
    (caller_fresh current) (caller_log current) Q Keep vc Member) as Kept.
  now rewrite Computed in Kept.
Qed.

Theorem body_refresh_cannot_validate_invalid_caller_vc pred nl cert check wu cu Q
    (entry : caller_observation pred cert check wu cu Q) vc :
  In vc (snd (observed_answer entry)) -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (observed_answer entry)).
Proof.
  intros Member Invalid Valid; apply Invalid.
  unfold log_valid in Valid; now apply Forall_forall with (x:=vc) in Valid.
Qed.

Fixpoint caller_callees p := match p with
  | PSkip | PAssign _ _ _ _ => []
  | PCall _ fn _ _ _ => [fn]
  | PSeq a b | PIf _ a b => caller_callees a ++ caller_callees b
  end.

Record proof_revision := ProofRevision {
  body_revision : nat;
  contract_revision : nat;
  receipt_revision : nat
}.
Definition proof_versions := nat -> proof_revision.
Definition same_revision a b :=
  Nat.eqb (body_revision a) (body_revision b) &&
  Nat.eqb (contract_revision a) (contract_revision b) &&
  Nat.eqb (receipt_revision a) (receipt_revision b).

Lemma same_revision_complete a b : same_revision a b = true <-> a=b.
Proof.
  destruct a as [a1 a2 a3],b as [b1 b2 b3]; unfold same_revision; cbn.
  repeat rewrite andb_true_iff; repeat rewrite Nat.eqb_eq; split.
  - intros [[A B] C]; subst; reflexivity.
  - intro Equal; inversion Equal; auto.
Qed.

Record implementation_job := ImplementationJob {
  job_function : nat;
  job_revision : proof_revision;
  job_proof_valid : bool
}.
Definition pending_implementations p (versions : proof_versions) :=
  map (fun fn => ImplementationJob fn (versions fn) false) (caller_callees p).
Definition invalidated_implementations p (before current : proof_versions) :=
  filter (fun job => negb (same_revision (before (job_function job)) (job_revision job)))
    (pending_implementations p current).

Theorem every_relevant_implementation_remains_pending p versions fn :
  In fn (caller_callees p) ->
  In (ImplementationJob fn (versions fn) false) (pending_implementations p versions).
Proof.
  intro Member; unfold pending_implementations; apply in_map_iff.
  exists fn; split; [reflexivity|exact Member].
Qed.

Theorem pending_implementation_has_current_version p versions job :
  In job (pending_implementations p versions) ->
  job_revision job = versions (job_function job) /\ job_proof_valid job = false.
Proof.
  intro Member; apply in_map_iff in Member as [fn [Equal Member]].
  subst job; split; reflexivity.
Qed.

Theorem changed_relevant_implementation_is_invalidated p before current fn :
  In fn (caller_callees p) -> before fn <> current fn ->
  In (ImplementationJob fn (current fn) false) (invalidated_implementations p before current).
Proof.
  intros Member Changed; apply filter_In; split.
  - apply every_relevant_implementation_remains_pending; exact Member.
  - cbn; apply negb_true_iff.
    destruct (same_revision (before fn) (current fn)) eqn:Equal; [|reflexivity].
    apply same_revision_complete in Equal; contradiction.
Qed.

Theorem unchanged_implementations_have_no_invalidation p before current :
  (forall fn, In fn (caller_callees p) -> before fn = current fn) ->
  invalidated_implementations p before current = [].
Proof.
  intro Agree; unfold invalidated_implementations,pending_implementations.
  induction (caller_callees p) as [|fn rest IH]; [reflexivity|].
  cbn; rewrite (Agree fn (or_introl eq_refl)).
  assert (same_revision (current fn) (current fn)=true) as Same
    by (apply same_revision_complete; reflexivity).
  rewrite Same; cbn; apply IH; intros other Member; apply Agree; now right.
Qed.

Theorem invalidated_implementations_are_unproved p before current job :
  In job (invalidated_implementations p before current) -> job_proof_valid job=false.
Proof.
  intro Member; apply filter_In in Member as [Member Changed].
  exact (proj2 (@pending_implementation_has_current_version p current job Member)).
Qed.

(* Both branch callees and both sequential components remain in the worklist.
   This does not certify native CFG generation or registry completeness. *)
Theorem both_branches_keep_implementation_debt guard a b fn :
  In fn (caller_callees a) \/ In fn (caller_callees b) ->
  In fn (caller_callees (PIf guard a b)).
Proof. cbn; apply in_or_app. Qed.

(* A concrete body edit breaks a previously valid contract even though the
   contract-driven caller computation need not change at all. *)
Definition constant_implementation result : function_semantics :=
  fun _ _ before returned after => returned=result /\ after=before.
Definition constant_post result :=
  QAtom (QRelation (fun values => values=[result]) [QBound 0]).

Lemma constant_implementation_contract pred fn result :
  declared_contract pred (constant_implementation result) fn QEmp (constant_post result).
Proof.
  intros rho values w pc Sub Pre; split.
  - exists result,w; split; reflexivity.
  - intros returned after [Returned After]; subst returned after.
    exists (fun _ => False); split.
    + constructor.
      * intros a Own; reflexivity.
      * intros a [Own Other]; exact Own.
      * reflexivity.
    + split.
      * split; [reflexivity|intros a Impossible; contradiction].
      * split; intros a Impossible; contradiction.
Qed.

Theorem changed_body_can_violate_same_declared_contract pred fn :
  ~ declared_contract pred (constant_implementation 1) fn QEmp (constant_post 0).
Proof.
  intro Contract.
  set (w := World (fun _ => None) (fun _ => False) (fun _ => None)).
  assert (subperm (fun _ => False) (wperm w)) as Sub
    by (intros a Impossible; contradiction).
  assert (formula_meaning pred (fun _ => 0) [] QEmp (wmem w) (fun _ => False)) as Pre
    by (intros a Impossible; contradiction).
  destruct (Contract (fun _ => 0) [] w (fun _ => False) Sub Pre) as [Exists All].
  destruct (All 1 w (conj eq_refl eq_refl)) as [pp [Frame [Post Rest]]].
  change ([1]=[0] /\ empty pp) in Post.
  destruct Post as [Impossible Other]; discriminate.
Qed.

Print Assumptions matching_caller_observation_reuses_computation.
Print Assumptions reused_caller_sound_for_current_implementations.
Print Assumptions reused_caller_keeps_vcs.
Print Assumptions body_refresh_cannot_validate_invalid_caller_vc.
Print Assumptions same_revision_complete.
Print Assumptions every_relevant_implementation_remains_pending.
Print Assumptions pending_implementation_has_current_version.
Print Assumptions changed_relevant_implementation_is_invalidated.
Print Assumptions unchanged_implementations_have_no_invalidation.
Print Assumptions invalidated_implementations_are_unproved.
Print Assumptions both_branches_keep_implementation_debt.
Print Assumptions constant_implementation_contract.
Print Assumptions changed_body_can_violate_same_declared_contract.
