From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes
  PredicateConsume HeapWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds SourceExec.
Import ListNotations.
Set Implicit Arguments.

(* A cache records a computation, not a proof that its VCs are valid.
   Dependencies below contain the ACTUAL semantic inputs. A native file hash,
   oracle configuration or JSON field is not silently identified with one of
   these values. Frontend, serialization and dependency-declaration completeness
   remain separate implementation correspondence obligations. *)
Record source_cache_context := SourceCacheContext {
  cache_code : nat;
  cache_statement : statement;
  cache_input : state;
  cache_next : nat;
  cache_log : list hybrid_vc
}.

Inductive source_cache_dependency :=
  | CacheCode (code : nat)
  | CacheStatement (body : statement)
  | CacheInput (input : state)
  | CacheNext (next : nat)
  | CacheLog (log : list hybrid_vc).

Definition source_cache_dependencies context :=
  [CacheCode (cache_code context); CacheStatement (cache_statement context);
   CacheInput (cache_input context); CacheNext (cache_next context);
   CacheLog (cache_log context)].

Lemma source_cache_dependencies_complete before current :
  source_cache_dependencies before = source_cache_dependencies current -> before = current.
Proof.
  destruct before,current; unfold source_cache_dependencies; cbn.
  intro Equal; inversion Equal; subst; reflexivity.
Qed.

Definition source_cache_compute pred check upd (Q : nat -> continuation) context :=
  source_exec pred check upd (cache_code context) (cache_input context)
    (cache_statement context) (cache_next context) (cache_log context) Q.

Record source_cache_entry pred check upd (Q : nat -> continuation) := SourceCacheEntry {
  cache_origin : source_cache_context;
  cache_answer : bool * list hybrid_vc;
  cache_computation : source_cache_compute pred check upd Q cache_origin = cache_answer
}.
Definition replay_source_cache pred check upd Q
    (entry : source_cache_entry pred check upd Q) := cache_answer entry.

Theorem matching_source_cache_computes pred check upd Q current
    (entry : source_cache_entry pred check upd Q) :
  source_cache_dependencies (cache_origin entry) = source_cache_dependencies current ->
  source_cache_compute pred check upd Q current = replay_source_cache entry.
Proof.
  intro Match; apply source_cache_dependencies_complete in Match.
  rewrite <- Match; apply cache_computation.
Qed.

(* The original oracle interface suffices: the cached run need not ask a
   stochastic provider for another text. Its recorded oracle must still meet
   write_updater_sound, and every retained VC must still be valid before a
   source safety conclusion follows. Cache lookup supplies neither premise. *)
Theorem source_cache_hit_sound pred nl rho check upd Q current
    (entry : source_cache_entry pred check upd Q) w final :
  source_cache_dependencies (cache_origin entry) = source_cache_dependencies current ->
  symcheck_sound check -> predicates_local pred ->
  write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho (cache_input current) w -> heap_wf (freeze (cache_input current)) ->
  bounded_state (cache_next current) (cache_input current) ->
  below (cache_next current) (statement_vars (cache_statement current)) ->
  (forall next, preserves_log (Q next)) ->
  replay_source_cache entry = (true,final) -> log_valid pred nl final ->
  execution_result pred nl rho w (cache_next current) (cache_statement current) Q.
Proof.
  intros Match Sound Local Update Scoped Model WellFormed Bound Vars Keep Run Valid.
  pose proof (@matching_source_cache_computes pred check upd Q current entry Match) as Computed.
  rewrite Run in Computed; unfold source_cache_compute in Computed.
  eapply source_exec_sound; eauto.
Qed.

Theorem source_cache_keeps_incoming_vcs pred check upd Q current
    (entry : source_cache_entry pred check upd Q) :
  source_cache_dependencies (cache_origin entry) = source_cache_dependencies current ->
  (forall next, preserves_log (Q next)) ->
  forall vc, In vc (cache_log current) -> In vc (snd (replay_source_cache entry)).
Proof.
  intros Match Keep vc Member.
  pose proof (@matching_source_cache_computes pred check upd Q current entry Match) as Computed.
  unfold source_cache_compute in Computed.
  pose proof (@source_exec_keeps_log (cache_statement current) pred check upd (cache_code current)
    (cache_input current) (cache_next current) (cache_log current) Q Keep vc Member) as Kept.
  now rewrite Computed in Kept.
Qed.

Theorem replay_does_not_validate_an_invalid_vc pred nl check upd Q
    (entry : source_cache_entry pred check upd Q) vc :
  In vc (snd (replay_source_cache entry)) -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (replay_source_cache entry)).
Proof.
  intros Member Invalid Valid; apply Invalid.
  unfold log_valid in Valid; now apply Forall_forall with (x:=vc) in Valid.
Qed.

Theorem changed_entry_state_cannot_match before current :
  cache_input before <> cache_input current ->
  source_cache_dependencies before <> source_cache_dependencies current.
Proof.
  intros Different Match; apply source_cache_dependencies_complete in Match.
  subst; contradiction.
Qed.

Theorem changed_fresh_supply_cannot_match before current :
  cache_next before <> cache_next current ->
  source_cache_dependencies before <> source_cache_dependencies current.
Proof.
  intros Different Match; apply source_cache_dependencies_complete in Match.
  subst; contradiction.
Qed.

Theorem changed_proof_ledger_cannot_match before current :
  cache_log before <> cache_log current ->
  source_cache_dependencies before <> source_cache_dependencies current.
Proof.
  intros Different Match; apply source_cache_dependencies_complete in Match.
  subst; contradiction.
Qed.

Print Assumptions source_cache_dependencies_complete.
Print Assumptions matching_source_cache_computes.
Print Assumptions source_cache_hit_sound.
Print Assumptions source_cache_keeps_incoming_vcs.
Print Assumptions replay_does_not_validate_an_invalid_vc.
Print Assumptions changed_entry_state_cannot_match.
Print Assumptions changed_fresh_supply_cannot_match.
Print Assumptions changed_proof_ledger_cannot_match.
