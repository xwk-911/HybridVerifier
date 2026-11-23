From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume ResourceFilter MemoryFrame
  ProgramExec ProgramEffects StorageShape Havoc HavocShape HavocExit.
Import ListNotations.
Set Implicit Arguments.

(* The same abstract body seed represents every concretely reached iteration
   cutpoint, with a suitable interpretation of the fresh values. The semantic
   scope obligations identify private/protected cells; no havoc/frame/model
   preservation theorem is assumed. *)
Theorem loop_body_seed_from_prefix pred nl specs impl rho guard body count before after eff s n keep :
  predicates_local pred -> loop_effect_prefix pred specs impl rho guard body count before after eff ->
  models pred nl rho s before -> bounded_state n s ->
  exists calls, Forall (observed_valid pred specs rho) calls /\ forall selected,
    havoc_scope selected pred rho before eff calls (filter keep (h (freeze s))) ->
    exists rho', agrees_below n rho rho' /\ n<=snd (loop_seed keep selected s n) /\
      models pred nl rho' (fst (loop_seed keep selected s n)) after /\
      heap_wf (freeze (fst (loop_seed keep selected s n))) /\
      bounded_state (snd (loop_seed keep selected s n)) (fst (loop_seed keep selected s n)).
Proof.
  intros Local Prefix [[p [Sub Heap]] [Opt [Env [Path NL]]]] Bound.
  destruct (@filter_heap_subperm pred rho keep (h (freeze s)) (wmem before) p Heap) as [q [Sq Hq]].
  assert (subperm q (wperm before)) as Subq by (intros a H; apply Sub,Sq,H).
  destruct (@loop_prefix_supplies_havoc_shape pred specs impl rho guard body count before after eff
    (filter keep (h (freeze s))) q Local Prefix Subq Hq) as [calls [Valid Shape]].
  exists calls; split; [exact Valid|]. intros selected Scope.
  destruct (Shape selected Scope) as [Subafter Heapafter].
  apply (@loop_seed_sound keep selected pred nl rho s n after q Bound Subafter Heapafter).
  - pose proof (@loop_prefix_preserves_frame pred specs impl rho guard body count before after eff Prefix) as Frame.
    unfold env_matches; rewrite (effects_env Frame); exact Env.
  - exact Path.
Qed.

Theorem loop_exit_seed_from_prefix pred nl specs impl rho guard body count before after eff consumed s n check :
  predicates_local pred -> symcheck_sound check ->
  loop_effect_prefix pred specs impl rho guard body count before after eff ->
  symbolic_models pred rho (freeze s) (transfer before consumed) -> heap_wf (freeze s) -> bounded_state n s ->
  exists calls, Forall (observed_valid pred specs rho) calls /\ forall selected,
    havoc_scope selected pred rho before eff calls (h (freeze s)) ->
    (forall a, subtract_perm (wperm before) consumed a -> touches eff a ->
      exists t, In t (havoc_addresses selected (h (freeze s))) /\ a=denote rho t) ->
    exists rho', agrees_below n rho rho' /\ n<=snd (loop_exit_seed check selected s n) /\
      models pred nl rho' (fst (loop_exit_seed check selected s n)) after /\
      heap_wf (freeze (fst (loop_exit_seed check selected s n))) /\
      bounded_state (snd (loop_exit_seed check selected s n)) (fst (loop_exit_seed check selected s n)).
Proof.
  intros Local Sound Prefix Symbolic Wf Bound.
  pose proof Symbolic as [[p [Sub Heap]] Rest].
  assert (subperm p (wperm before)) as Subp by (intros a H; exact (proj1 (Sub a H))).
  destruct (@loop_prefix_supplies_havoc_shape pred specs impl rho guard body count before after eff
    (h (freeze s)) p Local Prefix Subp Heap) as [calls [Valid Shape]].
  exists calls; split; [exact Valid|]. intros selected Scope Covered.
  destruct (Shape selected Scope) as [Subafter Heapafter].
  apply (@loop_exit_seed_sound pred nl rho check selected s n (transfer before consumed) after p
    Sound Symbolic Wf Bound); [|exact Heapafter|exact Subafter].
  apply (@residual_effects_give_havoc_frame rho (havoc_addresses selected (h (freeze s))) eff before after consumed);
    [eapply loop_prefix_preserves_frame; exact Prefix|exact Covered].
Qed.
