From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume EvalModes QuantifiedSupport MemoryFrame ProductionBinders ResourceProduction
 ParameterInitialization ParameterVerify ParameterCleanupEntry ParameterCleanupCPS ParameterInitializationSlots SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Lemma initialize_parameters_empty_caches bs :forall s n,
 hopt(freeze s)=[] ->eta(freeze s)=[] ->
 hopt(freeze(initialize_parameters s bs n))=[] /\eta(freeze(initialize_parameters s bs n))=[].
Proof.
 induction bs as[|b rest IH]; intros s n Opt NL; [split; assumption|].
 cbn [initialize_parameters]; apply IH; [exact Opt|reflexivity].
Qed.
Theorem parameter_entry_restricted_setup pred nl rho before bs n entry addresses frame :
 predicates_local pred ->below n(parameter_vars bs) ->parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->
 exists rho' po,agrees_below n rho rho' /\models pred nl rho'(parameter_entry bs n)entry /\
 models pred nl rho'(parameter_entry bs n)(world_without_permission entry frame) /\
 heap_wf(freeze(parameter_entry bs n)) /\bounded_state(n+length bs)(parameter_entry bs n) /\
 heap_meaning pred rho'(h(freeze(parameter_entry bs n)))(wmem entry)po /\
 subperm po(wperm entry) /\disjoint po frame /\
 cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses.
Proof.
 intros Local Vars Actual SubFrame.
 destruct(@parameter_entry_with_slots_setup pred nl rho before bs n entry addresses frame Local Vars Actual SubFrame)
 as(rho' & po & Agree & Model & Wf & Bound & Heap & Sub & Apart & Slots).
 assert(hopt(freeze(parameter_entry bs n))=[] /\eta(freeze(parameter_entry bs n))=[])as[OptEmpty NLEmpty].
 { apply initialize_parameters_empty_caches; reflexivity. }
 assert(models pred nl rho'(parameter_entry bs n)(world_without_permission entry frame))as Restricted.
 { destruct Model as[Main[Opt[Env[Path NL]]]].
   split; [exists po; split; [intros a Own; split; [apply Sub,Own|intro Fr; exact(Apart a Fr Own)]|exact Heap]|].
   split; [rewrite OptEmpty; constructor|]. split; [exact Env|]. split; [exact Path|rewrite NLEmpty; constructor]. }
 exists rho',po; split; [exact Agree|]. split; [exact Model|]. split; [exact Restricted|].
 split; [exact Wf|]. split; [exact Bound|]. split; [exact Heap|]. split; [exact Sub|].
 split; [intros a Own Fr; exact(Apart a Fr Own)|exact Slots].
Qed.
