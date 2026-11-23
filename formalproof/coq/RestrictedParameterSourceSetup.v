From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume EvalModes QuantifiedSupport MemoryFrame ProductionBinders ResourceProduction
 ParameterInitialization ParameterVerify ParameterCleanupEntry ParameterCleanupCPS ParameterInitializationSlots SeparatedSourceExit RestrictedParameterEntry.
Import ListNotations.
Set Implicit Arguments.
Theorem parameter_entry_restricted_source_setup pred nl rho before bs n entry addresses frame logical :
 predicates_local pred ->below n(parameter_vars bs) ->parameters_run rho before bs entry addresses ->
 subperm frame(wperm before) ->subperm logical(wperm before) ->disjoint logical frame ->
 exists rho' private,agrees_below n rho rho' /\
 models pred nl rho'(parameter_entry bs n)(world_without_permission entry frame) /\
 heap_wf(freeze(parameter_entry bs n)) /\bounded_state(n+length bs)(parameter_entry bs n) /\
 heap_meaning pred rho'(h(freeze(parameter_entry bs n)))(wmem(world_without_permission entry frame))private /\
 subperm private(wperm(world_without_permission entry frame)) /\
 subperm logical(wperm(world_without_permission entry frame)) /\disjoint logical private /\
 cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses.
Proof.
 intros Local Vars Actual SubFrame SubLogical Away.
 assert(subperm(union_perm frame logical)(wperm before))as Combined.
 { intros a[Own|Own]; [apply SubFrame|apply SubLogical]; exact Own. }
 destruct(@parameter_entry_with_slots_setup pred nl rho before bs n entry addresses(union_perm frame logical)Local Vars Actual Combined)
 as(rho' & private & Agree & Model & Wf & Bound & Heap & Sub & Apart & Slots).
 assert(subperm private(wperm(world_without_permission entry frame)))as PrivateSub.
 { intros a Own; split; [apply Sub,Own|]. intro Fr; exact(Apart a(or_introl Fr)Own). }
 assert(hopt(freeze(parameter_entry bs n))=[] /\eta(freeze(parameter_entry bs n))=[])as[OptEmpty NLEmpty].
 { apply initialize_parameters_empty_caches; reflexivity. }
 assert(models pred nl rho'(parameter_entry bs n)(world_without_permission entry frame))as Restricted.
 { destruct Model as[Main[Opt[Env[Path NL]]]].
   split; [exists private; split; [exact PrivateSub|exact Heap]|].
   split; [rewrite OptEmpty; constructor|]. split; [exact Env|]. split; [exact Path|rewrite NLEmpty; constructor]. }
 exists rho',private; split; [exact Agree|]. split; [exact Restricted|]. split; [exact Wf|].
 split; [exact Bound|]. split; [exact Heap|]. split; [exact PrivateSub|]. split.
 - intros a Own; split; [apply(parameters_permissions Actual a); left; apply SubLogical,Own|exact(Away a Own)].
 - split; [intros a Own Private; exact(Apart a(or_intror Own)Private)|exact Slots].
Qed.
