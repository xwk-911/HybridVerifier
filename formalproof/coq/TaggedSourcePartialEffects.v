From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall TemplateCall CallArguments SourceCall AssignmentCPS
  ProgramExec StorageShape CallBoundary HybridCallBoundary HybridEffects MixedAssertions MixedContractKinds MixedCallBoundary MixedTemplateCall
  MixedProgram MixedPreconditions.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RecursiveReadPredicates PartitionedSourceProgram PartitionedSourceTemplateCall ReadSourceAssertions MixedEffects.
From HybridQCP Require Import PartitionedSourcePreconditions.
From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall TemplateCall SourceCall ProgramExec StorageShape
  HybridEffects DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects
  MixedAssertions MixedTemplateCall MixedProgram MixedTree MixedPreconditions MixedEffects.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RecursiveReadPredicates ReadSourceAssertions TaggedSourceTree PartitionedSourceProgram PartitionedSourceTemplateCall TaggedSourceLoopPrefixes.
From HybridQCP Require Import PartitionedSourcePreconditions PartitionedSourceEffects.
(* The full mixed tree retains nested loops, local allocation/release, rewrites
   and calls. This is an effect relation on actual executions, not a verifier. *)
From HybridQCP Require Import PartitionedSourcePartialContract PartitionedSourceEffects TaggedSourceTreeEffects PartitionedSourcePrefixProgram.
From HybridQCP Require Import PartitionedSourcePrefixReady.
From HybridQCP Require Import CallPrefixSafety.
Theorem actual_partitioned_run_has_partial_effects pred nl specs impl rho w p w' :
  (forall fn, source_partial_contract pred nl impl fn (ps_private(specs fn)) (ps_requires(specs fn)) (ps_ensures(specs fn))) ->
  program_runs impl rho w p w' -> partitioned_calls_ready pred nl specs impl rho w p ->
  exists events, partitioned_effect_run pred nl specs impl rho w p w' events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - exists []; constructor.
  - destruct H as [address [value [Addr [Eval Write]]]]; eexists; econstructor; eauto.
  - destruct (Ready values H) as [pc [Sub Pre]].
    destruct (Contracts fn rho values w pc Sub Pre result middle H1) as [pp [Frame Rest]].
    eexists; econstructor; eauto.
  - destruct Ready as [Ra Rb]; destruct (IHRun1 Ra) as [ea Ea]; destruct (IHRun2 (Rb _ Run1)) as [eb Eb].
    exists (ea++eb); econstructor; eauto.
  - destruct (IHRun (proj1(Ready v H) H0)) as [eff E]; exists eff; eapply PE_if_true; eauto.
  - destruct (IHRun (proj2(Ready 0 H) eq_refl)) as [eff E]; exists eff; eapply PE_if_false; eauto.
Qed.
Theorem actual_tagged_tree_run_has_partial_effects pred nl specs impl rho w p after :
  (forall fn,source_partial_contract pred nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
  tagged_tree_runs impl rho w p after ->tagged_tree_calls_ready pred nl specs impl rho w p ->
  exists events,tagged_tree_effect_run pred nl specs impl rho w p after events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - destruct(@actual_partitioned_run_has_partial_effects pred nl specs impl rho w p after Contracts H Ready)as[events E].
    exists(map Existing events); constructor; exact E.
  - destruct Ready as[Ra Rb]; destruct(IHRun1 Ra)as[ea Ea]; destruct(IHRun2(Rb _ Run1))as[eb Eb].
    exists(ea++eb); econstructor; eassumption.
  - destruct(IHRun(proj1(Ready v H)H0))as[events E]; exists events; eapply TTE_true; eassumption.
  - destruct(IHRun(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply TTE_false; eassumption.
  - destruct(IHRun(Ready address entered H))as[events E]; eexists; eapply TTE_local; eassumption.
  - exists[]; constructor; exact H.
  - destruct(IHRun1(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
    assert(tagged_tree_calls_ready pred nl specs impl rho middle(TWhile loc inv g body))as Tail.
    { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ).
      eapply body_prefix_prepend; eassumption. }
    destruct(IHRun2 Tail)as[eb Eb]; exists(ea++eb); eapply TTE_while_true; eassumption.
  - exists[]; constructor.
Qed.

Theorem actual_tagged_tree_prefix_has_partial_effects pred nl specs impl rho guard body initial count after loc inv :
  (forall fn,source_partial_contract pred nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
  tagged_tree_calls_ready pred nl specs impl rho initial(TWhile loc inv guard body) ->
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after ->
  exists events,tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events.
Proof.
  intros Contracts Ready Prefix; induction Prefix; [exists[]; constructor|].
  destruct IHPrefix as[ea Ea].
  destruct(@actual_tagged_tree_run_has_partial_effects pred nl specs impl rho before body after Contracts H1(Ready count before Prefix value H H0))as[eb Eb].
  exists(ea++eb); eapply TTEP_step; eassumption.
Qed.

Theorem verified_partitioned_execution_has_partial_effects fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final w' demand checker :
 partitioned_prefix_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(partitioned_program_vars specs p) ->
 (forall next,preserves_log(Q next)) ->
 exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_runs(machine_returns impl) rho w p w' ->
 exists events,partitioned_effect_run(recursive_read_predicates canonical table nl)nl specs(machine_returns impl)rho w p w' events /\
 traced_frame events w w' /\traced_storage events w w'.
Proof.
 intros Interfaces Model Wf Bs Bp Keep Run Valid Actual.
 pose proof(@exec_partitioned_prefix_calls_ready fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bs Bp Keep Run Valid)as Ready.
 destruct(@actual_partitioned_run_has_partial_effects(recursive_read_predicates canonical table nl)nl specs(machine_returns impl)rho w p w'
 (source_prefix_contracts Interfaces)Actual Ready)as[events E].
 exists events; split; [exact E|apply(partitioned_effects_preserve E)].
Qed.
