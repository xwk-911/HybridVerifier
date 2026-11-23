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
From HybridQCP Require Import ProgramContractReady TreeContractReady RestrictedTreeSimulation NLFootprintSupport.
From HybridQCP Require Import CheckedSupportedTemplate.
Definition call_pre_protects (pre:nat->list nat->world->Prop) specs (impl:function_semantics) :=
 forall fn values before result after,pre fn values before ->impl fn values before result after ->
 protected_call_effect before(ps_private(specs fn)values before)after.
Theorem supported_contracts_protect_pre pred nl demand specs impl pre :
 (forall fn,supported_source_partial_contract pred nl demand impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 (forall fn values before,pre fn values before ->exists rho logical,subperm logical(wperm before) /\
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before(ps_requires(specs fn))logical) ->
 call_pre_protects pre specs impl.
Proof.
 intros Contracts Align fn values before result after Pre Run.
 destruct(Align fn values before Pre)as[rho[logical[Sub Meaning]]].
 destruct(Contracts fn rho values before logical Sub Meaning result after Run)as[returned[Effect Rest]]; exact Effect.
Qed.
Theorem actual_ready_program_effects pred nl specs impl pre rho w p after :
 call_pre_protects pre specs impl ->program_runs impl rho w p after ->
 program_contract_ready pre impl rho w p ->partitioned_calls_ready pred nl specs impl rho w p ->
 exists events,partitioned_effect_run pred nl specs impl rho w p after events.
Proof.
 intros Protect Run; induction Run; intros Safe Ready; cbn in Safe,Ready.
 - exists[]; constructor.
 - destruct H as[address[value[Addr[Eval Write]]]]; eexists; econstructor; eauto.
 - destruct Safe as[vs[dst[Args[Addr[Pre Write]]]]].
   assert(vs=values)by(eapply arguments_evaluate_deterministic; eassumption); subst vs.
   destruct(Ready values H)as[pc[Sub Source]].
   pose proof(Protect fn values w result middle Pre H1)as Effect.
   eexists; eapply PE_call with(pc:=pc)(values:=values)(address:=address)(result:=result)(middle:=middle); eassumption.
 - destruct Safe as[Sa Sb]; destruct Ready as[Ra Rb].
   destruct(IHRun1 Sa Ra)as[ea Ea]; destruct(IHRun2(Sb _ Run1)(Rb _ Run1))as[eb Eb].
   exists(ea++eb); econstructor; eauto.
 - destruct Safe as[u[Eval[Yes No]]].
   assert(u=v)by(eapply cevaluates_deterministic; eassumption); subst u.
   destruct(IHRun(Yes H0)(proj1(Ready v H)H0))as[events E]; exists events; eapply PE_if_true; eauto.
 - destruct Safe as[u[Eval[Yes No]]].
   assert(u=0)by(eapply cevaluates_deterministic; eassumption); subst u.
   destruct(IHRun(No eq_refl)(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply PE_if_false; eauto.
Qed.
Theorem actual_ready_tree_effects pred nl specs impl pre rho w p after :
 call_pre_protects pre specs impl ->tagged_tree_runs impl rho w p after ->
 tree_contract_ready pre impl rho w p ->tagged_tree_calls_ready pred nl specs impl rho w p ->
 exists events,tagged_tree_effect_run pred nl specs impl rho w p after events.
Proof.
 intros Protect Run; induction Run; intros Safe Ready; cbn in Safe,Ready.
 - destruct(@actual_ready_program_effects pred nl specs impl pre rho w p after Protect H Safe Ready)as[events E].
   exists(map Existing events); constructor; exact E.
 - destruct Safe as[Sa Sb]; destruct Ready as[Ra Rb].
   destruct(IHRun1 Sa Ra)as[ea Ea]; destruct(IHRun2(Sb _ Run1)(Rb _ Run1))as[eb Eb].
   exists(ea++eb); econstructor; eassumption.
 - destruct Safe as[u[Eval[Yes No]]].
   assert(u=v)by(eapply cevaluates_deterministic; eassumption); subst u.
   destruct(IHRun(Yes H0)(proj1(Ready v H)H0))as[events E]; exists events; eapply TTE_true; eassumption.
 - destruct Safe as[u[Eval[Yes No]]].
   assert(u=0)by(eapply cevaluates_deterministic; eassumption); subst u.
   destruct(IHRun(No eq_refl)(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply TTE_false; eassumption.
 - destruct(IHRun(proj1(proj2 Safe address entered H))(Ready address entered H))as[events E].
   eexists; eapply TTE_local; eassumption.
 - exists[]; constructor; exact H.
 - destruct(IHRun1(proj2(Safe 0 w(@BP_zero _ rho g w))v H H0)(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
   assert(tree_contract_ready pre impl rho middle(TWhile loc inv g body))as SafeTail.
   { intros count reached Prefix; apply(Safe(S count)reached). eapply body_prefix_prepend; eassumption. }
   assert(tagged_tree_calls_ready pred nl specs impl rho middle(TWhile loc inv g body))as ReadyTail.
   { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ); eapply body_prefix_prepend; eassumption. }
   destruct(IHRun2 SafeTail ReadyTail)as[eb Eb]; exists(ea++eb); eapply TTE_while_true; eassumption.
 - exists[]; constructor.
Qed.
