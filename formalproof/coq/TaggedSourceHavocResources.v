From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
From HybridQCP Require Import LoopBackedge WellFormedCPS PartitionedSourceProgram.

From HybridQCP Require Import LoopBodyInterface DeclarationCPS RecursiveLoopPrefixes.
From HybridQCP Require Import TaggedSourceLoopGuard.
From HybridQCP Require Import FiniteExecution.
From HybridQCP Require Import TaggedSourceLoopBody.
From HybridQCP Require Import TaggedSourceLoopPrefixes LoopControl Havoc.
From HybridQCP Require Import TaggedSourceLoopEntry.
From HybridQCP Require Import HavocExit.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceLoopExit.
From HybridQCP Require Import SourceCall TaggedSourceLoopOutcome DeclarationCPS ScopeExitCPS LexicalStack FreshCall FiniteExecution ResourceRewrite PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTree TaggedSourceLoopFrameOutcome.
From HybridQCP Require Import TaggedSourceTreeSoundness HavocFootprintWitness TaggedSourceLoopBody TaggedSourceLoopEntry TaggedSourceLoopExit TaggedSourceLoopOutcome LoopControl.
From HybridQCP Require Import TaggedSourceFrameVC.
Import ListNotations.
Set Implicit Arguments.
(* Only concrete havoc footprints, permission inclusion and environment facts.
   Seed realization, exit base models and separation are derived below. *)
Record tagged_loop_havoc_certificate pred nl impl(config:tagged_loop_configuration)rho s w n loc inv guard body :Prop := {
 tagged_havoc_prefixes :forall count reached,
 body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count reached ->
 exists frame,wenv reached=wenv w /\subperm frame(wperm reached) /\
 havoc_heap_meaning(tagged_modified(config loc s))pred rho(filter(tagged_keep_body(config loc s))(h(freeze s)))(wmem reached)frame;
 tagged_havoc_exit :forall rho1 next consumed residual logical private reads count after,
 consumed=read_logical_permission logical(union_perm logical private)reads ->subperm logical(wperm w) ->
 source_value_trace pred nl rho[]w inv logical reads ->read_source_meaning pred nl rho[]w inv logical ->
 heap_meaning pred rho(h(freeze(selected_private_context(tagged_private(config loc s))s)))(wmem w)private ->
 disjoint logical private ->heap_meaning pred rho1(h(freeze residual))(wmem w)private ->subperm private(wperm(transfer w consumed)) ->
 agrees_below n rho rho1 ->n<=next ->subperm consumed(wperm w) ->symbolic_models pred rho1(freeze residual)(transfer w consumed) ->
 heap_wf(freeze residual) ->bounded_state next residual ->hopt(freeze residual)=[] ->
 body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count after ->cevaluates rho after guard 0 ->
 tagged_cutpoint pred nl rho inv guard after ->
 exists frame po,wenv after=wenv w /\subperm frame(wperm after) /\
 havoc_heap_meaning(tagged_modified(config loc s))pred rho(filter(tagged_keep_body(config loc s))(h(freeze s)))(wmem after)frame /\
 havoc_heap_meaning(tagged_modified(config loc s))pred rho1(h(freeze residual))(wmem after)po /\subperm po(wperm after) /\subperm po frame
}.
Theorem tagged_loop_resources_from_havoc pred nl impl check config rho s w n loc inv guard body :
 models pred nl rho s w ->bounded_state n s ->below n(read_formula_vars inv) ->
 vc_valid pred nl(HVC 0(freeze(fst(loop_seed(tagged_keep_body(config loc s))(tagged_modified(config loc s))s n)))
 (tagged_local_frame_goal pred nl(fst(loop_seed(tagged_keep_body(config loc s))(tagged_modified(config loc s))s n))inv)) ->
 tagged_loop_havoc_certificate pred nl impl config rho s w n loc inv guard body ->
 tagged_loop_resources pred nl impl check config rho s w n loc inv guard body.
Proof.
 intros Model Bound Bi VC[Prefixes Exit].
 pose proof Model as[OriginalHeap[OriginalCache[Env[Path NL]]]].
 constructor.
 - intros count reached Prefix; destruct(Prefixes count reached Prefix)as[frame[Environment[Sub Shape]]].
   assert(env_matches rho(gamma(freeze s))(wenv reached))as EnvAfter by(rewrite Environment; exact Env).
   destruct(@loop_seed_same_footprint(tagged_keep_body(config loc s))(tagged_modified(config loc s))pred nl rho s n reached frame
   Bound Sub Shape EnvAfter Path)as(rho1 & Agree & Le & Seed & Wseed & Bseed & Heap).
   exists rho1; split; [exact Agree|]; split; [exact Le|]; split; [exact Seed|]; split; assumption.
 - intros rho1 next consumed residual logical private reads count after Eq SubLogical Trace Meaning PrivateOriginal Apart PrivateResidual Retained
   Agree Le Sub Residual Wf B Empty Prefix Guard Cutpoint.
   destruct(Exit rho1 next consumed residual logical private reads count after Eq SubLogical Trace Meaning PrivateOriginal Apart PrivateResidual Retained
   Agree Le Sub Residual Wf B Empty Prefix Guard Cutpoint)as(frame & po & Environment & SubFrame & FrameShape & Shape & SubPo & Included).
   intros pc SubPc InvAfter; exists po; split.
   + eapply tagged_empty_cache_exit_base; eassumption.
   + split; [exact Shape|]; split; [exact SubPo|].
     assert(env_matches rho(gamma(freeze s))(wenv after))as EnvAfter by(rewrite Environment; exact Env).
     pose proof(@tagged_seed_frame_vc_separates pred nl rho s n(tagged_keep_body(config loc s))(tagged_modified(config loc s))inv after frame pc
     Bound Bi SubFrame FrameShape EnvAfter Path VC SubPc InvAfter)as Disjoint.
     intros a Own Rest; apply(Disjoint a Own),Included,Rest.
Qed.
Fixpoint tagged_tree_havoc_resources pred nl specs impl config p :Prop :=match p with
 |TProgram _=>True
 |TSequence a b|TConditional _ a b=>tagged_tree_havoc_resources pred nl specs impl config a /\tagged_tree_havoc_resources pred nl specs impl config b
 |TLocal _ _ _ body=>tagged_tree_havoc_resources pred nl specs impl config body
 |TWhile loc inv guard body=>tagged_tree_havoc_resources pred nl specs impl config body /\
 forall s w rho n,models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->finite_world w ->
 tagged_loop_havoc_certificate pred nl impl config rho s w n loc inv guard body
 |TRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
