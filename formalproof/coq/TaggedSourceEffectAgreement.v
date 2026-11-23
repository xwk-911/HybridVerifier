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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceCall.

From HybridQCP Require Import PartitionedSourceProgram PartitionedSourceEffects TaggedSourceTree TaggedSourceTreeEffects StructuredEffects RecursiveLoopPrefixes AssignmentCPS SourceExec.
Theorem partitioned_effect_run_agree pred nl specs impl rho rho' w p after events :
 partitioned_effect_run pred nl specs impl rho w p after events ->
 agree_on(partitioned_program_vars specs p)rho rho' ->
 partitioned_effect_run pred nl specs impl rho' w p after events.
Proof.
 intro Run; induction Run; intro Agree; cbn in Agree.
 - constructor.
 - econstructor; [eapply addresses_agree; [|exact H]|eapply cevaluates_agree; [|exact H0]|exact H1];
   intros z Hz; apply Agree,in_or_app; auto.
 - econstructor; [eapply arguments_evaluate_agree; [|exact H]|exact H0|exact H1| |exact H3|exact H4|exact H5].
   + intros z Hz; apply Agree,in_or_app; auto.
   + apply(@read_source_agree(ps_requires(specs fn))pred nl rho rho' values w pc); [|exact H2].
     intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
 - econstructor; [apply IHRun1|apply IHRun2]; intros z Hz; apply Agree,in_or_app; auto.
 - eapply PE_if_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
   intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply PE_if_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
   intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
Qed.
Theorem tagged_tree_effect_run_agree pred nl specs impl rho rho' w p after events :
 tagged_tree_effect_run pred nl specs impl rho w p after events ->
 agree_on(tagged_tree_vars specs p)rho rho' ->
 tagged_tree_effect_run pred nl specs impl rho' w p after events.
Proof.
 intro Run; induction Run; intro Agree; cbn in Agree.
 - constructor; eapply partitioned_effect_run_agree; eassumption.
 - econstructor; [apply IHRun1|apply IHRun2]; intros z Hz; apply Agree,in_or_app; auto.
 - eapply TTE_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
   intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply TTE_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
   intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply TTE_local; [exact H|apply IHRun,Agree|exact H0].
 - constructor; eapply cevaluates_agree; [|exact H].
   intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply TTE_while_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun1|apply IHRun2];
   intros z Hz; apply Agree; cbn in Hz; repeat rewrite in_app_iff in *; tauto.
 - constructor.
Qed.
Theorem tagged_tree_effect_prefix_agree pred nl specs impl rho rho' guard body initial count after events :
 tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
 agree_on(cexpr_vars guard++tagged_tree_vars specs body)rho rho' ->
 tagged_tree_effect_prefix pred nl specs impl rho' guard body initial count after events.
Proof.
 intro Prefix; induction Prefix; intro Agree; [constructor|].
 eapply TTEP_step; [apply IHPrefix,Agree|eapply cevaluates_agree; [|exact H]|exact H0|eapply tagged_tree_effect_run_agree; [exact H1|]];
 intros z Hz; apply Agree,in_or_app; auto.
Qed.
