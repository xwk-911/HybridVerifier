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
From HybridQCP Require Import PartitionedSourceProgram.
From HybridQCP Require Import MixedVerify.
From HybridQCP Require Import TaggedSourceWellFormed.
From HybridQCP Require Import DeclarationCPS FiniteExecution.
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeSoundness TaggedSourceTreeErasure.
From HybridQCP Require Import MixedTree.
From HybridQCP Require Import TaggedSourceTreeFunction.
From HybridQCP Require Import TaggedSourceSyntaxResources TaggedSourceSyntaxSoundness.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceEntryResources TaggedSourceEntrySoundness.
From HybridQCP Require Import CallPrefixSafety TaggedTreePrefixSafety TaggedTreePrefixMachine TaggedTreePrefixCorrespondence.
From HybridQCP Require Import PartitionedSourcePrefixProgram.
From HybridQCP Require Import TaggedSourcePartialTreeInterface TaggedSourcePartialTreeSoundness.
From HybridQCP Require Import ParameterInitialization ParameterVerify.
From HybridQCP Require Import TaggedSourcePartialFunction TaggedSourcePrefixAgreement.
Lemma tagged_function_prefix_correct_rebase specs pred nl impl rho rho1 n w f :
 agrees_below n rho rho1 ->below n(tagged_function_vars specs f) ->
 tagged_function_prefix_correct pred nl impl rho1 w f ->tagged_function_prefix_correct pred nl impl rho w f.
Proof.
 intros Agree Vars[Safe All]; unfold tagged_function_vars in Vars.
 apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bbody Bpost].
 split.
 - eapply(@tagged_tree_prefix_safe_agree(tagged_function_body f)specs impl rho1 rho w);
   [intros z Member; apply Agree,Bbody,Member|exact Safe].
 - intros after Actual.
   assert(tagged_tree_runs(machine_returns impl)rho1 w(tagged_function_body f)after)as Run.
   { eapply(@tagged_tree_runs_agree specs); [exact Actual|exact(bounded_agreement Bbody Agree)]. }
   destruct(All after Run)as[Fin[owned[Sub Post]]]; split; [exact Fin|]. exists owned; split; [exact Sub|].
   apply(@read_source_agree(tagged_function_ensure f)pred nl rho rho1[]after owned(bounded_agreement Bpost Agree)),Post.
Qed.

Theorem verify_tagged_initialized_parameters_sound fuel canonical check table nl cert wu cu du lu specs code config f bs n checker demand declaration_checker impl rho before entry addresses logical :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config(tagged_function_body f) ->
 below n(parameter_vars bs) ->below n(tagged_function_vars specs f) ->finite_world before ->
 parameters_run rho before bs entry addresses ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]entry(tagged_function_require f)logical ->subperm logical(wperm before) ->
 verify_tagged_function fuel canonical check table nl cert wu cu du lu specs code config(parameter_entry bs n)f(n+length bs)checker=true ->
 tagged_function_prefix_correct(recursive_read_predicates canonical table nl)nl impl rho entry f.
Proof.
 intros Interfaces Checker Resources Bparams Bfunction Fin Actual Pre Sub Accepted.
 pose proof(tagged_partial_tree_base_interfaces Interfaces)as Base.
 assert(predicates_local(recursive_read_predicates canonical table nl))as Local
   by(apply recursive_read_predicates_local; exact(source_prefix_nl_local Base)).
 destruct(@parameter_entry_setup(recursive_read_predicates canonical table nl)nl rho before bs n entry addresses logical Local Bparams Actual Sub)
 as(rho1 & private & Agree & Model & Wf & Bound & Heap & SubPrivate & Separate).
 apply(@tagged_function_prefix_correct_rebase specs(recursive_read_predicates canonical table nl)nl impl rho rho1 n entry f Agree Bfunction).
 unfold verify_tagged_function in Accepted.
 destruct(verify_tagged_function_raw fuel canonical check table nl cert wu cu du lu specs code config
 (State(freeze(parameter_entry bs n))[])f(n+length bs)[])as[ok logs]eqn:Run.
 apply andb_true_iff in Accepted as[-> Valid].
 eapply(@verify_tagged_function_partial_entry_raw_sound fuel canonical check table nl cert wu cu du lu specs code config
 (State(freeze(parameter_entry bs n))[])f(n+length bs)[]logs demand declaration_checker impl rho1 entry private logical).
 - exact Interfaces.
 - exact Resources.
 - eapply parameters_finite; eassumption.
 - exact Model.
 - exact Wf.
 - exact Bound.
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Bfunction).
 - exact Heap.
 - exact SubPrivate.
 - apply(@read_source_agree(tagged_function_require f)(recursive_read_predicates canonical table nl)nl rho rho1[]entry logical).
   + apply bounded_agreement with(n:=n); [apply below_app in Bfunction; exact(proj1 Bfunction)|exact Agree].
   + exact Pre.
 - intros z Own; apply(parameters_permissions Actual z); left; apply Sub,Own.
 - exact Separate.
 - exact Run.
 - eapply accepted_log_valid; eassumption.
Qed.

Theorem verify_tagged_initialized_parameters_machine_sound fuel canonical check table nl cert wu cu du lu specs code config f bs n checker demand declaration_checker impl rho before entry addresses logical :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config(tagged_function_body f) ->
 below n(parameter_vars bs) ->below n(tagged_function_vars specs f) ->finite_world before ->
 parameters_run rho before bs entry addresses ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]entry(tagged_function_require f)logical ->subperm logical(wperm before) ->
 verify_tagged_function fuel canonical check table nl cert wu cu du lu specs code config(parameter_entry bs n)f(n+length bs)checker=true ->
 machine_call_safe(tree_operational_machine impl rho(tagged_function_body f))0[]entry /\
 forall value after,machine_returns(tree_operational_machine impl rho(tagged_function_body f))0[]entry value after ->
 finite_world after /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]after(tagged_function_ensure f)owned.
Proof.
 intros Interfaces Checker Resources Bparams Bfunction Fin Actual Pre Sub Accepted.
 destruct(@verify_tagged_initialized_parameters_sound fuel canonical check table nl cert wu cu du lu specs code config f bs n checker demand declaration_checker impl rho before entry addresses logical
 Interfaces Checker Resources Bparams Bfunction Fin Actual Pre Sub Accepted)as[Safe All].
 split; [apply tagged_tree_prefix_safe_operational,Safe|].
 intros value after Returned; apply All; exact(proj2(tree_machine_returns_sound Returned)).
Qed.
