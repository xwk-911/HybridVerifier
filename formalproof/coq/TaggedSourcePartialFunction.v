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
Definition tagged_function_prefix_correct pred nl impl rho w f :=
 tagged_tree_prefix_safe impl rho w(tagged_function_body f) /\
 forall after,tagged_tree_runs(machine_returns impl)rho w(tagged_function_body f)after ->
 finite_world after /\exists owned,subperm owned(wperm after) /\read_source_meaning pred nl rho[]after(tagged_function_ensure f)owned.
Theorem verify_tagged_function_partial_entry_raw_sound fuel canonical check table nl cert wu cu du lu specs code config initial f n log final demand checker impl rho w private logical :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config(tagged_function_body f) ->
 finite_world w ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(tagged_function_vars specs f) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w(tagged_function_require f)logical ->subperm logical(wperm w) ->disjoint logical private ->
 verify_tagged_function_raw fuel canonical check table nl cert wu cu du lu specs code config initial f n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_function_prefix_correct(recursive_read_predicates canonical table nl)nl impl rho w f.
Proof.
 intros Interfaces Resources Fin Model Wf Bound Vars Private SubPrivate Pre SubLogical Apart Run Valid.
 pose proof(tagged_partial_tree_base_interfaces Interfaces)as Base.
 pose proof Base as[Checker Canonical Sound Local Demand Declarations Coverage Policy WU WS CU CS Contracts CalleeSafe Selectors].
 unfold tagged_function_vars in Vars; apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bbody Bpost].
 destruct(@well_formed_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho initial w[](tagged_function_require f)n logical private 0 log
 (verify_tagged_after_pre fuel canonical check table nl cert wu cu du lu specs code config initial f)final Model Wf Bound
 ltac:(intros x F; contradiction)Bpre Pre Private SubPrivate SubLogical Apart
 (verify_tagged_after_pre_keeps fuel canonical check table nl cert wu cu du lu specs code config initial f)Run Valid)
 as(rho1 & next & pre & logs & done & Agree & Le & Bstate & Mpre & Wpre & Next & Vlogs & Vdone).
 unfold verify_tagged_after_pre in Next.
 destruct(well_formed_tagged_source fuel canonical check table nl(mixed_ensure_check_base initial pre)[](tagged_function_ensure f)next 0 logs
 (fun _ _ ll=>(true,ll)))as[wellformed checked_log]eqn:EnsureCheck.
 destruct(exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config pre(tagged_function_body f)next checked_log
 (tagged_function_post fuel canonical table nl cert f))as[executed final_log]eqn:BodyRun.
 injection Next as Accepted Eq; subst done; apply andb_true_iff in Accepted as[-> ->].
 pose proof(@exec_tagged_tree_partial_entry_sound fuel canonical table(tagged_function_body f)nl impl cert check wu cu du lu specs code config pre w rho1 next checked_log
 (tagged_function_post fuel canonical table nl cert f)final_log demand checker Interfaces Resources Mpre Wpre Bstate
 (@below_mono n next _ Le Bbody)Fin(tagged_function_post_keeps fuel canonical table nl cert f)BodyRun Vdone)as Body.
 pose proof(@tagged_partial_ready_result_rebase specs(recursive_read_predicates canonical table nl) nl impl rho rho1 w n next(tagged_function_body f)
 (tagged_function_post fuel canonical table nl cert f)Agree Le Bbody Body)as[[Safe Ready]All].
 split; [exact Safe|]; intros after Actual; split.
 - exact(@tagged_tree_finite(machine_returns impl) rho w(tagged_function_body f)after(tagged_partial_tree_finite_calls Interfaces)Actual Fin).
 - destruct(All after Actual)as(rho2 & last & out & ll & lf & A2 & Le2 & Mout & Wout & Bout & Checked & VL & VF).
   destruct(@consume_tagged_source_exit_reflects fuel canonical table nl cert(fun _=>true)out[](tagged_function_ensure f)last 0 ll
   (fun _ remaining=>(true,remaining))lf rho2 after Canonical Mout Bout ltac:(intros x F; contradiction)
   (@below_mono n last _ Le2 Bpost)ltac:(intros st remaining v H; exact H)Checked VF)as(owned & Sub & Post).
   exists owned; split; [exact Sub|].
   apply(@read_source_agree(tagged_function_ensure f)(recursive_read_predicates canonical table nl)nl rho rho2[]after owned
   (bounded_agreement Bpost A2)); exact Post.
Qed.
Theorem verify_tagged_function_partial_entry_sound fuel canonical check table nl cert wu cu du lu specs code config initial f n demand checker impl rho w private logical :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config(tagged_function_body f) ->
 finite_world w ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(tagged_function_vars specs f) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w(tagged_function_require f)logical ->subperm logical(wperm w) ->disjoint logical private ->
 verify_tagged_function fuel canonical check table nl cert wu cu du lu specs code config initial f n checker=true ->
 tagged_function_prefix_correct(recursive_read_predicates canonical table nl)nl impl rho w f.
Proof.
 intros Interfaces Resources Fin Model Wf Bound Vars Private SubPrivate Pre SubLogical Apart Accepted.
 unfold verify_tagged_function in Accepted.
 destruct(verify_tagged_function_raw fuel canonical check table nl cert wu cu du lu specs code config(State(freeze initial)[])f n[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply(@verify_tagged_function_partial_entry_raw_sound fuel canonical check table nl cert wu cu du lu specs code config(State(freeze initial)[])f n[]log demand checker impl rho w private logical); try eassumption.
 eapply accepted_log_valid; [exact(source_prefix_checker(tagged_partial_tree_base_interfaces Interfaces))|exact Accepted].
Qed.

Theorem verify_tagged_function_machine_sound fuel canonical check table nl cert wu cu du lu specs code config initial f n demand checker impl rho w private logical :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config(tagged_function_body f) ->
 finite_world w ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(tagged_function_vars specs f) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w(tagged_function_require f)logical ->subperm logical(wperm w) ->disjoint logical private ->
 verify_tagged_function fuel canonical check table nl cert wu cu du lu specs code config initial f n checker=true ->
 machine_call_safe(tree_operational_machine impl rho(tagged_function_body f))0[]w /\
 forall value after,machine_returns(tree_operational_machine impl rho(tagged_function_body f))0[]w value after ->
 finite_world after /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]after(tagged_function_ensure f)owned.
Proof.
 intros Interfaces Resources Fin Model Wf Bound Vars Private SubPrivate Pre SubLogical Apart Accepted.
 destruct(@verify_tagged_function_partial_entry_sound fuel canonical check table nl cert wu cu du lu specs code config initial f n demand checker impl rho w private logical
 Interfaces Resources Fin Model Wf Bound Vars Private SubPrivate Pre SubLogical Apart Accepted)as[Safe All].
 split; [apply tagged_tree_prefix_safe_operational,Safe|].
 intros value after Returned; apply All; exact(proj2(tree_machine_returns_sound Returned)).
Qed.
