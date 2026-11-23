From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS ScopeExitCPS BorrowedSourceCallSound BorrowedProgramAssignment CallPrefixSafety BorrowedTreeSound BorrowedLoopExecutor BorrowedRewriteTree BorrowedProgramInstance BorrowedProgramFrameInstance BorrowedPrefixSafety TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution SourceCall ResourceRewrite.
From HybridQCP Require Import BorrowedLoopSafety BorrowedTreeSafety BorrowedTreeReadiness.

From HybridQCP Require Import FunctionReturnCleanup FunctionReturnAgreement ParameterCleanup ParameterCleanupCPS BorrowedScopeFrame BorrowedReturnPost BorrowedReturnPostFrame CallMachineReturnBind TaggedReturningMachine TaggedTreePrefixCorrespondence.
From HybridQCP Require Import BorrowedSourceTree.

From HybridQCP Require Import InitializedReturningEntry BorrowedReturningTree ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry.
From HybridQCP Require Import BorrowedParameterEntry.
From HybridQCP Require Import BorrowedRequireEntry.
From HybridQCP Require Import BorrowedReturningEntry ObservedReadPartition ObservedRequireEntry.
From HybridQCP Require Import ObservedReturningTree.
From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedProgram.


From HybridQCP Require Import BoundReadExpressions.

From HybridQCP Require Import FunctionReturnCleanup ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry ParameterCleanupCPS ParameterSourcePrecondition SourceEntryWorldTransfer.
From HybridQCP Require Import BorrowedParameterEntry.

From HybridQCP Require Import ObservedReadPartition ObservedSourceProduction.
From HybridQCP Require Import ObservedRequireEntry ReadArguments ParameterContractAbstraction ParameterContractTyping CheckedParameterFunction ParameterLocalRead.
From HybridQCP Require Import ObservedReturningEntry.
From HybridQCP Require Import ObservedParameterReturning ObservedReturningPreservation.
From HybridQCP Require Import ObservedParameterPreservation.
From HybridQCP Require Import ObservedSupportedCallFrame.
From HybridQCP Require Import CallParameterBinding.
From HybridQCP Require Import CanonicalParameterEntry.
From HybridQCP Require Import CertifiedSupportedObservedParameterReturning CertifiedSupportedObservedReturningPreservation CertifiedSupportedObservedReturningEntry CertifiedSupportedObservedReturningTree CertifiedSupportedObservedParameterPreservation CertifiedSupportedObservedSourceTree CertifiedSupportedObservedPrefixSafety CertifiedSupportedObservedPreservation.

From HybridQCP Require Import ObservedContractValuation ScopedObservedParameterPreservation.
From HybridQCP Require Import RecursiveSourceMachineCompleteness SourceFunctionDispatch RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallSubrelationInterfaces.
From HybridQCP Require Import LocalObservedRecursiveReturns CanonicalScopedObservedFunction.
From HybridQCP Require Import CheckedScopedRecursiveSoundness RecursiveEntrySafety TreeContractReady LocalObservedRecursiveReturns.
From HybridQCPWork Require Import DeclaredCallArguments ObservedAdmissionContext RecursiveSourceAdmissions CanonicalScopedObservedEntry.
Definition verify_declared_recursive_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions origins fn f :=
 check_tree_call_arguments functions(function_body f) &&
 verify_certified_supported_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code
 (checked_recursive_pre functions origins)(checked_recursive_post functions origins)config own_select
 0[](canonical_call_parameters(function_formals f)(origins fn))(function_require f)(function_body f)(function_return f)(function_ensure f)
 (origins fn+length(function_formals f))checker.
Theorem checked_recursive_source_entry_certificate fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall ambient functions origins cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(recursive_function_returns ambient functions))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(checked_recursive_pre functions origins)(checked_recursive_post functions origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_declared_recursive_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions origins fn f=true) ->
 recursive_entry_certificate(recursive_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions origins)ambient functions.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions origins cert keep select write_update call_update du lu code config own_select
 Policy WU WS CU CS DU DS LU LS CheckedFunctions.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 set(pre:=checked_recursive_pre functions origins)in *.
 set(post:=checked_recursive_post functions origins)in *.
 set(entry_pre:=recursive_source_admission pred nl demand ambient functions origins).
 assert(forall fn,observed_local_partial_contract pred nl demand ambient(recursive_function_returns ambient functions)fn(pre fn)(post fn))as Contracts.
 { eapply(@checked_recursive_source_return_contracts fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   ambient functions origins cert keep select write_update call_update du lu code config own_select Policy WU WS CU CS DU DS LU LS).
   intros fn f Found; destruct(CheckedFunctions fn f Found)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
   unfold verify_declared_recursive_function in Checked; apply andb_true_iff in Checked as[Typed Raw].
   repeat split; assumption. }
 intros fn values before[Fin[f[Found[Count[logical[Sub Pre]]]]]].
 assert(exists bs,bind_call_parameters(function_formals f)values=Some bs)as[bs Bind]by(apply bind_call_parameters_exists; symmetry; exact Count).
 exists f,bs; split; [exact Found|]. split; [exact Bind|]. split; [apply parameters_progress,Fin|].
 intros entry addresses Params.
 destruct(CheckedFunctions fn f Found)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
 unfold verify_declared_recursive_function in Checked; apply andb_true_iff in Checked as[Typed Raw].
 apply check_tree_call_arguments_iff in Typed.
 assert(pre fn=checked_function_pre(origins fn)f)as PreDefinition by(unfold pre,checked_recursive_pre; rewrite Found; reflexivity).
 change(read_source_meaning pred(supported_nl nl demand(wperm before))ambient values before(pre fn)logical)in Pre.
 rewrite PreDefinition in Pre.
 destruct(@canonical_scoped_observed_function_entry_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 (recursive_function_returns ambient functions)(declared_callable functions)entry_pre pre post cert keep select write_update call_update du lu code config own_select
 Policy WU WS CU CS DU DS LU LS(@recursive_returns_preserve_finiteness ambient functions)
 (origins fn)(function_formals f)(function_require f)(function_body f)(function_return f)(function_ensure f)
 Scoped BodyVars Expr Require Ensure Raw ambient values bs before entry addresses logical(fun _=>False)
 ltac:(apply local_observed_contract_context; exact Contracts)
 ltac:(apply recursive_source_admission_context)Typed Fin Bind Params Sub
 ltac:(intros a H; contradiction)ltac:(intros a Own H; exact H)Pre)as[Ready Returns].
 split; [apply tree_contract_recursive_ready; exact Ready|exact Returns].
Qed.

Theorem checked_recursive_source_machine_safe fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall ambient functions origins cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(recursive_function_returns ambient functions))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(checked_recursive_pre functions origins)(checked_recursive_post functions origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_declared_recursive_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions origins fn f=true) ->
 forall fn values before,recursive_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions origins fn values before ->
 machine_call_safe(recursive_source_machine ambient functions)fn values before.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions origins cert keep select write_update call_update du lu code config own_select
 Policy WU WS CU CS DU DS LU LS CheckedFunctions fn values before Pre.
 apply(@recursive_entry_certified_safe(recursive_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions origins)ambient functions fn values before);
 [|exact Pre].
 eapply checked_recursive_source_entry_certificate; eassumption.
Qed.
