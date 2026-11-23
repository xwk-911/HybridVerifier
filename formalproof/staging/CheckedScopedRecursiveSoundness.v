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

From HybridQCPWork Require Import ObservedContractValuation ScopedObservedParameterPreservation.
From HybridQCP Require Import RecursiveSourceMachineCompleteness SourceFunctionDispatch RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallSubrelationInterfaces.
From HybridQCPWork Require Import LocalObservedRecursiveReturns CanonicalScopedObservedFunction.
Definition checked_function_pre origin f :=abstract_parameter_contract(canonical_call_parameters(function_formals f)origin)0(function_require f).
Definition checked_function_post origin f :=abstract_parameter_contract(canonical_call_parameters(function_formals f)origin)1(function_ensure f).
Definition checked_recursive_pre(functions:nat->option source_function_code)(origins:nat->nat)fn :=match functions fn with
 |Some f=>checked_function_pre(origins fn)f
 |None=>ReadAtom(ReadPure(fun _=>False))[] end.
Definition checked_recursive_post(functions:nat->option source_function_code)(origins:nat->nat)fn :=match functions fn with
 |Some f=>checked_function_post(origins fn)f
 |None=>ReadAtom ReadEmp[] end.
Theorem checked_recursive_source_return_contracts fuel canonical check table nl demand checker :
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
 verify_certified_supported_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code
 (checked_recursive_pre functions origins)(checked_recursive_post functions origins)config own_select
 0[](canonical_call_parameters(function_formals f)(origins fn))(function_require f)(function_body f)(function_return f)(function_ensure f)
 (origins fn+length(function_formals f))checker=true) ->
 forall fn,observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient
 (recursive_function_returns ambient functions)fn(checked_recursive_pre functions origins fn)(checked_recursive_post functions origins fn).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions origins cert keep select write_update call_update du lu code config own_select
 Policy WU WS CU CS DU DS LU LS CheckedFunctions.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 set(pre:=checked_recursive_pre functions origins)in *.
 set(post:=checked_recursive_post functions origins)in *.
 apply recursive_local_observed_contract_closure.
 intros R Included Contracts fn values before value after f bs entry addresses middle Found Bind Params Body Return.
 intros rho logical private Agreement LogicalSub PrivateSub Apart Pre.
 apply agree_app in Agreement as[PreAgree PostAgree].
 assert(pre fn=checked_function_pre(origins fn)f)as PreDefinition by(unfold pre,checked_recursive_pre; rewrite Found; reflexivity).
 assert(post fn=checked_function_post(origins fn)f)as PostDefinition by(unfold post,checked_recursive_post; rewrite Found; reflexivity).
 assert(read_source_meaning pred(supported_nl nl demand(wperm before))ambient values before(pre fn)logical)as AmbientPre.
 { apply(@read_source_agree(pre fn)pred(supported_nl nl demand(wperm before))ambient rho values before logical PreAgree); exact Pre. }
 rewrite PreDefinition in AmbientPre.
 destruct(CheckedFunctions fn f Found)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
 assert(call_updater_sound pred nl(interpreted_call R)call_update)as Update.
 { eapply call_updater_subrelation; [exact Included|exact CU]. }
 pose proof(@canonical_scoped_observed_function_return_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 R pre post cert keep select write_update call_update du lu code config own_select Policy WU WS Update CS DU DS LU LS
 (origins fn)(function_formals f)(function_require f)(function_body f)(function_return f)(function_ensure f)
 Scoped BodyVars Expr Require Ensure Checked ambient values bs before entry addresses middle value after logical private
 ltac:(apply local_observed_contract_context; exact Contracts)Bind Params LogicalSub PrivateSub Apart AmbientPre Body Return)as Result.
 destruct Result as[Effect[returned[Meaning[Sub Separate]]]]; split; [exact Effect|]. exists returned; split; [|auto].
 change(read_source_meaning pred nl ambient(value::values)after(checked_function_post(origins fn)f)returned)in Meaning.
 rewrite <-PostDefinition in Meaning.
 apply(@read_source_agree(post fn)pred nl ambient rho(value::values)after returned PostAgree); exact Meaning.
Qed.

Theorem checked_recursive_source_machine_contracts fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall ambient functions origins cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns(recursive_source_machine ambient functions)))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(checked_recursive_pre functions origins)(checked_recursive_post functions origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_certified_supported_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code
 (checked_recursive_pre functions origins)(checked_recursive_post functions origins)config own_select
 0[](canonical_call_parameters(function_formals f)(origins fn))(function_require f)(function_body f)(function_return f)(function_ensure f)
 (origins fn+length(function_formals f))checker=true) ->
 forall fn,observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient
 (machine_returns(recursive_source_machine ambient functions))fn(checked_recursive_pre functions origins fn)(checked_recursive_post functions origins fn).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions origins cert keep select write_update call_update du lu code config own_select
 Policy WU WS CU CS DU DS LU LS CheckedFunctions.
 apply recursive_local_observed_machine_contract.
 eapply(@checked_recursive_source_return_contracts fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 ambient functions origins cert keep select write_update call_update du lu code config own_select Policy WU WS);
 [|exact CS|exact DU|exact DS|exact LU|exact LS|exact CheckedFunctions].
 eapply call_updater_subrelation; [|exact CU]. intros fn values before value after Actual; apply recursive_machine_returns_complete,Actual.
Qed.
