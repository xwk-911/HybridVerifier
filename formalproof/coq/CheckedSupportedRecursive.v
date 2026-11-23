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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceTreeSoundness TaggedSourceTreeEffects PartitionedSourcePreconditions.
From HybridQCP Require Import TaggedSourceTreeReadiness TaggedSourceSyntaxResources.
From HybridQCP Require Import TaggedSourceSyntaxSoundness.
From HybridQCP Require Import TaggedSourceEntryResources.
From HybridQCP Require Import CallPrefixSafety TaggedTreePrefixSafety PartitionedSourcePrefixProgram.
From HybridQCP Require Import PartitionedSourcePrefixReady TaggedSourcePrefixAgreement TaggedSourcePartialTreeInterface.
From HybridQCP Require Import TaggedSourcePartialTreeSoundness FunctionReturnCleanup FunctionReturnSourcePost ParameterCleanup ParameterCleanupCPS.
From HybridQCP Require Import FunctionReturnAgreement.
From HybridQCP Require Import TaggedSourceWellFormed.
From HybridQCP Require Import TaggedReturningBody TaggedReturningMachine CallMachineReturnBind.
From HybridQCP Require Import ParameterInitialization ParameterVerify ParameterCleanupEntry.
From HybridQCP Require Import TaggedReturningEntry ParameterInitializationSlots.
From HybridQCP Require Import InitializedReturningEntry SourceEntryWorldTransfer ParameterSourcePrecondition.
From HybridQCP Require Import ParameterContractAbstraction.
From HybridQCP Require Import ParameterContractTyping AbstractedParameterReturning.
From HybridQCP Require Import CheckedParameterFunction ContractTreeInterface.
From HybridQCP Require Import ContractReturningEntry AbstractedContractReturning.
From HybridQCP Require Import RecursiveEntrySafety RecursiveSourceMachine RecursiveFunctionReturns SourceFunctionDispatch CallParameterBinding TreeContractReady.
From HybridQCP Require Import SupportedReturningEntry.
From HybridQCP Require Import CheckedSupportedFunction.
From HybridQCP Require Import SupportedFunctionParameters SupportedTreeInterface SupportedProgramReady.
Definition checked_supported_recursive_admissions (call_pre:nat->list nat->world->Prop)rho functions canonical check table nl cert wu cu du lu specs checker demand :=
 forall fn args before,call_pre fn args before ->exists fuel code config loc f bs bindings n logical,
 functions fn=Some f /\bind_call_parameters(function_formals f)args=Some bs /\finite_world before /\
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config(function_body f) /\
 below n(tagged_tree_vars specs(function_body f)) /\below n(cexpr_vars(function_return f)) /\
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) /\env_matches rho bindings(wenv before) /\
 below n(read_formula_vars(function_require f)) /\below n(read_formula_vars(function_ensure f)) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho
 (terms_denote rho(map parameter_value bs))before(abstract_parameter_contract bs 0(function_require f))logical /\
 subperm logical(wperm before) /\
 verify_supported_function_parameters demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 (function_require f)(function_body f)(function_return f)(function_ensure f)n checker=true.
Theorem checked_supported_recursive_certificate call_pre rho functions canonical check table nl cert wu cu du lu specs checker demand declaration_checker :
 tagged_supported_tree_interfaces call_pre canonical table nl cert check wu cu du lu specs(recursive_function_returns rho functions)demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 checked_supported_recursive_admissions call_pre rho functions canonical check table nl cert wu cu du lu specs checker demand ->
 recursive_entry_certificate call_pre rho functions.
Proof.
 intros Interfaces Checker Admissions fn args before Pre.
 destruct(Admissions fn args before Pre)as(fuel & code & config & loc & f & bs & bindings & n & logical & Found & Bound & Fin & Resources & BodyVars & Expr & Bindings & Env & Require & Post & SourcePre & Sub & Accepted).
 exists f,bs; split; [exact Found|]. split; [exact Bound|]. split.
 - apply parameters_progress; exact Fin.
 - intros entry addresses Actual.
   assert(below n(parameter_vars bs))as Params.
   { rewrite(@bind_call_parameters_variables(function_formals f)args bs Bound); intros z Member; contradiction. }
   destruct(@verify_supported_function_parameters_sound call_pre fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
   (function_require f)(function_body f)(function_return f)(function_ensure f)n checker demand declaration_checker(recursive_function_returns rho functions)rho before entry addresses logical
   Interfaces Checker Resources Params BodyVars Expr Bindings Env Require Post Fin Actual SourcePre Sub Accepted)as[[Ready Calls]Returns].
   split.
   + apply tree_contract_recursive_ready; exact Ready.
   + intros middle Run; exact(proj1(Returns middle Run)).
Qed.
Theorem checked_supported_recursive_safe call_pre rho functions canonical check table nl cert wu cu du lu specs checker demand declaration_checker :
 tagged_supported_tree_interfaces call_pre canonical table nl cert check wu cu du lu specs(recursive_function_returns rho functions)demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 checked_supported_recursive_admissions call_pre rho functions canonical check table nl cert wu cu du lu specs checker demand ->
 forall fn args before,call_pre fn args before ->machine_call_safe(recursive_source_machine rho functions)fn args before.
Proof.
 intros Interfaces Checker Admissions fn args before Pre.
 apply(@recursive_entry_certified_safe call_pre rho functions fn args before); [|exact Pre].
 eapply checked_supported_recursive_certificate; eassumption.
Qed.

Theorem checked_supported_recursive_ensures call_pre rho functions canonical check table nl cert wu cu du lu specs checker demand declaration_checker fn args before value after f :
 tagged_supported_tree_interfaces call_pre canonical table nl cert check wu cu du lu specs(recursive_function_returns rho functions)demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 checked_supported_recursive_admissions call_pre rho functions canonical check table nl cert wu cu du lu specs checker demand ->
 call_pre fn args before ->functions fn=Some f ->recursive_function_returns rho functions fn args before value after ->
 finite_world after /\wenv after=wenv before /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho(value::args)after(function_ensure f)owned.
Proof.
 intros Interfaces Checker Admissions Pre Found Actual.
 destruct(Admissions fn args before Pre)as(fuel & code & config & loc & f1 & bs & bindings & n & logical & Found1 & Bound & Fin & Resources & BodyVars & Expr & Bindings & Env & Require & Post & SourcePre & Sub & Accepted).
 rewrite Found in Found1; injection Found1 as Equal; subst f1.
 apply recursive_function_returns_unfold in Actual.
 destruct Actual as(f2 & bs2 & entry & addresses & middle & Found2 & Bound2 & ParamsRun & BodyRun & Return).
 rewrite Found in Found2; injection Found2 as Equal; subst f2.
 rewrite Bound in Bound2; injection Bound2 as Equal; subst bs2.
 assert(below n(parameter_vars bs))as Params.
 { rewrite(@bind_call_parameters_variables(function_formals f)args bs Bound); intros z Member; contradiction. }
 destruct(@verify_supported_function_parameters_sound call_pre fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 (function_require f)(function_body f)(function_return f)(function_ensure f)n checker demand declaration_checker(recursive_function_returns rho functions)rho before entry addresses logical
 Interfaces Checker Resources Params BodyVars Expr Bindings Env Require Post Fin ParamsRun SourcePre Sub Accepted)as[Ready Returns].
 destruct(Returns middle BodyRun)as[Progress Ensures].
 specialize(Ensures value after Return).
 rewrite (@bind_call_parameters_denote (function_formals f) args bs rho Bound) in Ensures.
 exact Ensures.
Qed.
