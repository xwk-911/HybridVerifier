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
From HybridQCP Require Import CallMachineEntryBind CheckedParameterFunction.
From HybridQCP Require Import CallParameterBinding ParameterReturningMachine.
From HybridQCP Require Import ActualParameterCall.
From HybridQCP Require Import TaggedTreePrefixMachine.
From HybridQCP Require Import SourceFunctionDispatch.
From HybridQCP Require Import RecursiveFunctionReturns.
Inductive recursive_frame :=
 | RF_tree_next(p:tagged_statement)
 | RF_program_next(p:program)
 | RF_program_tree
 | RF_local_leave(address T:nat)(saved:cenv)
 | RF_function_return(expression:cexpr)(slots:list(nat*nat))(saved:cenv)
 | RF_call_write(address T:nat).
Inductive recursive_control :=
 | RC_dispatch(fn:nat)(args:list nat)(w:world)
 | RC_tree(p:tagged_statement)(w:world)
 | RC_program(p:program)(w:world)
 | RC_tree_done(w:world)
 | RC_program_done(w:world)
 | RC_value(value:nat)(w:world).
Definition recursive_configuration :=(recursive_control*list recursive_frame)%type.
Definition recursive_control_world c :=match c with
 |RC_dispatch _ _ w|RC_tree _ w|RC_program _ w|RC_tree_done w|RC_program_done w|RC_value _ w=>w end.
Definition recursive_outcome(c:recursive_configuration) :=match c with (RC_value v w,[])=>Some(v,w)|_=>None end.
Inductive recursive_step(rho:valuation)(functions:nat->option source_function_code) :recursive_configuration->recursive_configuration->Prop :=
 | RS_dispatch fn args before f bs entry addresses stack :functions fn=Some f ->
   bind_call_parameters(function_formals f)args=Some bs ->parameters_run rho before bs entry addresses ->
   recursive_step rho functions(RC_dispatch fn args before,stack)
   (RC_tree(function_body f)entry,RF_function_return(function_return f)(initialized_parameter_slots bs addresses)(wenv before)::stack)
 | RS_tree_program p w stack :recursive_step rho functions(RC_tree(TProgram p)w,stack)(RC_program p w,RF_program_tree::stack)
 | RS_tree_sequence a b w stack :recursive_step rho functions(RC_tree(TSequence a b)w,stack)(RC_tree a w,RF_tree_next b::stack)
 | RS_tree_true g a b w stack v :cevaluates rho w g v ->v<>0 ->
   recursive_step rho functions(RC_tree(TConditional g a b)w,stack)(RC_tree a w,stack)
 | RS_tree_false g a b w stack :cevaluates rho w g 0 ->
   recursive_step rho functions(RC_tree(TConditional g a b)w,stack)(RC_tree b w,stack)
 | RS_local loc x T p w stack a entered :concrete_declare w x T a entered ->
   recursive_step rho functions(RC_tree(TLocal loc x T p)w,stack)(RC_tree p entered,RF_local_leave a T(wenv w)::stack)
 | RS_while_true loc inv g p w stack v :cevaluates rho w g v ->v<>0 ->
   recursive_step rho functions(RC_tree(TWhile loc inv g p)w,stack)(RC_tree p w,RF_tree_next(TWhile loc inv g p)::stack)
 | RS_while_false loc inv g p w stack :cevaluates rho w g 0 ->
   recursive_step rho functions(RC_tree(TWhile loc inv g p)w,stack)(RC_tree_done w,stack)
 | RS_rewrite loc lhs rhs select upd w stack :recursive_step rho functions(RC_tree(TRewrite loc lhs rhs select upd)w,stack)(RC_tree_done w,stack)
 | RS_skip w stack :recursive_step rho functions(RC_program PSkip w,stack)(RC_program_done w,stack)
 | RS_assign loc lhs rhs T w after stack :assignment_executes rho w lhs rhs T after ->
   recursive_step rho functions(RC_program(PAssign loc lhs rhs T)w,stack)(RC_program_done after,stack)
 | RS_call loc fn es x T w values a stack :arguments_evaluate rho w es values ->wenv w x=Some a ->
   recursive_step rho functions(RC_program(PCall loc fn es x T)w,stack)(RC_dispatch fn values w,RF_call_write a T::stack)
 | RS_program_sequence a b w stack :recursive_step rho functions(RC_program(PSeq a b)w,stack)(RC_program a w,RF_program_next b::stack)
 | RS_program_true g a b w stack v :cevaluates rho w g v ->v<>0 ->
   recursive_step rho functions(RC_program(PIf g a b)w,stack)(RC_program a w,stack)
 | RS_program_false g a b w stack :cevaluates rho w g 0 ->
   recursive_step rho functions(RC_program(PIf g a b)w,stack)(RC_program b w,stack)
 | RS_program_next p w stack :recursive_step rho functions(RC_program_done w,RF_program_next p::stack)(RC_program p w,stack)
 | RS_program_tree w stack :recursive_step rho functions(RC_program_done w,RF_program_tree::stack)(RC_tree_done w,stack)
 | RS_tree_next p w stack :recursive_step rho functions(RC_tree_done w,RF_tree_next p::stack)(RC_tree p w,stack)
 | RS_local_leave a T saved w after stack :concrete_leave w a T saved after ->
   recursive_step rho functions(RC_tree_done w,RF_local_leave a T saved::stack)(RC_tree_done after,stack)
 | RS_function_return expression slots saved w value after stack :
   return_cleanup_executes rho w expression(literal_cleanup_slots slots)saved value after ->
   recursive_step rho functions(RC_tree_done w,RF_function_return expression slots saved::stack)(RC_value value after,stack)
 | RS_call_write a T w value after stack :concrete_write w a T value after ->
   recursive_step rho functions(RC_value value w,RF_call_write a T::stack)(RC_program_done after,stack).
Definition recursive_source_machine rho functions :=@CallMachine recursive_configuration
 (fun fn args w=>(RC_dispatch fn args w,[]))(recursive_step rho functions)recursive_outcome.
Lemma recursive_step_pending rho functions initial next :recursive_step rho functions initial next ->recursive_outcome initial=None.
Proof. intro Step; destruct Step; reflexivity. Qed.
Lemma recursive_outcome_shape c value after :recursive_outcome c=Some(value,after) ->c=(RC_value value after,[]).
Proof. destruct c as[c stack]; destruct c; destruct stack; cbn; intro Eq; try discriminate; inversion Eq; reflexivity. Qed.
Theorem recursive_step_finite rho functions initial next :recursive_step rho functions initial next ->
 finite_world(recursive_control_world(fst initial)) ->finite_world(recursive_control_world(fst next)).
Proof.
 intro Step; destruct Step; cbn; intro Fin; try exact Fin.
 - eapply parameters_finite; eassumption.
 - inversion H; subst; apply declaration_keeps_finiteness; exact Fin.
 - destruct H as[a[v[A[E Write]]]]; eapply write_preserves_finiteness; eassumption.
 - inversion H; subst; apply leave_keeps_finiteness; exact Fin.
 - destruct H as[Eval Cleanup]; eapply parameters_cleanup_finite; eassumption.
 - eapply write_preserves_finiteness; eassumption.
Qed.
Theorem recursive_prefix_finite rho functions n initial reached :
 call_prefix(recursive_source_machine rho functions)n initial reached ->
 finite_world(recursive_control_world(fst initial)) ->finite_world(recursive_control_world(fst reached)).
Proof.
 intro Prefix; induction Prefix; intro Fin; [exact Fin|]. apply IHPrefix.
 exact(@recursive_step_finite rho functions c next H0 Fin).
Qed.
Theorem recursive_machine_returns_finite rho functions fn args before value after :
 finite_world before ->machine_returns(recursive_source_machine rho functions)fn args before value after ->finite_world after.
Proof.
 intros Fin(n & reached & Prefix & Returned).
 apply recursive_outcome_shape in Returned; subst reached.
 exact(recursive_prefix_finite Prefix Fin).
Qed.
