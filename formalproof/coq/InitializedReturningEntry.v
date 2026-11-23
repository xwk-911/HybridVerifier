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
Definition literal_cleanup_slots(slots:list(nat*nat)) :=map(fun slot=>(Lit(fst slot),snd slot))slots.
Lemma literal_cleanup_slot_values rho slots :cleanup_slot_values rho(literal_cleanup_slots slots)=slots.
Proof. induction slots as[|[address T]rest IH]; cbn in *; [reflexivity|f_equal; exact IH]. Qed.
Lemma return_cleanup_rebase_slots rho rho1 w expression slots slots1 saved value after :
 agree_on(cexpr_vars expression)rho rho1 ->cleanup_slot_values rho slots=cleanup_slot_values rho1 slots1 ->
 return_cleanup_executes rho w expression slots saved value after ->return_cleanup_executes rho1 w expression slots1 saved value after.
Proof.
 intros Agree Equal[Eval Cleanup]; split; [eapply cevaluates_agree; eassumption|rewrite <-Equal; exact Cleanup].
Qed.
Lemma tagged_returning_result_rebase_slots pred nl specs impl rho rho1 w saved body expression slots slots1 args post n :
 agrees_below n rho rho1 ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 cleanup_slot_values rho slots=cleanup_slot_values rho1 slots1 ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 tagged_returning_result pred nl specs impl rho1 w saved body expression slots1 args post ->
 tagged_returning_result pred nl specs impl rho w saved body expression slots args post.
Proof.
 intros Agree BodyVars Expr SlotEqual Args Post[[Safe Ready]All]; split.
 - split.
   + eapply tagged_tree_prefix_safe_agree; [|exact Safe]. intros z Member; apply Agree,BodyVars,Member.
   + eapply tagged_tree_calls_ready_agree; [|exact Ready]. intros z Member; apply Agree,BodyVars,Member.
 - intros middle Actual.
   assert(tagged_tree_runs(machine_returns impl)rho1 w body middle)as Actual1
     by(eapply(@tagged_tree_runs_agree specs); [exact Actual|exact(bounded_agreement BodyVars Agree)]).
   destruct(All middle Actual1)as[Exists After]; split.
   + destruct Exists as[value[after Return]]; exists value,after; eapply return_cleanup_rebase_slots; [|symmetry; exact SlotEqual|exact Return].
     intros z Member; apply Agree,Expr,Member.
   + intros value after Return.
     assert(return_cleanup_executes rho1 middle expression slots1 saved value after)as Return1
       by(eapply return_cleanup_rebase_slots; [exact(bounded_agreement Expr Agree)|exact SlotEqual|exact Return]).
     destruct(After value after Return1)as[Fin[Env[owned[Sub Meaning]]]]; split; [exact Fin|]. split; [exact Env|].
     exists owned; split; [exact Sub|]. rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
     apply(@read_source_agree post pred nl rho rho1(value::terms_denote rho args)after owned(bounded_agreement Post Agree)),Meaning.
Qed.
Theorem verify_initialized_returning_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression args post n checker demand declaration_checker impl rho before entry addresses logical :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->below n(terms_vars args) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->finite_world before ->parameters_run rho before bs entry addresses ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)entry require logical ->subperm logical(wperm before) ->
 verify_tagged_returning fuel canonical check table nl cert wu cu du lu specs code config loc bindings(symbolic_parameter_slots bs n)(parameter_entry bs n)
 require body expression args post(n+length bs)checker=true ->
 tagged_returning_result(recursive_read_predicates canonical table nl)nl specs impl rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args post.
Proof.
 intros Interfaces Checker Resources Params BodyVars Expr Bindings Env Args Require Post Fin Actual Pre Sub Accepted.
 pose proof(tagged_partial_tree_base_interfaces Interfaces)as Base.
 destruct(@parameter_entry_with_slots_setup(recursive_read_predicates canonical table nl)nl rho before bs n entry addresses logical
 (@recursive_read_predicates_local canonical table nl(source_prefix_nl_local Base))Params Actual Sub)
 as(rho1 & private & Agree & Model & Wf & Bound & Heap & SubPrivate & Separate & SlotEqual).
 eapply(@tagged_returning_result_rebase_slots(recursive_read_predicates canonical table nl)nl specs impl rho rho1 entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))(symbolic_parameter_slots bs n)args post n);
 [exact Agree|exact BodyVars|exact Expr|rewrite literal_cleanup_slot_values; symmetry; exact SlotEqual|exact Args|exact Post|].
 eapply(@verify_tagged_returning_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings(symbolic_parameter_slots bs n)(parameter_entry bs n)
 require body expression args post(n+length bs)demand declaration_checker checker impl rho1 entry(wenv before)logical private);
 try eassumption.
 - eapply parameters_finite; eassumption.
 - exact(@below_mono n(n+length bs)_ ltac:(lia)BodyVars).
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Expr).
 - apply symbolic_parameter_slots_bounded.
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Bindings).
 - eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env].
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Args).
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Require).
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Post).
 - rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree)).
   apply(@read_source_agree require(recursive_read_predicates canonical table nl)nl rho rho1(terms_denote rho args)entry logical(bounded_agreement Require Agree)),Pre.
 - intros z Own; apply(parameters_permissions Actual z); left; apply Sub,Own.
Qed.
