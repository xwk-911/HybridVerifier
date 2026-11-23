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
Definition tagged_returning_result pred nl specs impl rho w saved body expression slots args post :=
 tagged_tree_prefix_ready_safe pred nl specs impl body rho w /\
 forall middle,tagged_tree_runs(machine_returns impl)rho w body middle ->
 (exists value after,return_cleanup_executes rho middle expression slots saved value after) /\
 forall value after,return_cleanup_executes rho middle expression slots saved value after ->
 finite_world after /\wenv after=saved /\exists owned,subperm owned(wperm after) /\read_source_meaning pred nl rho(value::terms_denote rho args)after post owned.
Lemma tagged_returning_result_rebase pred nl specs impl rho rho1 w saved body expression slots args post n :
 agrees_below n rho rho1 ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 tagged_returning_result pred nl specs impl rho1 w saved body expression slots args post ->
 tagged_returning_result pred nl specs impl rho w saved body expression slots args post.
Proof.
 intros Agree BodyVars Expr Slots Args Post[[Safe Ready]All]; split.
 - split.
   + eapply tagged_tree_prefix_safe_agree; [|exact Safe]. intros z Member; apply Agree,BodyVars,Member.
   + eapply tagged_tree_calls_ready_agree; [|exact Ready]. intros z Member; apply Agree,BodyVars,Member.
 - intros middle Actual.
   assert(tagged_tree_runs(machine_returns impl)rho1 w body middle)as Actual1
     by(eapply(@tagged_tree_runs_agree specs); [exact Actual|exact(bounded_agreement BodyVars Agree)]).
   destruct(All middle Actual1)as[Exists After]; split.
   + destruct Exists as[value[after Return]]; exists value,after; eapply return_cleanup_agree; [|exact Return].
     intros z Member; symmetry; apply(bounded_agreement(n:=n)(xs:=cexpr_vars expression++cleanup_slot_vars slots));
     [apply below_app; split; assumption|exact Agree|exact Member].
   + intros value after Return.
     assert(return_cleanup_executes rho1 middle expression slots saved value after)as Return1.
     { eapply return_cleanup_agree; [|exact Return]. apply(bounded_agreement(n:=n)); [apply below_app; split; assumption|exact Agree]. }
     destruct(After value after Return1)as[Fin[Env[owned[Sub Meaning]]]]; split; [exact Fin|]. split; [exact Env|].
     exists owned; split; [exact Sub|]. rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
     apply(@read_source_agree post pred nl rho rho1(value::terms_denote rho args)after owned(bounded_agreement Post Agree)),Meaning.
Qed.
Definition verify_tagged_returning_raw fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n log :=
 well_formed_tagged_source fuel canonical check table nl initial args require n loc log
 (fun next entry ll=>exec_tagged_returning_body fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots entry body expression args post next ll).
Lemma verify_tagged_returning_raw_keeps fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n log :
 forall v,In v log ->In v(snd(verify_tagged_returning_raw fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n log)).
Proof.
 intros v Member; apply well_formed_tagged_source_keeps; [|exact Member].
 intros next entry ll u InLog; apply exec_tagged_returning_body_keeps,InLog.
Qed.
Theorem verify_tagged_returning_raw_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n log final demand checker impl rho w saved logical private :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->finite_world w ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)w require logical ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm logical(wperm w) ->subperm private(wperm w) ->disjoint logical private ->
 verify_tagged_returning_raw fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_returning_result(recursive_read_predicates canonical table nl)nl specs impl rho w saved body expression slots args post.
Proof.
 intros Interfaces Resources Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Require Post Pre Heap SubLogical SubPrivate Apart Run Valid.
 pose proof(tagged_partial_tree_base_interfaces Interfaces)as Base.
 destruct Base as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts CalleeSafe Selectors].
 destruct(@well_formed_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho initial w args require n logical private loc log
 (fun next entry ll=>exec_tagged_returning_body fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots entry body expression args post next ll)
 final Model Wf Bound Args Require Pre Heap SubPrivate SubLogical Apart
 ltac:(intros next entry ll v Member; apply exec_tagged_returning_body_keeps,Member)Run Valid)
 as(rho1 & next & entry & ll & lf & Agree & Le & Bound1 & Model1 & Wf1 & Checked & Vl & Vf).
 eapply(@tagged_returning_result_rebase(recursive_read_predicates canonical table nl)nl specs impl rho rho1 w saved body expression slots args post n);
 [exact Agree|exact BodyVars|exact Expr|exact Slots|exact Args|exact Post|].
 eapply(@exec_tagged_returning_body_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots entry body expression args post next ll lf demand checker impl rho1 w saved);
 try eassumption.
 - exact(@below_mono n next _ Le BodyVars).
 - exact(@below_mono n next _ Le Expr).
 - exact(@below_mono n next _ Le Slots).
 - exact(@below_mono n next _ Le Bindings).
 - eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env].
 - exact(@below_mono n next _ Le Args).
 - exact(@below_mono n next _ Le Post).
Qed.

From HybridQCP Require Import TaggedTreePrefixMachine TaggedTreePrefixCorrespondence.
Lemma tagged_returning_result_machine pred nl specs impl rho w saved body expression slots args post :
 tagged_returning_result pred nl specs impl rho w saved body expression slots args post ->
 machine_call_safe(tagged_returning_machine impl rho body expression slots saved)0[]w /\
 forall value after,machine_returns(tagged_returning_machine impl rho body expression slots saved)0[]w value after ->
 finite_world after /\wenv after=saved /\exists owned,subperm owned(wperm after) /\read_source_meaning pred nl rho(value::terms_denote rho args)after post owned.
Proof.
 intros[[Safe Ready]All]; split.
 - apply return_bind_machine_safe; [apply tagged_tree_prefix_safe_operational,Safe|].
   intros marker middle Body; exact(proj1(All middle(proj2(tree_machine_returns_sound Body)))).
 - intros value after Returned; apply tagged_returning_machine_returns_iff in Returned as[middle[Body Return]].
   exact(proj2(All middle Body)value after Return).
Qed.
Definition verify_tagged_returning fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n checker :=
 let '(ok,logs):=verify_tagged_returning_raw fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots(State(freeze initial)[])require body expression args post n[]in
 ok && forallb checker logs.
Theorem verify_tagged_returning_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n demand declaration_checker checker impl rho w saved logical private :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->finite_world w ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)w require logical ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm logical(wperm w) ->subperm private(wperm w) ->disjoint logical private ->
 verify_tagged_returning fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots initial require body expression args post n checker=true ->
 tagged_returning_result(recursive_read_predicates canonical table nl)nl specs impl rho w saved body expression slots args post.
Proof.
 intros Interfaces Checker Resources Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Require Post Pre Heap SubLogical SubPrivate Apart Accepted.
 unfold verify_tagged_returning in Accepted.
 destruct(verify_tagged_returning_raw fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots(State(freeze initial)[])require body expression args post n[])as[ok logs]eqn:Run.
 apply andb_true_iff in Accepted as[-> Valid].
 eapply(@verify_tagged_returning_raw_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots(State(freeze initial)[])require body expression args post n[]logs demand declaration_checker impl rho w saved logical private);
 try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
