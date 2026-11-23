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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes
 SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS ScopeExitCPS BorrowedSourceCallSound BorrowedProgramAssignment CallPrefixSafety BorrowedTreeSound BorrowedLoopExecutor BorrowedRewriteTree BorrowedProgramInstance BorrowedProgramFrameInstance BorrowedPrefixSafety
 TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution SourceCall ResourceRewrite.
From HybridQCP Require Import BorrowedLoopSafety BorrowedTreeSafety BorrowedTreeReadiness.

From HybridQCP Require Import FunctionReturnCleanup FunctionReturnAgreement ParameterCleanup ParameterCleanupCPS BorrowedScopeFrame
 BorrowedReturnPost BorrowedReturnPostFrame CallMachineReturnBind TaggedReturningMachine TaggedTreePrefixCorrespondence.
From HybridQCP Require Import BorrowedSourceTree.

Definition exec_source_borrowed_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings slots tags s body expression args ensure n log :=
 exec_source_borrowed_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select body tags s n log
 (fun out_tags next out ll=>return_borrowed_post demand fuel canonical check table nl cert lu code loc bindings slots out_tags out expression args ensure next ll).
Lemma exec_source_borrowed_returning_tree_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings slots tags s body expression args ensure n log :forall v,In v log ->
 In v(snd(exec_source_borrowed_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings slots tags s body expression args ensure n log)).
Proof.
 apply exec_source_borrowed_tree_keeps; intros out_tags next out ll; apply return_borrowed_post_keeps.
Qed.

Definition borrowed_returning_result pred nl demand machine rho w saved body expression slots args ensure borrowed :=
 tagged_tree_prefix_safe machine rho w body /\
 forall middle,tagged_tree_runs(machine_returns machine)rho w body middle ->
 (exists value after,return_cleanup_executes rho middle expression slots saved value after) /\
 forall value after,return_cleanup_executes rho middle expression slots saved value after ->
 finite_world after /\wenv after=saved /\exists logical,
 subperm logical(wperm after) /\disjoint logical borrowed /\
 read_source_meaning pred(supported_nl nl demand(wperm after))rho(value::terms_denote rho args)after ensure logical /\
 borrowed_memory_effect w borrowed after.
Theorem exec_source_borrowed_returning_result_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(machine:call_machine)pre post cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,borrowed_source_partial_contract(recursive_read_predicates canonical table nl)nl demand(machine_returns machine)fn(pre fn)(post fn)) ->
 (forall fn rho values before support,subperm support(wperm before) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before(pre fn)support ->
 machine_call_safe machine fn values before) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns machine))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness(machine_returns machine) ->
 forall body,borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post config body ->
 forall loc bindings slots tags s expression args ensure n log final rho w saved owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars ensure) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 exec_source_borrowed_returning_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings slots tags s body expression args ensure n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 borrowed_returning_result(recursive_read_predicates canonical table nl)nl demand machine rho w saved body expression slots args ensure borrowed.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings slots tags s expression args ensure n log final rho w saved owned borrowed
 Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Ensure Shape Access Checked Valid.
 set(Q:=fun out_tags next out ll=>return_borrowed_post demand fuel canonical check table nl cert lu code loc bindings slots out_tags out expression args ensure next ll)in *.
 assert(forall out_tags next,preserves_log(Q out_tags next))as Keep by(intros out_tags next out ll; apply return_borrowed_post_keeps).
 destruct(@exec_source_borrowed_tree_prefix_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 body Ready rho w tags s n log Q final owned borrowed Model Wf Bound BodyVars Fin Shape Access Keep Checked Valid)as[Safe All].
 assert(forall middle,tagged_tree_runs(machine_returns machine)rho w body middle ->
 (exists value after,return_cleanup_executes rho middle expression slots saved value after) /\
 forall value after,return_cleanup_executes rho middle expression slots saved value after ->
 finite_world after /\wenv after=saved /\exists logical,subperm logical(wperm after) /\disjoint logical borrowed /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho(value::terms_denote rho args)after ensure logical /\
 borrowed_memory_effect w borrowed after)as Returns.
 { intros middle Actual; destruct(All middle Actual)as[Post BodyEffect].
   destruct Post as(rho1 & next & out & out_tags & remaining & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & ReturnChecked & Vl & Vf).
   assert(env_matches rho1 bindings saved)as Saved by(eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env]).
   destruct(@return_borrowed_post_frame_sound demand fuel canonical check table nl checker cert lu code loc bindings slots out_tags out expression args ensure next ll lf rho1 middle saved remaining borrowed
   Checker Canonical Sound Local Demand Accepted Coverage LU LS M1 W1 B1(@below_mono n next _ Le Expr)(@below_mono n next _ Le Slots)
   (@below_mono n next _ Le Bindings)Saved(@below_mono n next _ Le Args)(@below_mono n next _ Le Ensure)Sh1 Ac1 ReturnChecked Vf)
   as(value & after & logical & Return & Restored & Sub & Apart & Source & Meaning & ReturnEffect).
   assert(return_cleanup_executes rho middle expression slots saved value after)as Return0.
   { eapply return_cleanup_agree; [|exact Return]. intros z H; symmetry.
     apply(bounded_agreement(n:=n)(xs:=cexpr_vars expression++cleanup_slot_vars slots));
     [apply below_app; split; assumption|exact Agree|exact H]. }
   split; [exists value,after; exact Return0|].
   intros actual_value actual_after ActualReturn; destruct(return_cleanup_deterministic Return0 ActualReturn)as[Values Worlds]; subst actual_value actual_after.
   split.
   - eapply parameters_cleanup_finite; [exact(proj2 Return0)|]. eapply tagged_tree_finite; [exact FiniteCalls|exact Actual|exact Fin].
   - split; [exact Restored|]. exists logical; split; [exact Sub|]. split; [exact Apart|]. split.
     + rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
       apply(@read_source_agree ensure _ _ rho rho1(value::terms_denote rho args)after logical(bounded_agreement Ensure Agree)),Meaning.
     + eapply borrowed_memory_effect_compose; [apply protected_effect_memory,BodyEffect|exact ReturnEffect]. }
 split; [exact Safe|exact Returns].
Qed.

Theorem exec_source_borrowed_returning_tree_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(machine:call_machine)pre post cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,borrowed_source_partial_contract(recursive_read_predicates canonical table nl)nl demand(machine_returns machine)fn(pre fn)(post fn)) ->
 (forall fn rho values before support,subperm support(wperm before) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before(pre fn)support ->
 machine_call_safe machine fn values before) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns machine))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness(machine_returns machine) ->
 forall body,borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post config body ->
 forall loc bindings slots tags s expression args ensure n log final rho w saved owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars ensure) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 exec_source_borrowed_returning_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings slots tags s body expression args ensure n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 machine_call_safe(tagged_returning_machine machine rho body expression slots saved)0[]w /\
 forall value after,machine_returns(tagged_returning_machine machine rho body expression slots saved)0[]w value after ->
 finite_world after /\wenv after=saved /\exists logical,
 subperm logical(wperm after) /\disjoint logical borrowed /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho(value::terms_denote rho args)after ensure logical /\
 borrowed_memory_effect w borrowed after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings slots tags s expression args ensure n log final rho w saved owned borrowed
 Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Ensure Shape Access Checked Valid.
 destruct(@exec_source_borrowed_returning_result_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 body Ready loc bindings slots tags s expression args ensure n log final rho w saved owned borrowed
 Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Ensure Shape Access Checked Valid)as[Safe Returns].
 split.
 - apply return_bind_machine_safe; [apply tagged_tree_prefix_safe_operational,Safe|].
   intros marker middle Actual; exact(proj1(Returns middle(proj2(tree_machine_returns_sound Actual)))).
 - intros value after Actual; apply tagged_returning_machine_returns_iff in Actual as[middle[Body Return]].
   exact(proj2(Returns middle Body)value after Return).
Qed.
