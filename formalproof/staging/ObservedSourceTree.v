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

From HybridQCP Require Import BorrowedSourceTree ConsumeBounds ObservedReadPartition ObservedProgramFrameSound ObservedProgram ObservedPrefixSafety.
From HybridQCPWork Require Import ObservedTreeReadiness ObservedLoopExecutor ObservedLoopSafety ObservedRewrite.

Lemma observed_access_restrict pred rho w tags owned protected smaller :
 subperm smaller protected ->observed_access_model pred rho w tags owned protected ->observed_access_model pred rho w tags owned smaller.
Proof. intros Included[seen[Access[Apart Sub]]]; exists seen; split; [exact Access|]. split; [intros x Own S; apply(Apart x Own),Included,S|intros x S; apply Sub,Included,S]. Qed.
Lemma observed_post_restrict pred nl rho n after protected smaller Q :
 subperm smaller protected ->observed_program_post pred nl rho n after protected Q ->observed_program_post pred nl rho n after smaller Q.
Proof.
 intros Included(rho' & next & out & tags & owned & ll & lf & Agree & Le & M & W & B & Shape & Access & Run & Vl & Vf).
 exists rho',next,out,tags,owned,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Shape|]. split.
 - eapply observed_access_restrict; eassumption.
 - split; [exact Run|]. split; assumption.
Qed.
Lemma observed_frame_restrict pred nl rho n before after protected smaller Q :
 subperm smaller protected ->observed_framed_post pred nl rho n before after protected Q ->observed_framed_post pred nl rho n before after smaller Q.
Proof. intros Included[Post Effect]; split; [eapply observed_post_restrict|eapply protected_effect_restrict]; eassumption. Qed.
Definition observed_rewrite_executor pred nl cert check code own_select :access_rewrite_executor :=
 fun loc lhs rhs select upd tags s n log Q=>exec_observed_rewrite pred nl cert check upd code loc own_select tags s lhs rhs(select s[]n)n log Q.
Lemma observed_rewrite_executor_keeps pred nl cert check code own_select loc lhs rhs select upd :
 access_tree_keeps(observed_rewrite_executor pred nl cert check code own_select loc lhs rhs select upd).
Proof. intros tags s n log Q Keep; apply exec_observed_rewrite_keeps,Keep. Qed.
Theorem observed_rewrite_tree_correct pred nl cert check code own_select impl pre post loc lhs rhs select upd :
 symcheck_sound check ->policy_sound pred cert ->rewrite_updater_scoped upd ->
 (forall s n,bounded_state n s ->below n(plan_vars(select s[]n))) ->
 observed_tree_correct pred nl impl pre post(TRewrite loc lhs rhs select upd)
 (observed_rewrite_executor pred nl cert check code own_select loc lhs rhs select upd).
Proof.
 intros Sound Policy Scoped Plans rho w after tags s n log Q final owned protected Model Wf Bound Vars Shape Access Keep Run Valid Actual.
 assert(after=w)by(inversion Actual; reflexivity); subst after; cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[L R].
 destruct(@exec_observed_rewrite_sound pred nl rho cert check upd code loc own_select tags s lhs rhs(select s[]n)n log Q final w owned protected
 Sound Policy Scoped Model Wf Bound L R(Plans s n Bound)Shape Access Keep Run Valid)as[Pre[Post Effect]]. split; assumption.
Qed.
Definition source_observed_loop demand fuel canonical check table nl cert(config:tagged_loop_configuration) :access_loop_executor :=
 fun loc invariant guard body tags s n log Q=>let cfg:=config loc s in
 exec_observed_loop demand fuel canonical check table nl cert(tagged_keep_body cfg)(tagged_keep_consume cfg)(tagged_modified cfg)(tagged_private cfg)
 loc body tags s invariant guard n log Q.
Definition exec_source_observed_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select p :=
 exec_borrowed_tree fuel(recursive_read_predicates canonical table nl)check table du lu code
 (fun p tags s n log Q=>exec_observed_program demand fuel canonical check table nl cert keep select wu cu code pre post tags s p n log Q)
 (source_observed_loop demand fuel canonical check table nl cert config)
 (observed_rewrite_executor(recursive_read_predicates canonical table nl)nl cert check code own_select)p.
Lemma source_observed_loop_keeps demand fuel canonical check table nl cert config loc invariant guard body :
 access_tree_keeps body ->access_tree_keeps(source_observed_loop demand fuel canonical check table nl cert config loc invariant guard body).
Proof. intros Body tags s n log Q Keep; apply exec_observed_loop_keeps; assumption. Qed.

Section ConcreteLoop.
Variable fuel:nat.
Variable canonical check:symcheck.
Variable table:nat->read_predicate_declaration.
Variable nl:nl_interpretation.
Variable demand:nl_demand.
Variable checker:hybrid_vc->bool.
Hypothesis Checker:checker_sound(recursive_read_predicates canonical table nl)nl checker.
Hypothesis Canonical:symcheck_sound canonical.
Hypothesis Sound:symcheck_sound check.
Hypothesis Local:nl_footprint_local nl.
Hypothesis Demand:nl_demand_sound nl demand.
Hypothesis Accepted:forall id,verify_scoped_declaration canonical table nl demand id checker=true.
Hypothesis Coverage:forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin.
Variable cert:precision_policy.
Variable config:tagged_loop_configuration.
Hypothesis Policy:policy_sound(recursive_read_predicates canonical table nl)cert.

Theorem source_observed_loop_correct impl pre post loc invariant guard body run :
 borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl impl pre post config(TWhile loc invariant guard body) ->
 access_tree_keeps run ->observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post body run ->
 observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post(TWhile loc invariant guard body)
 (source_observed_loop demand fuel canonical check table nl cert config loc invariant guard run).
Proof.
 intros[BodyReady Resources]RunKeep BodyCorrect rho w after tags s n log Q final owned protected Model Wf Bound Vars Shape[seen[Access[OwnedProtected ProtectedSub]]]Keep Checked Valid Actual.
 destruct(Resources rho tags s w n owned seen Model Wf Bound Vars Shape Access)as[effects[EffectsActual[EffectsSound[BodyScope ExitScope]]]].
 set(stable:=union_perm seen protected).
 assert(subperm seen stable)as SeenStable by(intros x Own; left; exact Own).
 assert(subperm protected stable)as ProtectedStable by(intros x Own; right; exact Own).
 assert(disjoint owned stable)as OwnedStable by(intros x Own[Read|Private]; [exact(proj1(proj2(proj2 Access))x Own Read)|exact(OwnedProtected x Own Private)]).
 assert(subperm stable(wperm w))as StableSub by(intros x[Read|Private]; [apply(proj2(proj2(proj2 Access))); right; exact Read|apply ProtectedSub,Private]).
 cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Bi Rest]; apply below_app in Rest as[Bg Bbody].
 eapply observed_frame_restrict; [exact ProtectedStable|].
 exact(@exec_observed_while_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert(tagged_keep_consume(config loc s))run(fun r before after=>tagged_tree_runs impl r before body after)(borrowed_tree_vars pre post body)
 RunKeep ltac:(intros r r' before0 after0 Agree Run; exact(@borrowed_tree_runs_agree pre post impl r r' before0 body after0 Run Agree))BodyCorrect
 effects EffectsActual EffectsSound impl body eq_refl rho n tags s w owned seen stable invariant guard(tagged_keep_body(config loc s))
 (tagged_modified(config loc s))(tagged_private(config loc s))loc log Q final
 Policy Model Wf Bound Shape Access SeenStable OwnedStable StableSub Bi Bg Bbody BodyScope ExitScope Keep Checked Valid after Actual).
Qed.
Theorem source_observed_loop_safe machine pre post loc invariant guard body run :
 functions_preserve_finiteness(machine_returns machine) ->
 borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post config(TWhile loc invariant guard body) ->
 access_tree_keeps run ->observed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post body run ->
 observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post body run ->
 observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post(TWhile loc invariant guard body)
 (source_observed_loop demand fuel canonical check table nl cert config loc invariant guard run).
Proof.
 intros FiniteCalls[BodyReady Resources]RunKeep BodyCorrect BodySafe rho w tags s n log Q final owned protected Model Wf Bound Vars Fin Shape[seen[Access[OwnedProtected ProtectedSub]]]Keep Checked Valid.
 destruct(Resources rho tags s w n owned seen Model Wf Bound Vars Shape Access)as[effects[EffectsActual[EffectsSound[BodyScope ExitScope]]]].
 set(stable:=union_perm seen protected).
 assert(subperm seen stable)as SeenStable by(intros x Own; left; exact Own).
 assert(subperm protected stable)as ProtectedStable by(intros x Own; right; exact Own).
 assert(disjoint owned stable)as OwnedStable by(intros x Own[Read|Private]; [exact(proj1(proj2(proj2 Access))x Own Read)|exact(OwnedProtected x Own Private)]).
 assert(subperm stable(wperm w))as StableSub by(intros x[Read|Private]; [apply(proj2(proj2(proj2 Access))); right; exact Read|apply ProtectedSub,Private]).
 cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Bi Rest]; apply below_app in Rest as[Bg Bbody].
 exact(@exec_observed_loop_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert(tagged_keep_consume(config loc s))run(fun r before after=>tagged_tree_runs(machine_returns machine)r before body after)(borrowed_tree_vars pre post body)
 RunKeep ltac:(intros r r' before0 after0 Agree Run; exact(@borrowed_tree_runs_agree pre post(machine_returns machine)r r' before0 body after0 Run Agree))BodyCorrect
 effects EffectsActual EffectsSound(fun r before=>tagged_tree_prefix_safe machine r before body)
 ltac:(intros r r' before Agree Safe; exact(@borrowed_tree_prefix_safe_agree body pre post machine r r' before Agree Safe))BodySafe
 rho n tags s w owned seen stable invariant guard(tagged_keep_body(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc log Q final
 Policy Model Wf Bound Shape Access SeenStable OwnedStable StableSub Bi Bg Bbody BodyScope ExitScope Keep Checked Valid Fin
 ltac:(intros before after F Run; exact(@tagged_tree_finite(machine_returns machine)rho before body after FiniteCalls Run F))).
Qed.
End ConcreteLoop.
Theorem exec_source_observed_tree_prefix_sound fuel canonical check table nl demand checker :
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
 forall p,borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post config p ->
 forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(borrowed_tree_vars pre post p) ->finite_world w ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_source_observed_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_tree_prefix_safe machine rho w p /\
 forall after,tagged_tree_runs(machine_returns machine)rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 set(ProgramRun:=fun p tags s n log Q=>exec_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q).
 set(Loop:=source_observed_loop demand fuel canonical check table nl cert config).
 set(Rewrite:=observed_rewrite_executor pred nl cert check code own_select).
 set(Ready:=borrowed_source_tree_ready pred nl(machine_returns machine)pre post config).
 assert(forall a b,Ready(TSequence a b) ->Ready a /\Ready b)as ReadySeq by(intros a b H; exact H).
 assert(forall g a b,Ready(TConditional g a b) ->Ready a /\Ready b)as ReadyIf by(intros g a b H; exact H).
 assert(forall loc x T body,Ready(TLocal loc x T body) ->Ready body)as ReadyLocal by(intros loc x T body H; exact H).
 assert(forall loc inv g body,Ready(TWhile loc inv g body) ->Ready body)as ReadyWhile by(intros loc inv g body H; exact(proj1 H)).
 assert(forall p,access_tree_keeps(ProgramRun p))as ProgramKeep.
 { intros p tags s n log Q Keep v H; apply exec_access_program_keeps;
   [apply prepared_access_assignment_keeps|apply observed_access_call_keeps|exact Keep|exact H]. }
 assert(forall loc inv g body,access_tree_keeps body ->access_tree_keeps(Loop loc inv g body))as LoopKeep by(apply source_observed_loop_keeps).
 assert(forall loc lhs rhs choose upd,access_tree_keeps(Rewrite loc lhs rhs choose upd))as RewriteKeep by(apply observed_rewrite_executor_keeps).
 assert(forall p,Ready(TProgram p) ->observed_tree_correct pred nl(machine_returns machine)pre post(TProgram p)(ProgramRun p))as ProgramCorrect.
 { intros p _ rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Checked Valid Actual.
   inversion Actual; subst.
   eapply(@exec_observed_program_frame_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   (machine_returns machine)pre post cert keep select write_update call_update code Policy Contracts WU WS CU CS);
   eassumption. }
 assert(forall loc inv g body run,Ready(TWhile loc inv g body) ->access_tree_keeps run ->
 observed_tree_correct pred nl(machine_returns machine)pre post body run ->
 observed_tree_correct pred nl(machine_returns machine)pre post(TWhile loc inv g body)(Loop loc inv g run))as LoopCorrect.
 { intros loc inv g body run R K B.
   exact(@source_observed_loop_correct fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   cert config Policy(machine_returns machine)pre post loc inv g body run R K B). }
 assert(forall loc lhs rhs choose upd,Ready(TRewrite loc lhs rhs choose upd) ->
 observed_tree_correct pred nl(machine_returns machine)pre post(TRewrite loc lhs rhs choose upd)(Rewrite loc lhs rhs choose upd))as RewriteCorrect.
 { intros loc lhs rhs choose upd[SelectScope UpdateScope]. apply observed_rewrite_tree_correct; [exact Sound|exact Policy|exact UpdateScope|].
   intros st next B; apply SelectScope; [exact B|intros z F; contradiction]. }
 assert(forall p,Ready(TProgram p) ->observed_tree_prefix_checker pred nl machine pre post(TProgram p)(ProgramRun p))as ProgramSafe.
 { intros p _ rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Checked Valid.
   exact(@exec_observed_program_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   machine pre post cert keep select write_update call_update code Policy Contracts CalleeSafe WU WS CU CS
   p rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Checked Valid). }
 assert(forall loc inv g body run,Ready(TWhile loc inv g body) ->access_tree_keeps run ->
 observed_tree_correct pred nl(machine_returns machine)pre post body run ->observed_tree_prefix_checker pred nl machine pre post body run ->
 observed_tree_prefix_checker pred nl machine pre post(TWhile loc inv g body)(Loop loc inv g run))as LoopSafe.
 { intros loc inv g body run R K B S.
   exact(@source_observed_loop_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   cert config Policy machine pre post loc inv g body run FiniteCalls R K B S). }
 pose proof(@exec_observed_tree_preserves_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code(machine_returns machine)pre post ProgramRun Loop Rewrite Ready ReadySeq ReadyIf ReadyLocal ReadyWhile
 DU DS LU LS ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect)as Preserve.
 pose proof(@exec_observed_tree_prefix_safe_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code machine pre post ProgramRun Loop Rewrite Ready ReadySeq ReadyIf ReadyLocal ReadyWhile
 DU DS LU LS FiniteCalls ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect ProgramSafe LoopSafe)as Safe.
 intros p R rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Checked Valid.
 split.
 - exact(Safe p R rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Checked Valid).
 - intros after Actual.
   exact(Preserve p R rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Checked Valid Actual).
Qed.

Theorem exec_source_observed_tree_operational_sound fuel canonical check table nl demand checker :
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
 forall p,borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post config p ->
 forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(borrowed_tree_vars pre post p) ->finite_world w ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_source_observed_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 machine_call_safe(tree_operational_machine machine rho p)0[]w /\
 forall after,tagged_tree_runs(machine_returns machine)rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls p Ready rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Checked Valid.
 destruct(@exec_source_observed_tree_prefix_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 p Ready rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Checked Valid)as[Safe All].
 split; [apply tagged_tree_prefix_safe_operational,Safe|exact All].
Qed.

Lemma exec_source_observed_tree_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select p tags s n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_source_observed_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select p tags s n log Q)).
Proof.
 intros Keep v H; apply exec_borrowed_tree_keeps.
 - intros program ts st next ll K KeepK vc Member; apply exec_access_program_keeps;
   [apply prepared_access_assignment_keeps|apply observed_access_call_keeps|exact KeepK|exact Member].
 - apply source_observed_loop_keeps.
 - apply observed_rewrite_executor_keeps.
 - exact Keep.
 - exact H.
Qed.
