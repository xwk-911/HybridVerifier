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

From HybridQCP Require Import InitializedReturningEntry BorrowedReturningTree ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry.
From HybridQCP Require Import BorrowedParameterEntry.
From HybridQCP Require Import BorrowedRequireEntry.
From HybridQCP Require Import BorrowedReturningEntry ObservedReadPartition ObservedRequireEntry.
From HybridQCPWork Require Import ObservedReturningTree.
Definition check_observed_ensure fuel canonical check table nl bs origin entry args ensure next loc log :=
 well_formed_observed_source fuel canonical check table nl(borrowed_parameter_tags bs origin[])
 (borrowed_ensure_context(borrowed_parameter_entry bs origin[])entry)(Sym next::args)ensure(S next)loc log
 (fun _ _ _ ll=>(true,ll)).
Lemma check_observed_ensure_keeps fuel canonical check table nl bs origin entry args ensure next loc log :
 forall v,In v log ->In v(snd(check_observed_ensure fuel canonical check table nl bs origin entry args ensure next loc log)).
Proof. apply well_formed_observed_source_keeps; intros tags fresh out ll v H; exact H. Qed.
Definition observed_ensure_then fuel canonical check table nl bs origin entry args ensure next loc log(K:list hybrid_vc->bool*list hybrid_vc) :=
 let '(ensure_ok,ensure_log):=check_observed_ensure fuel canonical check table nl bs origin entry args ensure next loc log in
 let '(body_ok,body_log):=K ensure_log in(ensure_ok && body_ok,body_log).
Lemma observed_ensure_then_keeps fuel canonical check table nl bs origin entry args ensure next loc log K :
 (forall ll v,In v ll ->In v(snd(K ll))) ->forall v,In v log ->
 In v(snd(observed_ensure_then fuel canonical check table nl bs origin entry args ensure next loc log K)).
Proof.
 intros Keep v H; unfold observed_ensure_then.
 pose proof(@check_observed_ensure_keeps fuel canonical check table nl bs origin entry args ensure next loc log v H)as InEnsure.
 destruct(check_observed_ensure fuel canonical check table nl bs origin entry args ensure next loc log)as[b ll].
 specialize(Keep ll v InEnsure); destruct(K ll); exact Keep.
Qed.
Lemma observed_ensure_then_body fuel canonical check table nl bs origin entry args ensure next loc log K final :
 observed_ensure_then fuel canonical check table nl bs origin entry args ensure next loc log K=(true,final) ->
 exists ll,check_observed_ensure fuel canonical check table nl bs origin entry args ensure next loc log=(true,ll) /\K ll=(true,final).
Proof.
 unfold observed_ensure_then; destruct(check_observed_ensure fuel canonical check table nl bs origin entry args ensure next loc log)as[a ll]eqn:E;
 destruct(K ll)as[b logs]eqn:B; intros H; inversion H; subst logs.
 apply andb_true_iff in H1 as[-> ->]; exists ll; split; [reflexivity|exact B].
Qed.
(* Uniform checker: no private heap or protected permission is an input. *)
Definition exec_initialized_observed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings bs require body expression args ensure n log :=
 prepare_observed_require fuel canonical check table nl bs args require n loc log
 (fun tags next entry ll=>observed_ensure_then fuel canonical check table nl bs n entry args ensure next loc ll
 (fun logs=>exec_source_observed_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings(symbolic_parameter_slots bs n)tags entry body expression args ensure next logs)).
Lemma exec_initialized_observed_returning_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings bs require body expression args ensure n log :forall v,In v log ->
 In v(snd(exec_initialized_observed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings bs require body expression args ensure n log)).
Proof.
 apply prepare_observed_require_keeps; intros tags next out ll; apply observed_ensure_then_keeps; intros logs; apply exec_source_observed_returning_tree_keeps.
Qed.
Theorem exec_initialized_observed_returning_sound fuel canonical check table nl demand checker :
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
 forall loc bindings bs require expression args ensure n log final rho before entry addresses logical private,
 below n(parameter_vars bs) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 finite_world before ->parameters_run rho before bs entry addresses ->
 subperm private(wperm before) ->
 (forall x,In x(source_local_names require) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before require logical ->
 exec_initialized_observed_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings bs require body expression args ensure n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 borrowed_returning_result(recursive_read_predicates canonical table nl)nl demand machine rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args ensure private.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings bs require expression args ensure n log final rho before entry addresses logical private
 Params BodyVars Expr Bindings Env Args Require Ensure Fin Actual PrivateSub Locals LogicalSub Apart Pre Checked Valid.
 set(Q:=fun tags next out ll=>observed_ensure_then fuel canonical check table nl bs n out args ensure next loc ll
 (fun logs=>exec_source_observed_returning_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings(symbolic_parameter_slots bs n)tags out body expression args ensure next logs))in *.
 assert(forall tags next,preserves_log(Q tags next))as Keep by(intros tags next out ll; apply observed_ensure_then_keeps; intros logs; apply exec_source_observed_returning_tree_keeps).
 destruct(@prepare_observed_require_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho before bs n entry addresses private logical args require loc log Q final
 Params Args Require Actual PrivateSub Locals LogicalSub Apart Pre Keep Checked Valid)
 as(rho1 & next & out & tags & owned & ll & lf & Agree & Le & Bound & Model & Wf & Shape & Access & Slots & Run & Vl & Vf).
 unfold Q in Run; apply observed_ensure_then_body in Run as[body_log[EnsureChecked BodyRun]].
 eapply(@borrowed_returning_result_rebase_slots(recursive_read_predicates canonical table nl)nl demand pre post machine rho rho1 entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))(symbolic_parameter_slots bs n)args ensure private n);
 [exact Agree|exact BodyVars|exact Expr|rewrite literal_cleanup_slot_values; symmetry; exact Slots|exact Args|exact Ensure|].
 eapply(@exec_source_observed_returning_result_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 body Ready loc bindings(symbolic_parameter_slots bs n)tags out expression args ensure next body_log lf rho1 entry(wenv before)owned private);
 try eassumption.
 - eapply parameters_finite; eassumption.
 - exact(@below_mono n next _ ltac:(lia)BodyVars).
 - exact(@below_mono n next _ ltac:(lia)Expr).
 - exact(@below_mono (n+length bs)next _ Le(symbolic_parameter_slots_bounded bs n)).
 - exact(@below_mono n next _ ltac:(lia)Bindings).
 - eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env].
 - exact(@below_mono n next _ ltac:(lia)Args).
 - exact(@below_mono n next _ ltac:(lia)Ensure).
Qed.

Definition verify_initialized_observed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings bs require body expression args ensure n checker :=
 let '(ok,logs):=exec_initialized_observed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings bs require body expression args ensure n[]in ok && forallb checker logs.
Theorem verify_initialized_observed_returning_sound fuel canonical check table nl demand checker :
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
 forall loc bindings bs require expression args ensure n rho before entry addresses logical private,
 below n(parameter_vars bs) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 finite_world before ->parameters_run rho before bs entry addresses ->
 subperm private(wperm before) ->
 (forall x,In x(source_local_names require) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before require logical ->
 verify_initialized_observed_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings bs require body expression args ensure n checker=true ->
 borrowed_returning_result(recursive_read_predicates canonical table nl)nl demand machine rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args ensure private.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings bs require expression args ensure n rho before entry addresses logical private
 Params BodyVars Expr Bindings Env Args Require Ensure Fin Actual PrivateSub Locals LogicalSub Apart Pre Checked.
 unfold verify_initialized_observed_returning in Checked.
 destruct(exec_initialized_observed_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings bs require body expression args ensure n[])as[ok logs]eqn:Run.
 apply andb_true_iff in Checked as[-> CheckLog].
 eapply(@exec_initialized_observed_returning_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 body Ready loc bindings bs require expression args ensure n[]logs rho before entry addresses logical private);
 try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
