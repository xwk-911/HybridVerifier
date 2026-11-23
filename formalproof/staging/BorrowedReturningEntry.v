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
From HybridQCPWork Require Import BorrowedParameterEntry.
From HybridQCPWork Require Import BorrowedRequireEntry.
Lemma borrowed_returning_result_rebase_slots pred nl demand pre post machine rho rho1 w saved body expression slots slots1 args ensure borrowed n :
 agrees_below n rho rho1 ->below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 cleanup_slot_values rho slots=cleanup_slot_values rho1 slots1 ->below n(terms_vars args) ->below n(read_formula_vars ensure) ->
 borrowed_returning_result pred nl demand machine rho1 w saved body expression slots1 args ensure borrowed ->
 borrowed_returning_result pred nl demand machine rho w saved body expression slots args ensure borrowed.
Proof.
 intros Agree BodyVars Expr SlotEqual Args Ensure[Safe All]; split.
 - eapply(@borrowed_tree_prefix_safe_agree body pre post machine rho1 rho w); [|exact Safe].
   intros z Member; apply Agree,BodyVars,Member.
 - intros middle Actual.
   assert(tagged_tree_runs(machine_returns machine)rho1 w body middle)as Actual1
     by(eapply(@borrowed_tree_runs_agree pre post); [exact Actual|exact(bounded_agreement BodyVars Agree)]).
   destruct(All middle Actual1)as[Exists After]; split.
   + destruct Exists as[value[after Return]]; exists value,after; eapply return_cleanup_rebase_slots; [|symmetry; exact SlotEqual|exact Return].
     intros z Member; apply Agree,Expr,Member.
   + intros value after Return.
     assert(return_cleanup_executes rho1 middle expression slots1 saved value after)as Return1
       by(eapply return_cleanup_rebase_slots; [exact(bounded_agreement Expr Agree)|exact SlotEqual|exact Return]).
     destruct(After value after Return1)as[Fin[Env[logical[Sub[Apart[Meaning Effect]]]]]]; split; [exact Fin|]. split; [exact Env|].
     exists logical; split; [exact Sub|]. split; [exact Apart|]. split; [|exact Effect].
     rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
     apply(@read_source_agree ensure pred(supported_nl nl demand(wperm after))rho rho1(value::terms_denote rho args)after logical(bounded_agreement Ensure Agree)),Meaning.
Qed.

(* Original verify checks Ensure in a non-hybrid context with the original
   heap and the Require path conditions, independently of executing the body. *)
Definition borrowed_ensure_context initial entry :=
 State(Snapshot false [](h(freeze initial))[](gamma(freeze entry))(pi(freeze entry)))(vcs entry).
Definition check_borrowed_ensure fuel canonical check table nl private_heap bs origin entry args ensure next loc log :=
 well_formed_borrowed_source fuel canonical check table nl(borrowed_parameter_tags bs origin private_heap)
 (borrowed_ensure_context(borrowed_parameter_entry bs origin private_heap)entry)(Sym next::args)ensure(S next)loc log
 (fun _ _ _ ll=>(true,ll)).
Lemma check_borrowed_ensure_keeps fuel canonical check table nl private_heap bs origin entry args ensure next loc log :
 forall v,In v log ->In v(snd(check_borrowed_ensure fuel canonical check table nl private_heap bs origin entry args ensure next loc log)).
Proof. apply well_formed_borrowed_source_keeps; intros tags fresh out ll v H; exact H. Qed.
Definition borrowed_ensure_then fuel canonical check table nl private_heap bs origin entry args ensure next loc log(K:list hybrid_vc->bool*list hybrid_vc) :=
 let '(ensure_ok,ensure_log):=check_borrowed_ensure fuel canonical check table nl private_heap bs origin entry args ensure next loc log in
 let '(body_ok,body_log):=K ensure_log in(ensure_ok && body_ok,body_log).
Lemma borrowed_ensure_then_keeps fuel canonical check table nl private_heap bs origin entry args ensure next loc log K :
 (forall ll v,In v ll ->In v(snd(K ll))) ->forall v,In v log ->
 In v(snd(borrowed_ensure_then fuel canonical check table nl private_heap bs origin entry args ensure next loc log K)).
Proof.
 intros Keep v H; unfold borrowed_ensure_then.
 pose proof(@check_borrowed_ensure_keeps fuel canonical check table nl private_heap bs origin entry args ensure next loc log v H)as InEnsure.
 destruct(check_borrowed_ensure fuel canonical check table nl private_heap bs origin entry args ensure next loc log)as[b ll].
 specialize(Keep ll v InEnsure); destruct(K ll); exact Keep.
Qed.
Lemma borrowed_ensure_then_body fuel canonical check table nl private_heap bs origin entry args ensure next loc log K final :
 borrowed_ensure_then fuel canonical check table nl private_heap bs origin entry args ensure next loc log K=(true,final) ->
 exists ll,check_borrowed_ensure fuel canonical check table nl private_heap bs origin entry args ensure next loc log=(true,ll) /\K ll=(true,final).
Proof.
 unfold borrowed_ensure_then; destruct(check_borrowed_ensure fuel canonical check table nl private_heap bs origin entry args ensure next loc log)as[a ll]eqn:E;
 destruct(K ll)as[b logs]eqn:B; intros H; inversion H; subst logs.
 apply andb_true_iff in H1 as[-> ->]; exists ll; split; [reflexivity|exact B].
Qed.
(* Contextual execution keeps a concrete symbolic description of the caller's
   retained heap. Uniform declaration closure is a separate obligation. *)
Definition exec_contextual_borrowed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n log :=
 prepare_borrowed_require fuel canonical check table nl private_heap bs args require n loc log
 (fun tags next entry ll=>borrowed_ensure_then fuel canonical check table nl private_heap bs n entry args ensure next loc ll
 (fun logs=>exec_source_borrowed_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings(symbolic_parameter_slots bs n)tags entry body expression args ensure next logs)).
Lemma exec_contextual_borrowed_returning_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n log :forall v,In v log ->
 In v(snd(exec_contextual_borrowed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n log)).
Proof.
 apply prepare_borrowed_require_keeps; intros tags next out ll; apply borrowed_ensure_then_keeps; intros logs; apply exec_source_borrowed_returning_tree_keeps.
Qed.
Theorem exec_contextual_borrowed_returning_sound fuel canonical check table nl demand checker :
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
 forall loc bindings private_heap bs require expression args ensure n log final rho before entry addresses logical private,
 below n(parameter_vars bs) ->below n(flat_map resource_vars private_heap) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 finite_world before ->parameters_run rho before bs entry addresses ->
 heap_meaning(recursive_read_predicates canonical table nl)rho private_heap(wmem before)private ->subperm private(wperm before) ->
 (forall x,In x(source_local_names require) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before require logical ->
 exec_contextual_borrowed_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 borrowed_returning_result(recursive_read_predicates canonical table nl)nl demand machine rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args ensure private.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings private_heap bs require expression args ensure n log final rho before entry addresses logical private
 Params PrivateVars BodyVars Expr Bindings Env Args Require Ensure Fin Actual PrivateHeap PrivateSub Locals LogicalSub Apart Pre Checked Valid.
 set(Q:=fun tags next out ll=>borrowed_ensure_then fuel canonical check table nl private_heap bs n out args ensure next loc ll
 (fun logs=>exec_source_borrowed_returning_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings(symbolic_parameter_slots bs n)tags out body expression args ensure next logs))in *.
 assert(forall tags next,preserves_log(Q tags next))as Keep by(intros tags next out ll; apply borrowed_ensure_then_keeps; intros logs; apply exec_source_borrowed_returning_tree_keeps).
 destruct(@prepare_borrowed_require_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho before bs n entry addresses private_heap private logical args require loc log Q final
 Params PrivateVars Args Require Actual PrivateHeap PrivateSub Locals LogicalSub Apart Pre Keep Checked Valid)
 as(rho1 & next & out & tags & owned & ll & lf & Agree & Le & Bound & Model & Wf & Shape & Access & Slots & Run & Vl & Vf).
 unfold Q in Run; apply borrowed_ensure_then_body in Run as[body_log[EnsureChecked BodyRun]].
 eapply(@borrowed_returning_result_rebase_slots(recursive_read_predicates canonical table nl)nl demand pre post machine rho rho1 entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))(symbolic_parameter_slots bs n)args ensure private n);
 [exact Agree|exact BodyVars|exact Expr|rewrite literal_cleanup_slot_values; symmetry; exact Slots|exact Args|exact Ensure|].
 eapply(@exec_source_borrowed_returning_result_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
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

Definition verify_contextual_borrowed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n checker :=
 let '(ok,logs):=exec_contextual_borrowed_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n[]in ok && forallb checker logs.
Lemma borrowed_returning_result_machine pred nl demand machine rho w saved body expression slots args ensure borrowed :
 borrowed_returning_result pred nl demand machine rho w saved body expression slots args ensure borrowed ->
 machine_call_safe(tagged_returning_machine machine rho body expression slots saved)0[]w /\
 forall value after,machine_returns(tagged_returning_machine machine rho body expression slots saved)0[]w value after ->
 finite_world after /\wenv after=saved /\exists logical,
 subperm logical(wperm after) /\disjoint logical borrowed /\
 read_source_meaning pred(supported_nl nl demand(wperm after))rho(value::terms_denote rho args)after ensure logical /\
 borrowed_memory_effect w borrowed after.
Proof.
 intros[Safe Returns]; split.
 - apply return_bind_machine_safe; [apply tagged_tree_prefix_safe_operational,Safe|].
   intros marker middle Actual; exact(proj1(Returns middle(proj2(tree_machine_returns_sound Actual)))).
 - intros value after Actual; apply tagged_returning_machine_returns_iff in Actual as[middle[Body Return]].
   exact(proj2(Returns middle Body)value after Return).
Qed.
Theorem verify_contextual_borrowed_returning_sound fuel canonical check table nl demand checker :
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
 forall loc bindings private_heap bs require expression args ensure n rho before entry addresses logical private,
 below n(parameter_vars bs) ->below n(flat_map resource_vars private_heap) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 finite_world before ->parameters_run rho before bs entry addresses ->
 heap_meaning(recursive_read_predicates canonical table nl)rho private_heap(wmem before)private ->subperm private(wperm before) ->
 (forall x,In x(source_local_names require) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before require logical ->
 verify_contextual_borrowed_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n checker=true ->
 borrowed_returning_result(recursive_read_predicates canonical table nl)nl demand machine rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args ensure private.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings private_heap bs require expression args ensure n rho before entry addresses logical private
 Params PrivateVars BodyVars Expr Bindings Env Args Require Ensure Fin Actual PrivateHeap PrivateSub Locals LogicalSub Apart Pre Checked.
 unfold verify_contextual_borrowed_returning in Checked.
 destruct(exec_contextual_borrowed_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select
 loc bindings private_heap bs require body expression args ensure n[])as[ok logs]eqn:Run.
 apply andb_true_iff in Checked as[-> CheckLog].
 eapply(@exec_contextual_borrowed_returning_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 body Ready loc bindings private_heap bs require expression args ensure n[]logs rho before entry addresses logical private);
 try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
