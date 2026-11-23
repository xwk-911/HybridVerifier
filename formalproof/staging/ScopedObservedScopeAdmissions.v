From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 ScopeExitCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedAutomaticExposure.
From HybridQCP Require Import BorrowedSearchedScope.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedPreparedScope BorrowedDeclaration BorrowedAccessScope DeclarationCPS LexicalStack BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedProgramFrameSound BorrowedScopeFrame BorrowedPreparedScopeFrame.
From HybridQCP Require Import BorrowedScopeCPSFrame.

From HybridQCP Require Import ObservedReadPartition ObservedProgramFrameSound ObservedDeclaration ObservedLeave.
(* Safety of the local construct is stronger than preservation of an already
   completed allocation/body/release run. Derive allocation progress from
   concrete finiteness, and release progress from the REAL cleanup CPS. *)
From HybridQCP Require Import TreeContractReady TaggedSourceTree BorrowedTree ObservedScopeSafety ObservedContractValuation ScopedObservedTreeInterfaces.
From HybridQCPWork Require Import DeclaredCallArguments ObservedAdmissionContext ScopedContractReadyAgreement.
Definition scoped_tree_admissions_checker pred nl demand callable entry_pre impl pre post statement(body:access_tree_executor) :=
 forall rho w tags s n log Q final owned protected,
 observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post statement) ->
 observed_admission_context pred nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post statement) ->
 tree_calls_declared callable statement ->finite_world w ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post statement) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->body tags s n log Q=(true,final) ->log_valid pred nl final ->tree_contract_ready entry_pre impl rho w statement.
Theorem scoped_observed_scope_admissions fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 forall du lu code loc x T body impl pre post statement callable entry_pre,
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 access_tree_keeps body ->scoped_observed_tree_correct(recursive_read_predicates canonical table nl)nl demand impl pre post statement body ->
 scoped_tree_admissions_checker(recursive_read_predicates canonical table nl)nl demand callable entry_pre impl pre post statement body ->
 forall rho w tags s n log Q final owned protected,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post statement) ->
 observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post statement) ->
 tree_calls_declared callable statement ->finite_world w ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post statement) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->
 borrowed_scope_cps fuel(recursive_read_predicates canonical table nl)check table du lu code loc x T tags s n log body Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (exists address entered,concrete_declare w x T address entered) /\forall address entered,concrete_declare w x T address entered ->
 tree_contract_ready entry_pre impl rho entered statement /\forall middle,tagged_tree_runs impl rho entered statement middle ->exists after,concrete_leave middle address T(wenv w)after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage du lu code loc x T body impl pre post statement callable entry_pre
 DU DS LU LS KeepBody CorrectBody ReadyBody rho w tags s n log Q final owned protected Context Admission Typed Fin Model Wf Bound Vars Shape Access Keep Checked Valid.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 pose proof(@observed_scope_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code loc x T body(contextual_tree_runs pred nl demand impl pre post statement)(borrowed_tree_vars pre post statement)
 (fun r before=>observed_contract_context pred nl demand impl pre post r(borrowed_tree_vars pre post statement) ->
 observed_admission_context pred nl demand callable entry_pre pre post r(borrowed_tree_vars pre post statement) ->tree_contract_ready entry_pre impl r before statement)
 DU DS LU LS KeepBody
 ltac:(intros r r' before after Agree Actual; exact(@contextual_tree_runs_agree pred nl demand impl pre post statement r r' before after Agree Actual))
 ltac:(intros r r' before Agree Safe Ctx Adm; eapply source_tree_contract_ready_agree; [exact Agree|]; apply Safe;
 [eapply observed_context_agree; [intros z H; symmetry; apply Agree,H|exact Ctx]|
 eapply observed_admission_agree; [intros z H; symmetry; apply Agree,H|exact Adm]])
 ltac:(intros r before after ts st next ll K done own private M W B V Sh Ac KK Run Good[Actual Ctx];
 exact(@CorrectBody r before after ts st next ll K done own private Ctx M W B V Sh Ac KK Run Good Actual))
 ltac:(intros r before ts st next ll K done own private M W B V F Sh Ac KK Run Good Ctx Adm;
 exact(@ReadyBody r before ts st next ll K done own private Ctx Adm Typed F M W B V Sh Ac KK Run Good))
 rho w tags s n log Q final owned protected Model Wf Bound Vars Fin Shape Access Keep Checked Valid)as[Progress All].
 split; [exact Progress|]. intros address entered Declare; destruct(All address entered Declare)as[Ready Return].
 split; [exact(Ready Context Admission)|]. intros middle Actual; apply Return; exact(conj Actual Context).
Qed.
