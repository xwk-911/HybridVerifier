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
From HybridQCP Require Import TaggedSourceTree ObservedScope BorrowedTree.
From HybridQCPWork Require Import ObservedContractValuation ScopedObservedTreeInterfaces.
Theorem scoped_observed_scope_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 forall du lu code loc x T body impl pre post statement,
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 access_tree_keeps body ->scoped_observed_tree_correct(recursive_read_predicates canonical table nl)nl demand impl pre post statement body ->
 forall rho w entered middle after address tags s n log Q final owned borrowed,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post statement) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post statement) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 borrowed_scope_cps fuel(recursive_read_predicates canonical table nl)check table du lu code loc x T tags s n log body Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 concrete_declare w x T address entered ->tagged_tree_runs impl rho entered statement middle ->concrete_leave middle address T(wenv w)after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage du lu code loc x T body impl pre post statement DU DS LU LS KeepBody CorrectBody
 rho w entered middle after address tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid Declare Actual Leave.
 eapply(@observed_scope_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code loc x T body(contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post statement)(borrowed_tree_vars pre post statement)
 DU DS LU LS KeepBody).
 - intros r r' before result Agree Run; eapply contextual_tree_runs_agree; eassumption.
 - intros r before result ts st next ll K done own private M W B V Sh Ac KeepK Run Good[Actual0 Ctx].
   exact(@CorrectBody r before result ts st next ll K done own private Ctx M W B V Sh Ac KeepK Run Good Actual0).
 - exact Model.
 - exact Wf.
 - exact Bound.
 - exact Vars.
 - exact Shape.
 - exact Access.
 - exact Keep.
 - exact Checked.
 - exact Valid.
 - exact Declare.
 - exact(conj Actual Context).
 - exact Leave.
Qed.
