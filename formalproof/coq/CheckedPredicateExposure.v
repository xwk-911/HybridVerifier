From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage SymbolicRecursiveBodies IndexedSymbolicUnfold VerifiedSymbolicUnfold ReadAddressExposure CheckedAddressExposure.
Import ListNotations.
Set Implicit Arguments.
Definition unfold_predicate_exposing check table s index start addresses loc log Q :=
 unfold_symbolic_predicate_at check table s index start log
 (fun next out ll=>check_storage_exposure out addresses loc ll(Q next)).
Theorem verified_unfold_predicate_exposing_sound check actual_check table nl demand rho s w index id args start owned log Q final checker addresses loc :
 checker_sound(recursive_read_predicates check table nl)nl checker ->
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 verify_scoped_declaration check table nl demand id checker=true ->
 below start(terms_vars addresses) ->below start(terms_vars args) ->nth_error(h(freeze s))index=Some(Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->unfold_predicate_exposing actual_check table s index start addresses loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)owned /\
 trace_addresses_visible rho'(h(freeze out))(terms_denote rho addresses) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Addresses Args Selected CanonicalCoverage ActualCoverage Model InputWf Bound Heap Sub Keep Run Valid.
 unfold unfold_predicate_exposing in Run.
 assert(forall next,preserves_log(fun out ll=>check_storage_exposure out addresses loc ll(Q next)))as KeepCheck.
 { intros next out ll; apply check_storage_exposure_keeps,Keep. }
 destruct(@verified_unfold_symbolic_predicate_at_sound check actual_check table nl demand rho s w index id args start owned log
   (fun next out ll=>check_storage_exposure out addresses loc ll(Q next))final checker
   Checker Sound ActualSound Local Demand Accepted Args Selected CanonicalCoverage ActualCoverage Model InputWf Bound Heap Sub KeepCheck Run Valid)
 as[rho'[next[out[ll[lf[Agree[Le[Bout[Mout[Wout[Hout[Step[Vll Vlf]]]]]]]]]]]]].
 destruct(@check_storage_exposure_sound(recursive_read_predicates check table nl)nl rho' out w addresses loc ll(Q next)lf
 Mout(Keep next)Step Vlf)as[checked[checkedlog[Freeze[Visible[Qrun Vchecked]]]]].
 assert(terms_denote rho addresses=terms_denote rho' addresses)as Values.
 { apply terms_agree; exact(bounded_agreement Addresses Agree). }
 exists rho',next,checked,checkedlog,lf; split; [exact Agree|]. split; [exact Le|].
 split; [unfold bounded_state in *; rewrite Freeze; exact Bout|].
 split; [unfold models; rewrite Freeze; exact Mout|]. split; [rewrite Freeze; exact Wout|].
 split; [rewrite Freeze; exact Hout|]. split; [rewrite Freeze,Values; exact Visible|]. auto.
Qed.
