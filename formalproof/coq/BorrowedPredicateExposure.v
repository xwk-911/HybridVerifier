From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations SourceExposureCoverage IndexedSymbolicUnfold
 AutomaticPredicateExposure SymbolicProductionPartition TaggedHeapPartition ResourceCaseAlgebra.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedPredicateUnfold BorrowedAccessWrite.
From HybridQCP Require Import BorrowedAccessBounds.
Theorem unfold_borrowed_predicate_access check actual_check table nl demand rho s w xs index side id args start owned borrowed log K final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 map snd xs=h(freeze s) ->nth_error xs index=Some(side,Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
 (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 tagged_access_model(recursive_read_predicates check table nl)rho w xs owned borrowed ->
 (forall next tags out ll v,In v ll ->In v(snd(K next tags out ll))) ->
 unfold_tagged_predicate_at actual_check table s xs index start log K=(true,final) ->log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out tags ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates check table nl)nl rho' out w /\
 heap_wf(freeze out) /\map snd tags=h(freeze out) /\
 tagged_access_model(recursive_read_predicates check table nl)rho' w tags owned borrowed /\
 below next(access_vars tags) /\
 K next tags out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Shape Selected CanonicalCoverage ActualCoverage Model Wf Bound
 [Owned[Borrowed[Apart Sub]]]Keep Run Valid.
 assert(heap_meaning(recursive_read_predicates check table nl)rho(partition_side side xs)(wmem w)(if side then owned else borrowed))as Target by(destruct side; assumption).
 assert(heap_meaning(recursive_read_predicates check table nl)rho(partition_side(negb side)xs)(wmem w)(if side then borrowed else owned))as Other by(destruct side; assumption).
 assert(disjoint(if side then owned else borrowed)(if side then borrowed else owned))as Separate.
 { destruct side; [exact Apart|intros a Borrow Own; exact(Apart a Own Borrow)]. }
 assert(joins(if side then owned else borrowed)(if side then borrowed else owned)(union_perm owned borrowed))as Join.
 { destruct side; intro a; unfold union_perm; tauto. }
 destruct(@unfold_tagged_predicate_sound check actual_check table nl demand rho s w xs index side id args start
 (if side then owned else borrowed)(if side then borrowed else owned)(union_perm owned borrowed)log K final
 Sound ActualSound Local Demand Certified Closed Scope Shape Selected CanonicalCoverage ActualCoverage Model Wf Bound
 Target Other Separate Join Sub Keep Run Valid)
 as(rho' & next & out & tags & ll & lf & Agree & Le & Bout & Mout & Wout & ShapeOut & NewTarget & NewOther & Heap & Step & Vl & Vf).
 exists rho',next,out,tags,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact Bout|]. split; [exact Mout|]. split; [exact Wout|]. split; [exact ShapeOut|]. split.
 - destruct side; cbn in NewTarget,NewOther; split; [exact NewTarget| |exact NewOther|]; split; [exact NewOther| |exact NewTarget|]; split; assumption.
 - split; [unfold access_vars; rewrite ShapeOut; apply bound_h,Bout|]. split; [exact Step|]. split; assumption.
Qed.
