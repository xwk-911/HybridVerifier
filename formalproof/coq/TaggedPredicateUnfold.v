From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations SourceExposureCoverage IndexedSymbolicUnfold
 AutomaticPredicateExposure SymbolicProductionPartition TaggedHeapPartition ResourceCaseAlgebra.
Import ListNotations.
Set Implicit Arguments.
Definition unfold_tagged_predicate_at check table s xs index start log K :=match nth_error xs index with
 |Some(side,Predicate _ _)=>unfold_symbolic_predicate_at check table s index start log(fun next out ll=>
 K next(replace_tagged_resource index side
 (firstn(length(h(freeze out))-length(remove_unfold_index index(h(freeze s))))(h(freeze out)))xs)out ll)
 |_ =>(false,log)end.
Theorem unfold_tagged_predicate_keeps check table s xs index start log K :
 (forall next tags out ll v,In v ll ->In v(snd(K next tags out ll))) ->forall v,In v log ->
 In v(snd(unfold_tagged_predicate_at check table s xs index start log K)).
Proof.
 intros Keep v Member; unfold unfold_tagged_predicate_at; destruct(nth_error xs index)as[[side[r|id args]]|]; try exact Member.
 apply unfold_symbolic_predicate_at_keeps; [intros next out ll; apply Keep|exact Member].
Qed.
Theorem unfold_tagged_predicate_sound check actual_check table nl demand rho s w xs index side id args start target other total log K final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 map snd xs=h(freeze s) ->nth_error xs index=Some(side,Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
 (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side side xs)(wmem w)target ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side(negb side)xs)(wmem w)other ->
 disjoint target other ->joins target other total ->subperm total(wperm w) ->
 (forall next tags out ll v,In v ll ->In v(snd(K next tags out ll))) ->
 unfold_tagged_predicate_at actual_check table s xs index start log K=(true,final) ->log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out tags ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates check table nl)nl rho' out w /\
 heap_wf(freeze out) /\map snd tags=h(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(partition_side side tags)(wmem w)target /\
 heap_meaning(recursive_read_predicates check table nl)rho'(partition_side(negb side)tags)(wmem w)other /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)total /\
 K next tags out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Shape Selected CanonicalCoverage ActualCoverage Model Wf Bound Target Other Apart Join Sub Keep Run Valid.
 assert(nth_error(h(freeze s))index=Some(Predicate id args))as At.
 { rewrite <-Shape,nth_error_map,Selected; reflexivity. }
 pose proof(@selected_predicate_bounded start s index id args Bound At)as Args.
 destruct(@selected_partition_frame(recursive_read_predicates check table nl)rho(wmem w)xs index side id args target Selected Target)
 as[pc[rest[Block[Remaining[Drest Jrest]]]]].
 assert(disjoint rest other)as Dother by(intros x R O; apply(Apart x); [apply Jrest; right; exact R|exact O]).
 assert(heap_meaning(recursive_read_predicates check table nl)rho(remove_unfold_index index(h(freeze s)))(wmem w)(union_perm rest other))as Private.
 { rewrite <-Shape,<-remove_tagged_map; eapply partition_heap_join_sides with(side:=side).
   - exact Remaining.
   - rewrite(@selected_other_side index side(Predicate id args)xs Selected); exact Other.
   - exact Dother.
   - intro x; reflexivity. }
 assert(disjoint pc(union_perm rest other))as Separate.
 { intros x C[R|O]; [exact(Drest x C R)|apply(Apart x); [apply Jrest; left; exact C|exact O]]. }
 assert(joins pc(union_perm rest other)total)as Total.
 { intro x; rewrite(Join x),(Jrest x); unfold union_perm; tauto. }
 unfold unfold_tagged_predicate_at in Run; rewrite Selected in Run.
 destruct(@unfold_given_partition_sound check actual_check table nl demand rho s w index id args start total pc(union_perm rest other)log
 (fun next out ll=>K next(replace_tagged_resource index side
 (firstn(length(h(freeze out))-length(remove_unfold_index index(h(freeze s))))(h(freeze out)))xs)out ll)final
 Sound ActualSound Local Demand Certified Closed Scope Args At CanonicalCoverage ActualCoverage Model Wf Bound Block Private Separate Total Sub
 ltac:(intros next out ll; apply Keep)Run Valid)
 as(rho' & next & out & ll & lf & delta & Agree & Le & Bout & Mout & Wout & Hout & Output & New & Remainder & Step & Vl & Vf).
 assert(below start(flat_map resource_vars(map snd(remove_tagged_index index xs))))as RestBound.
 { rewrite remove_tagged_map,Shape; intros x Member; apply in_flat_map in Member as[r[Member Vars]].
   apply(bound_h Bound),in_flat_map; exists r; split; [eapply remove_unfold_subset; exact Member|exact Vars]. }
 assert(heap_meaning(recursive_read_predicates check table nl)rho'(partition_side side(remove_tagged_index index xs))(wmem w)rest)as Remaining'.
 { apply(@heap_agree(recursive_read_predicates check table nl)rho rho' _
    (bounded_agreement(@partition_side_bounded start(remove_tagged_index index xs)side RestBound)Agree)); exact Remaining. }
 assert(heap_meaning(recursive_read_predicates check table nl)rho'(partition_side(negb side)xs)(wmem w)other)as Other'.
 { apply(@heap_agree(recursive_read_predicates check table nl)rho rho' _
    (bounded_agreement(@partition_side_bounded start xs(negb side)ltac:(rewrite Shape; apply bound_h,Bound))Agree)); exact Other. }
 assert(firstn(length(h(freeze out))-length(remove_unfold_index index(h(freeze s))))(h(freeze out))=delta)as Prefix.
 { rewrite Output; apply recover_production_prefix. }
 rewrite Prefix in Step.
 exists rho',next,out,(replace_tagged_resource index side delta xs),ll,lf.
 split; [exact Agree|]. split; [exact Le|]. split; [exact Bout|]. split; [exact Mout|]. split; [exact Wout|]. split.
 - rewrite replacement_resource_shape,Shape; symmetry; exact Output.
 - split.
   + rewrite replacement_same_side; apply resource_heap_append; exists pc,rest; auto.
   + split; [rewrite replacement_other_side,(@selected_other_side index side(Predicate id args)xs Selected); exact Other'|].
     split; [exact Hout|]. split; [exact Step|auto].
Qed.
