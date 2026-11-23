From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds ProduceCPS MixedAssertions MixedProduction ProductionPartition
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport
 SupportedPredicateDeclarations SourceExposureCoverage SymbolicRecursiveBodies SymbolicRecursiveCPS IndexedSymbolicUnfold WriteBounds GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.
Theorem produce_mixed_partition_sound pred nl rho check s w f n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (hformula_vars f) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  mixed_meaning pred nl rho [] w f pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  produce_mixed check s f n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out pout delta local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    heap_meaning pred rho' (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
    h(freeze out)=delta++h(freeze s) /\heap_meaning pred rho' delta(wmem w)pc /\
    heap_meaning pred rho'(h(freeze s))(wmem w)po /\
    Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid.
  unfold produce_mixed in Run.
  destruct (prepare_mixed [] f n) as [[body next]|] eqn:Prepared; [|discriminate].
  assert (below n (terms_vars [])) as Be by (intros x H; contradiction).
  destruct (@prepare_mixed_realizes f pred nl rho [] n body next w pc Be Bf Prepared Target)
    as [rho' [Agree Meaning]].
  pose proof (@prepare_mixed_monotone f [] n body next Prepared) as Le.
  pose proof (@prepare_mixed_bounded f [] n body next Be Bf Prepared) as BoundF.
  assert (models pred nl rho' s w) as Model'.
  { apply (@snapshot_agree pred nl rho rho' (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (heap_meaning pred rho' (h (freeze s)) (wmem w) po) as Old'.
  { apply (@heap_agree pred rho rho' (h (freeze s)) (bounded_agreement (bound_h Bs) Agree)); exact Old. }
  rewrite (@produce_bounded_guard body next check s log (Q next) (@below_mono n next _ Le Bs) BoundF) in Run.
  destruct (@produce_cps_partition_sound body pred nl rho' check s w po pc log (bounded_continuation next (Q next)) final
    Sound Model' Wf Old' Subo Meaning Subc D (bounded_continuation_keeps next (Keep next)) Run Valid)
    as(out & pout & delta & local_log & after_log & Mout & Wout & Hout & Join & Shape & New & K & Vl & Va).
  unfold bounded_continuation in K.
  destruct (state_boundb next out) eqn:Bound; [|discriminate].
  apply state_boundb_spec in Bound.
  exists rho',next,out,pout,delta,local_log,after_log; tauto.
Qed.
Theorem produce_symbolic_body_partition_sound check actual_check table nl demand rho s w id args start po pc log Q final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)pc ->subperm pc(wperm w) ->disjoint pc po ->
 (forall next,preserves_log(Q next)) ->produce_symbolic_recursive_body actual_check table s id args start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out pout delta ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
 h(freeze out)=delta++h(freeze s) /\heap_meaning(recursive_read_predicates check table nl)rho' delta(wmem w)pc /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze s))(wmem w)po /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Args CanonicalCoverage ActualCoverage Model Wf Bound Heap Subo Block Subc Apart Keep Run Valid.
 assert(mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(symbolic_recursive_body actual_check table id args start)pc)as Body.
 { apply(@certified_symbolic_recursive_body_exact check actual_check table nl demand id args start rho w pc
     Sound ActualSound Args Closed Scope Local Demand Certified CanonicalCoverage ActualCoverage Subc),Block. }
 eapply produce_mixed_partition_sound; try eassumption.
 apply symbolic_recursive_body_bounded.
Qed.

Theorem unfold_symbolic_predicate_partition_sound check actual_check table nl demand rho s w index id args start owned log Q final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 below start(terms_vars args) ->nth_error(h(freeze s))index=Some(Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->unfold_symbolic_predicate_at actual_check table s index start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf pc pr delta,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)owned /\
 recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)pc /\disjoint pc pr /\joins pc pr owned /\
 h(freeze out)=delta++remove_unfold_index index(h(freeze s)) /\
 heap_meaning(recursive_read_predicates check table nl)rho' delta(wmem w)pc /\
 heap_meaning(recursive_read_predicates check table nl)rho'(remove_unfold_index index(h(freeze s)))(wmem w)pr /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Args Selected CanonicalCoverage ActualCoverage Model InputWf Bound Heap Sub Keep Run Valid.
 unfold unfold_symbolic_predicate_at in Run; rewrite Selected in Run.
 destruct(@indexed_predicate_frame(recursive_read_predicates check table nl)rho(h(freeze s))index id args(wmem w)owned Selected Heap)
 as[pc[pr[Block[Private[Apart Join]]]]].
 assert(subperm pc(wperm w))as Subc by(intros x C; apply Sub,Join; left; exact C).
 assert(subperm pr(wperm w))as Subr by(intros x R; apply Sub,Join; right; exact R).
 set(residual:=with_heaps s(remove_unfold_index index(h(freeze s)))(hopt(freeze s))).
 assert(models(recursive_read_predicates check table nl)nl rho residual w)as Residual.
 { split; [exists pr; split; assumption|]. exact(proj2 Model). }
 assert(heap_wf(freeze residual))as Wf by exact InputWf.
 assert(bounded_state start residual)as Bounded.
 { apply with_heaps_bounded; [exact Bound| |exact(bound_hopt Bound)].
   intros x Member; apply in_flat_map in Member as[r[Member Vars]]; apply(bound_h Bound),in_flat_map; exists r; split; [eapply remove_unfold_subset; exact Member|exact Vars]. }
 destruct(@produce_symbolic_body_partition_sound check actual_check table nl demand rho residual w id args start pr pc log Q final
   Sound ActualSound Local Demand Certified Closed Scope Args CanonicalCoverage ActualCoverage Residual Wf Bounded Private Subr Block Subc Apart Keep Run Valid)
 as(rho' & next & out & pout & delta & ll & lf & Agree & Le & Bout & Mout & Wout & OutHeap & OutJoin & Shape & New & PrivateAfter & Rest).
 exists rho',next,out,ll,lf,pc,pr,delta; split; [exact Agree|]. split; [exact Le|]. split; [exact Bout|]. split; [exact Mout|]. split; [exact Wout|]. split.
 - eapply heap_footprint_equivalent; [|exact OutHeap]. intro x; rewrite(OutJoin x),(Join x); tauto.
 - split; [exact Block|]. split; [exact Apart|]. split; [exact Join|].
   split; [exact Shape|]. split; [exact New|]. split; [exact PrivateAfter|exact Rest].
Qed.

Theorem unfold_given_partition_sound check actual_check table nl demand rho s w index id args start owned pc pr log Q final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 below start(terms_vars args) ->nth_error(h(freeze s))index=Some(Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)pc ->
 heap_meaning(recursive_read_predicates check table nl)rho(remove_unfold_index index(h(freeze s)))(wmem w)pr ->
 disjoint pc pr ->joins pc pr owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->unfold_symbolic_predicate_at actual_check table s index start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf delta,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)owned /\
 h(freeze out)=delta++remove_unfold_index index(h(freeze s)) /\
 heap_meaning(recursive_read_predicates check table nl)rho' delta(wmem w)pc /\
 heap_meaning(recursive_read_predicates check table nl)rho'(remove_unfold_index index(h(freeze s)))(wmem w)pr /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Args Selected CanonicalCoverage ActualCoverage Model InputWf Bound Block Private Apart Join Sub Keep Run Valid.
 unfold unfold_symbolic_predicate_at in Run; rewrite Selected in Run.
 assert(subperm pc(wperm w))as Subc by(intros x C; apply Sub,Join; left; exact C).
 assert(subperm pr(wperm w))as Subr by(intros x R; apply Sub,Join; right; exact R).
 set(residual:=with_heaps s(remove_unfold_index index(h(freeze s)))(hopt(freeze s))).
 assert(models(recursive_read_predicates check table nl)nl rho residual w)as Residual.
 { split; [exists pr; split; assumption|]. exact(proj2 Model). }
 assert(heap_wf(freeze residual))as Wf by exact InputWf.
 assert(bounded_state start residual)as Bounded.
 { apply with_heaps_bounded; [exact Bound| |exact(bound_hopt Bound)].
   intros x Member; apply in_flat_map in Member as[r[Member Vars]]; apply(bound_h Bound),in_flat_map; exists r; split; [eapply remove_unfold_subset; exact Member|exact Vars]. }
 destruct(@produce_symbolic_body_partition_sound check actual_check table nl demand rho residual w id args start pr pc log Q final
   Sound ActualSound Local Demand Certified Closed Scope Args CanonicalCoverage ActualCoverage Residual Wf Bounded Private Subr Block Subc Apart Keep Run Valid)
 as(rho' & next & out & pout & delta & ll & lf & Agree & Le & Bout & Mout & Wout & OutHeap & OutJoin & Shape & New & PrivateAfter & Rest).
 exists rho',next,out,ll,lf,delta; split; [exact Agree|]. split; [exact Le|]. split; [exact Bout|]. split; [exact Mout|]. split; [exact Wout|]. split.
 - eapply heap_footprint_equivalent; [|exact OutHeap]. intro x; rewrite(OutJoin x),(Join x); tauto.
 - split; [exact Shape|]. split; [exact New|]. split; [exact PrivateAfter|exact Rest].
Qed.
