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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedProduction.
From HybridQCP Require Import TaggedReadPartition TaggedRecursiveArguments TaggedPreparedConsume CheckedArgumentExposure TracedReadReflection ReadTraceDeterminism BoundReadExpressions ReadArguments ArgumentCoverage ExposedArgumentFootprint RefiningDelta.
From HybridQCPWork Require Import ObservedReadPartition.
From HybridQCP Require Import BorrowedHeapRestore BorrowedCallPartition ResourceCaseAlgebra RefiningHeapOrigin.

Definition observed_prepared_tags retained checked(pair:tagged_path) :=
 returned_call_tags(partition_side true(observed_argument_tags checked pair))
 (map(fun r=>(false,r))(refinement_delta(h(freeze checked))(h(freeze(refined_context(fst pair)))))++retained).
Lemma add_observed_access pred rho w tags owned seen delta added :
 tagged_access_model pred rho w tags owned seen ->heap_meaning pred rho delta(wmem w)added ->
 subperm added(wperm w) ->disjoint added(union_perm owned seen) ->
 tagged_access_model pred rho w(map(fun r=>(false,r))delta++tags)owned(union_perm added seen).
Proof.
 intros[Owned[Seen[Apart Sub]]]Delta AddedSub Separate.
 unfold tagged_access_model; rewrite !partition_side_app,!partition_side_repeated; cbn; split; [exact Owned|]. split.
 - apply resource_heap_append; exists added,seen; split.
   + intros x A B; apply(Separate x A); right; exact B.
   + split; [intro x; reflexivity|]; split; assumption.
 - split.
   + intros x Own[New|Old]; [apply(Separate x New); left; exact Own|exact(Apart x Own Old)].
   + intros x[Own|[New|Old]]; [apply Sub; left; exact Own|apply AddedSub,New|apply Sub; right; exact Old].
Qed.
Lemma observed_delta_bounded n old hs :below n(flat_map resource_vars hs) ->below n(flat_map resource_vars(refinement_delta old hs)).
Proof.
 intros Bound x Member; apply in_flat_map in Member as[r[Member Vars]]. apply Bound,in_flat_map; exists r; split; [|exact Vars].
 unfold refinement_delta in Member; rewrite <-(firstn_skipn(length hs-length old)hs); apply in_or_app; left; exact Member.
Qed.
Lemma observed_prepared_tags_bounded n retained checked pair :below n(access_vars retained) ->
 below n(flat_map resource_vars(h(freeze(refined_context(fst pair))))) ->
 map snd(observed_argument_tags checked pair)=h(freeze(refined_context(fst pair))) ->
 below n(access_vars(observed_prepared_tags retained checked pair)).
Proof.
 intros Retained Path Shape; unfold observed_prepared_tags,access_vars; rewrite returned_call_erasure,map_app,map_map; cbn; rewrite map_id,!flat_map_app.
 apply below_app; split.
 - apply(@partition_side_bounded n(observed_argument_tags checked pair)true); unfold access_vars; rewrite Shape; exact Path.
 - apply below_app; split; [apply observed_delta_bounded,Path|exact Retained].
Qed.
Lemma observed_prepared_access pred nl rho w values reads logical remaining seen total retained checked pair :
 tagged_argument_path_model pred nl rho w values reads logical(union_perm remaining seen)total pair ->
 observed_path_partition pred rho w logical(union_perm remaining seen)total reads checked pair ->
 tagged_access_model pred rho w retained remaining seen ->
 joins logical(union_perm remaining seen)total ->subperm total(wperm w) ->
 tagged_access_model pred rho w(observed_prepared_tags retained checked pair)(union_perm logical remaining)
 (observed_read_permission seen total reads).
Proof.
 intros Result[Shape[Logical[Private[Apart[Join Delta]]]]]Retained Total Sub.
 destruct pair as[path tags]; cbn in Result.
 destruct Result as(Tests & Model & Values & Heap & Visible & OldShape & OldLogical & OldPrivate & OldApart & OldJoin).
 assert(subperm(trace_footprint total reads)(wperm w))as Whole by(eapply visible_trace_subperm; eassumption).
 assert(subperm(read_added_permission total reads)(wperm w))as AddedSub by(intros x[Read Outside]; apply Whole; right; exact Read).
 assert(disjoint(read_added_permission total reads)(union_perm remaining seen))as AddedApart.
 { intros x[Read Outside]Old; apply Outside,(Total x); right; exact Old. }
 unfold observed_prepared_tags; apply returned_call_access.
 - apply add_observed_access; assumption.
 - exact Logical.
 - intros x Own; apply Sub,(Total x); left; exact Own.
 - intros x Own[Old|[Added|Borrowed]]; apply(Apart x Own); [right; left; exact Old|left; exact Added|right; right; exact Borrowed].
Qed.
Definition produce_observed_prepared_path check start c origin retained checked pair log
 (Q:tagged_resources->nat->continuation) :=
 produce_prepared_tagged_path check start c origin pair log
 (fun next out ll=>Q(observed_prepared_tags retained checked pair)next(restore_access_heap(observed_prepared_tags retained checked pair)out)ll).
Lemma produce_observed_prepared_keeps check start c origin retained checked pair log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(produce_observed_prepared_path check start c origin retained checked pair log Q)).
Proof. intros Keep; apply produce_prepared_tagged_path_keeps; intros next out ll; apply Keep. Qed.
Theorem produce_observed_prepared_sound pred nl rho check start c origin retained checked pair log Q final w values reads logical remaining seen total :
 symcheck_sound check ->tagged_argument_path_model pred nl rho w values reads logical(union_perm remaining seen)total pair ->
 observed_path_partition pred rho w logical(union_perm remaining seen)total reads checked pair ->
 tagged_access_model pred rho w retained remaining seen ->below start(access_vars retained) ->
 joins logical(union_perm remaining seen)total ->
 heap_wf(freeze(refined_context(fst pair))) ->seeded_case_checks nl rho w c origin(fst pair) ->
 subperm total(wperm w) ->(forall tags next,preserves_log(Q tags next)) ->
 produce_observed_prepared_path check start c origin retained checked pair log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 map snd(observed_prepared_tags retained checked pair)=h(freeze out) /\
 tagged_access_model pred rho' w(observed_prepared_tags retained checked pair)(union_perm logical remaining)(observed_read_permission seen total reads) /\
 below next(access_vars(observed_prepared_tags retained checked pair)) /\
 Q(observed_prepared_tags retained checked pair)next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Result Observed Retained RetainedBound Total Wf Tests Sub Keep Run Valid.
 pose proof(@observed_prepared_access pred nl rho w values reads logical remaining seen total retained checked pair Result Observed Retained Total Sub)as Access.
 destruct pair as[path tags]; cbn in Result.
 destruct Result as(PathTests & Model & Values & Heap & Seen & Shape & Logical & Private & Apart & Join).
 destruct(@prepared_production_bounds start c origin(path,tags))as[Le[State FormulaBound]].
 assert(subperm(trace_footprint total reads)(wperm w))as Owned by(eapply visible_trace_subperm; eassumption).
 assert(mixed_meaning pred nl rho[]w(prepared_production_formula c origin(path,tags))(trace_footprint total reads))as Formula.
 { apply open_seeded_path_meaning; split; [exact Heap|exact Tests]. }
 assert(below(prepared_production_bound start c origin(path,tags))(access_vars(observed_prepared_tags retained checked(path,tags))))as TagsBound.
 { apply observed_prepared_tags_bounded; [eapply below_mono; eassumption|apply bound_h,State|exact(proj1 Observed)]. }
 unfold produce_observed_prepared_path,produce_prepared_tagged_path in Run.
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context(refined_context path))w
 (prepared_production_formula c origin(path,tags))(prepared_production_bound start c origin(path,tags))
 (fun _=>False)(trace_footprint total reads)log
 (fun next out ll=>Q(observed_prepared_tags retained checked(path,tags))next(restore_access_heap(observed_prepared_tags retained checked(path,tags))out)ll)final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)FormulaBound
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)Formula Owned ltac:(intros x H F; contradiction)
 ltac:(intros next out ll; apply Keep)Run Valid)
 as(rho' & next & produced & pout & ll & lf & Agree & Next & Bound & Out & OutWf & OutHeap & OutJoin & End & Vl & Vf).
 assert(tagged_access_model pred rho' w(observed_prepared_tags retained checked(path,tags))
 (union_perm logical remaining)(observed_read_permission seen total reads))as Access' by(eapply tagged_access_agrees; eassumption).
 assert(below next(access_vars(observed_prepared_tags retained checked(path,tags))))as TagsNext by(eapply below_mono; eassumption).
 exists rho',next,(restore_access_heap(observed_prepared_tags retained checked(path,tags))produced),ll,lf.
 split; [intros x Lt; apply Agree; lia|]. split; [lia|]. split; [apply restore_access_heap_bounded; assumption|].
 split; [eapply restore_access_heap_models; eassumption|]. split; [exact OutWf|]. split; [reflexivity|].
 split; [exact Access'|]. split; [exact TagsNext|]. split; [exact End|]. split; assumption.
Qed.
