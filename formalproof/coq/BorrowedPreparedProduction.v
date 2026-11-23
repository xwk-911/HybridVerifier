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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedPreparedProduction BorrowedAccessWrite BorrowedAccessBounds BorrowedCallPartition BorrowedHeapRestore.
Definition prepared_call_tags retained(pair:tagged_path) :=returned_call_tags(partition_side true(snd pair))retained.
Definition produce_borrowed_prepared_path check start c origin retained pair log
 (Q:tagged_resources->nat->continuation) :=
 produce_prepared_tagged_path check start c origin pair log
 (fun next out ll=>Q(prepared_call_tags retained pair)next(restore_access_heap(prepared_call_tags retained pair)out)ll).
Lemma produce_borrowed_prepared_keeps check start c origin retained pair log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(produce_borrowed_prepared_path check start c origin retained pair log Q)).
Proof. intros Keep; apply produce_prepared_tagged_path_keeps; intros next out ll; apply Keep. Qed.
Lemma prepared_call_tags_bounded n retained pair :below n(access_vars retained) ->
 below n(access_vars(snd pair)) ->below n(access_vars(prepared_call_tags retained pair)).
Proof.
 intros Retained Pair; unfold access_vars,prepared_call_tags; rewrite returned_call_erasure,flat_map_app.
 apply below_app; split; [apply(@partition_side_bounded n(snd pair)true Pair)|exact Retained].
Qed.
Theorem produce_borrowed_prepared_sound pred nl rho check start c origin retained pair log Q final w values reads logical remaining borrowed total :
 symcheck_sound check ->tagged_argument_path_model pred nl rho w values reads logical(union_perm remaining borrowed)total pair ->
 tagged_access_model pred rho w retained remaining borrowed ->below start(access_vars retained) ->
 heap_wf(freeze(refined_context(fst pair))) ->seeded_case_checks nl rho w c origin(fst pair) ->
 subperm total(wperm w) ->(forall tags next,preserves_log(Q tags next)) ->
 produce_borrowed_prepared_path check start c origin retained pair log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 map snd(prepared_call_tags retained pair)=h(freeze out) /\
 tagged_access_model pred rho' w(prepared_call_tags retained pair)(union_perm(read_logical_permission logical total reads)remaining)borrowed /\
 below next(access_vars(prepared_call_tags retained pair)) /\
 Q(prepared_call_tags retained pair)next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Result Retained RetainedBound Wf Tests Sub Keep Run Valid.
 destruct pair as[path tags]; cbn in Result.
 destruct Result as(PathTests & Model & Values & Heap & Seen & Shape & Logical & Private & Apart & Join).
 destruct(@prepared_production_bounds start c origin(path,tags))as[Le[State FormulaBound]].
 assert(subperm(trace_footprint total reads)(wperm w))as Owned by(eapply visible_trace_subperm; eassumption).
 assert(mixed_meaning pred nl rho[]w(prepared_production_formula c origin(path,tags))(trace_footprint total reads))as Formula.
 { apply open_seeded_path_meaning; split; [exact Heap|exact Tests]. }
 assert(tagged_access_model pred rho w(prepared_call_tags retained(path,tags))
   (union_perm(read_logical_permission logical total reads)remaining)borrowed)as Access.
 { apply returned_call_access; [exact Retained|exact Logical| |exact Apart].
   intros a Own; apply Owned,Join; left; exact Own. }
 assert(below(prepared_production_bound start c origin(path,tags))(access_vars(prepared_call_tags retained(path,tags))))as TagsBound.
 { apply prepared_call_tags_bounded; [eapply below_mono; eassumption|].
   unfold access_vars; cbn; rewrite Shape; apply bound_h,State. }
 unfold produce_borrowed_prepared_path,produce_prepared_tagged_path in Run.
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context(refined_context path))w
 (prepared_production_formula c origin(path,tags))(prepared_production_bound start c origin(path,tags))
 (fun _=>False)(trace_footprint total reads)log
 (fun next out ll=>Q(prepared_call_tags retained(path,tags))next(restore_access_heap(prepared_call_tags retained(path,tags))out)ll)final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)FormulaBound
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)Formula Owned ltac:(intros x H F; contradiction)
 ltac:(intros next out ll; apply Keep)Run Valid)
 as(rho' & next & produced & pout & ll & lf & Agree & Next & Bound & Out & OutWf & OutHeap & OutJoin & End & Vl & Vf).
 assert(tagged_access_model pred rho' w(prepared_call_tags retained(path,tags))
   (union_perm(read_logical_permission logical total reads)remaining)borrowed)as Access'.
 { eapply tagged_access_agrees; eassumption. }
 assert(below next(access_vars(prepared_call_tags retained(path,tags))))as TagsNext by(eapply below_mono; eassumption).
 exists rho',next,(restore_access_heap(prepared_call_tags retained(path,tags))produced),ll,lf.
 split; [intros x Lt; apply Agree; lia|]. split; [lia|]. split; [apply restore_access_heap_bounded; assumption|].
 split; [eapply restore_access_heap_models; eassumption|]. split; [exact OutWf|]. split; [reflexivity|].
 split; [exact Access'|]. split; [exact TagsNext|]. split; [exact End|]. split; assumption.
Qed.
