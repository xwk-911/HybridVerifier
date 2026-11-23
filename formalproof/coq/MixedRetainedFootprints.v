From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit TracedLoopExit LoopAfter
  EffectAnalysis OwnedCallAnalysis FootprintFrames DeclarationCPS FiniteExecution
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  StructuredPrefixAnalysis StructuredAnalysis MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedTreeFrames MixedPrefixEffects MixedLoopRules MixedLoopPrefixes MixedTreeAnalysis MixedTreeFootprints RetainedHeap MixedRetentionPath MixedConsumeTagged RetainedTaggedSoundness MixedContractKinds.
Import ListNotations.
Set Implicit Arguments.

(* Every proof attached to the chosen resource footprint is transported,
   including call protection and predicate write scope. No arbitrary second
   interpretation of an opaque predicate is substituted for that witness. *)
Lemma mixed_analyzed_retained_heap pred nl specs rho env body xs ys m frame :
  retained_resources xs ys ->mixed_tree_analyzed_heap pred nl specs rho env body ys m frame ->
  exists q,subperm q frame /\mixed_tree_analyzed_heap pred nl specs rho env body xs m q.
Proof.
  set(meaning:=fun r m p=>resource_meaning pred rho r m p /\
    mixed_tree_footprint_protected pred nl specs rho env body p /\
    match r with Storage _=>True|Predicate _ _=>footprint_unwritten env(mixed_tree_write_hints body)p end).
  assert(forall hs,mixed_tree_analyzed_heap pred nl specs rho env body hs=annotated_heap meaning hs)as Same.
  { intro hs; induction hs; [reflexivity|]. cbn [mixed_tree_analyzed_heap annotated_heap]; rewrite IHhs; reflexivity. }
  rewrite !Same; intros Ret Heap; exact(@retained_annotated_heap xs ys Ret meaning m frame Heap).
Qed.
Lemma mixed_scoped_retained_heap selected pred nl specs rho env body xs ys m frame :
  retained_resources xs ys ->mixed_tree_scoped_heap selected pred nl specs rho env body ys m frame ->
  exists q,subperm q frame /\mixed_tree_scoped_heap selected pred nl specs rho env body xs m q.
Proof.
  set(meaning:=fun r m p=>resource_meaning pred rho r m p /\
    mixed_tree_footprint_protected pred nl specs rho env body p /\resource_write_scope selected env(mixed_tree_write_hints body)r p).
  assert(forall hs,mixed_tree_scoped_heap selected pred nl specs rho env body hs=annotated_heap meaning hs)as Same.
  { intro hs; induction hs; [reflexivity|]. cbn [mixed_tree_scoped_heap annotated_heap]; rewrite IHhs; reflexivity. }
  rewrite !Same; intros Ret Heap; exact(@retained_annotated_heap xs ys Ret meaning m frame Heap).
Qed.
Theorem residual_analysis_from_original_frame pred nl specs rho env body keep original residual m frame :
  retained_resources residual original ->Forall(fun r=>keep r=true)residual ->
  mixed_tree_analyzed_heap pred nl specs rho env body(filter keep original)m frame ->
  exists q,subperm q frame /\mixed_tree_analyzed_heap pred nl specs rho env body residual m q.
Proof. intros Ret Selected Heap; eapply mixed_analyzed_retained_heap; [eapply retained_filter_cover; eassumption|exact Heap]. Qed.

Theorem consume_mixed_retained_frame pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->models pred nl rho s w ->(forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists kind out ll lf,Q kind out ll=(true,lf) /\log_valid pred nl lf /\
    retained_resources(h(freeze out))(h(freeze s)) /\
    (kind=true ->Forall(fun r=>keep r=true)(h(freeze out))) /\
    forall specs env body keepbody m frame,
      mixed_tree_analyzed_heap pred nl specs rho env body(filter keepbody(h(freeze s)))m frame ->
      Forall(fun r=>keepbody r=true)(h(freeze out)) ->
      exists q,subperm q frame /\mixed_tree_analyzed_heap pred nl specs rho env body(h(freeze out))m q.
Proof.
  intros Sound Model Keep Run Valid.
  destruct(@consume_mixed_tagged_retained_path pred nl rho cert check keep loc s w f plan log Q final
    Sound Model Keep Run Valid)as[kind[out[ll[lf[Ret[Filtered[End Vlast]]]]]]].
  exists kind,out,ll,lf; split; [exact End|]. split; [exact Vlast|]. split; [exact Ret|]. split.
  - intro Kind; eapply retained_forall; [apply Filtered,Kind|].
    apply Forall_forall; intros r H; apply filter_In in H; exact(proj2 H).
  - intros specs env body keepbody m frame Heap Selected.
    eapply residual_analysis_from_original_frame; eassumption.
Qed.

(* Semantic consumption and inherited frame refer to the SAME out/pc/kind.
   The earlier path theorem alone is not used to join unrelated existentials. *)
Theorem consume_mixed_tagged_inherited_frame pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  (forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind out ll lf,subperm pc(wperm w) /\mixed_kind_meaning pred nl rho [] w f kind pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    retained_resources(hopt(freeze out))(hopt(freeze s)) /\
    (kind=true ->mixed_private_residual keep out) /\Q kind out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf /\
    forall specs env body keepbody m frame,
      mixed_tree_analyzed_heap pred nl specs rho env body(filter keepbody(h(freeze s)))m frame ->
      Forall(fun r=>keepbody r=true)(h(freeze out)) ->
      exists q,subperm q frame /\mixed_tree_analyzed_heap pred nl specs rho env body(h(freeze out))m q.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  destruct(@consume_mixed_tagged_sound_retained pred nl rho cert check keep loc s w f plan log Q final
    Sound Policy Model Wf Keep Run Valid)as[pc[kind[out[ll[lf[Sub[Inv[Residual[Wr[Layout[Ret[CacheRet[Filtered[End[Vl Vf]]]]]]]]]]]]]]].
  exists pc,kind,out,ll,lf; split; [exact Sub|]. split; [exact Inv|]. split; [exact Residual|]. split; [exact Wr|].
  split; [exact CacheRet|]. split; [exact Layout|]. split; [exact End|]. split; [exact Vl|]. split; [exact Vf|].
  intros specs env body keepbody m frame Heap Selected; eapply residual_analysis_from_original_frame; eassumption.
Qed.

Theorem source_residual_scope_from_retention pred nl specs rho check s initial body keep residual frame :
  symcheck_sound check ->models pred nl rho s initial ->subperm frame(wperm initial) ->
  retained_resources residual(h(freeze s)) ->Forall(fun r=>keep r=true)residual ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter keep(h(freeze s)))(wmem initial)frame ->
  exists q,subperm q(wperm initial) /\subperm q frame /\
    mixed_tree_scoped_heap(select_havoc check s(mixed_tree_write_hints body))pred nl specs rho(wenv initial)body residual(wmem initial)q.
Proof.
  intros Solver Model Sub Ret Selected Heap.
  destruct(@residual_analysis_from_original_frame pred nl specs rho(wenv initial)body keep(h(freeze s))residual(wmem initial)frame
    Ret Selected Heap)as[q[Included Analysis]].
  exists q; split; [intros a H; apply Sub,Included,H|]. split; [exact Included|].
  eapply mixed_tree_analyzed_scope; eassumption.
Qed.
