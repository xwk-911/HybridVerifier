From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit LoopAfter TracedLoopExit
  DeclarationCPS FiniteExecution ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredLoop StructuredEffects StructuredFrames StructuredPrefixAnalysis
  EffectAnalysis FootprintFrames StructuredAnalysis StructuredFootprints StructuredExitAnalysis ResidualLayout MixedAssertions MixedConsumeTagged MixedContractKinds MixedTemplateCall MixedProgram MixedTree
  MixedTreeSoundness MixedLoopRules MixedLoopPrefixes MixedLoopLayout MixedTreeEffects MixedPrefixEffects
  MixedTreeAnalysis MixedTreeFootprints MixedTreeExitAnalysis MixedFrameVCSeparation MixedPrefixSeparation RetainedHeap RetainedLoopExit MixedAnalysisAgreement MixedCacheOrigin.
Import ListNotations.
Set Implicit Arguments.

Definition origin_coverageb check(config:loop_configuration)loc s body residual :=
  forallb(loop_keep_body(config loc s))(h(freeze residual)) &&
  forallb(cache_unwrittenb check s body)(surviving_cache check(loop_modified(config loc s))residual).
Lemma origin_coverageb_spec check config loc s body residual : origin_coverageb check config loc s body residual=true <->
  Forall(fun r=>loop_keep_body(config loc s)r=true)(h(freeze residual)) /\
  Forall(fun r=>cache_unwrittenb check s body r=true)(surviving_cache check(loop_modified(config loc s))residual).
Proof.
  unfold origin_coverageb; rewrite Bool.andb_true_iff; repeat rewrite forallb_forall; repeat rewrite Forall_forall; reflexivity.
Qed.

(* Entry witnesses and finite resource-selection obligations. In particular,
   no field supplies an exit frame, invariant/frame separation, actual-effect
   preservation theorem, body safety, or correctness of the continuation. *)
Record mixed_origin_loop_certificate pred nl specs (impl:function_semantics) check(config:loop_configuration)rho s w n loc inv (guard:cexpr) body : Prop := {
  origin_matching_scoped : selector_scoped(loop_select(config loc s));
  origin_havoc_computed : loop_modified(config loc s)=select_havoc check s(mixed_tree_write_hints body);
  origin_entry_frame : exists frame,subperm frame(wperm w) /\
    mixed_tree_analyzed_heap pred nl specs rho(wenv w)body(filter(loop_keep_body(config loc s))(h(freeze s)))(wmem w)frame;
  origin_retention_coverage : forall rho1 next consumed kind residual,
    agrees_below n rho rho1 ->n<=next ->subperm consumed(wperm w) ->
    mixed_kind_meaning pred nl rho [] w inv kind consumed ->symbolic_models pred rho1(freeze residual)(transfer w consumed) ->
    heap_wf(freeze residual) ->bounded_state next residual ->
    (kind=true ->mixed_private_residual(loop_keep_consume(config loc s))residual) ->
    retained_resources(h(freeze residual))(h(freeze s)) ->retained_resources(hopt(freeze residual))(hopt(freeze s)) ->
    (kind=true ->retained_resources(h(freeze residual))(filter(loop_keep_consume(config loc s))(h(freeze s)))) ->
    origin_coverageb check config loc s body residual=true /\
    cache_origin_protected pred nl specs rho w body(surviving_cache check(loop_modified(config loc s))residual)
}.

Theorem checked_mixed_while_from_origin pred nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final :
  mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->
  mixed_origin_loop_certificate pred nl specs impl check config rho s w n loc inv guard body ->
  body_sound pred nl(fun st next ll K=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st body next ll K)
    (mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)(fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n(mixed_tree_vars specs(MWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
  exec_mixed_tree pred nl cert check wu cu du lu specs code config s(MWhile loc inv guard body)n log Q=(true,final) ->log_valid pred nl final ->
  mixed_tree_ready_safe pred nl specs impl(MWhile loc inv guard body)rho w /\
  forall after,mixed_tree_runs impl rho w(MWhile loc inv guard body)after ->program_post pred nl rho n after Q.
Proof.
  intros Interfaces Certificate Body Model Wf Bound Fin Bp Keep Run Valid.
  pose proof(mixed_tree_base_interfaces Interfaces)as Base.
  pose proof Certificate as[Select Modified[po[Sub Scope]]Coverage].
  pose proof Bp as Bparts; cbn[mixed_tree_vars]in Bparts; apply below_app in Bparts as[Bi Bparts]; apply below_app in Bparts as[Bg Bb].
  assert(body_keeps_log(fun st next ll K=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st body next ll K))as Log.
  { intros st next ll K KK v H; apply exec_mixed_tree_keeps_log; assumption. }
  cbn[exec_mixed_tree]in Run.
  assert(vc_valid pred nl(HVC 0(freeze(fst(loop_seed(loop_keep_body(config loc s))
      (select_havoc check s(mixed_tree_write_hints body))s n)))
    (mixed_local_frame_goal pred nl(fst(loop_seed(loop_keep_body(config loc s))
      (select_havoc check s(mixed_tree_write_hints body))s n))inv)))as FrameVC.
  { rewrite <-Modified; eapply mixed_loop_frame_vc_valid;
      [exact(mixed_program_solver Base)|exact(mixed_program_policy Base)|exact Select|exact Log|exact Model|
       exact Wf|exact Bound|exact Bi|exact Bg|exact Keep|exact Run|exact Valid]. }
  assert(forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard w count reached ->
    mixed_cutpoint pred nl rho inv guard reached /\
    (exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body w count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->mixed_tree_ready_safe pred nl specs impl body rho reached)as Prefixes.
  { eapply(@source_mixed_prefixes_from_syntax pred nl specs impl rho cert check loc(loop_keep_body(config loc s))
      (loop_keep_consume(config loc s))(loop_select(config loc s))
      (fun st next ll K=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st body next ll K)s w inv guard body n po log Q final).
    - exact(mixed_program_solver Base).
    - exact(mixed_program_policy Base).
    - exact(mixed_program_predicates Base).
    - exact Select.
    - exact(mixed_program_contracts Base).
    - exact(mixed_tree_finite_calls Interfaces).
    - exact Log.
    - exact Body.
    - exact Model.
    - exact Wf.
    - exact Bound.
    - exact Fin.
    - exact Bb.
    - exact Bi.
    - exact Bg.
    - exact Sub.
    - exact Keep.
    - exact Scope.
    - rewrite <-Modified; exact Run.
    - exact Valid. }
  assert(mixed_tree_calls_ready pred nl specs impl rho w(MWhile loc inv guard body))as Ready.
  { intros count reached Prefix value Eval NZ; exact(proj2(proj2(proj2(Prefixes count reached Prefix))value Eval NZ)). }
  split.
  - split; [|exact Ready]. intros count reached Prefix; split.
    + exact(proj1(proj2(proj1(Prefixes count reached Prefix)))).
    + intros value Eval NZ; exact(proj1(proj2(proj2(Prefixes count reached Prefix))value Eval NZ)).
  - destruct(@mixed_loop_exit_with_retention pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
      (loop_modified(config loc s))(loop_select(config loc s))
      (fun st next ll K=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st body next ll K)(fun rho w after=>mixed_tree_runs impl rho w body after)
      s w inv guard n log Q final(mixed_program_solver Base)(mixed_program_policy Base)Select Model Wf Bound Bi Bg Keep
      ltac:(intros count reached Prefix; exact(proj1(Prefixes count reached Prefix)))Run Valid)
      as[rho1[next[consumed[kind[residual[A[Le[Subc[Inv[Residual[Wr[Br[Layout[Ret[CacheRet[Filtered All]]]]]]]]]]]]]]]].
    intros after Actual; destruct(mixed_while_runs_has_prefix Actual)as[count[Prefix Guard]].
    apply(All count after Prefix Guard).
    destruct(Coverage rho1 next consumed kind residual A Le Subc Inv Residual Wr Br Layout Ret CacheRet Filtered)as[CheckedCoverage CacheOrigin].
    apply origin_coverageb_spec in CheckedCoverage as[Covered CacheChecked].
    destruct(@source_residual_scope_after_extension pred nl specs rho rho1 check s w body(loop_keep_body(config loc s))
      (h(freeze residual))po n(mixed_program_solver Base)Model Bound Bb A Sub Ret Covered Scope)as[po'[Sub'[Included Scope']]].
    rewrite <-Modified in Scope'.
    pose proof(@surviving_cache_scope_selected_origin pred nl specs rho rho1 check(loop_modified(config loc s))s w body residual n
      (mixed_program_solver Base)Model Bound Bb A CacheRet CacheOrigin CacheChecked)as Cache.
    assert(forall pc,subperm pc(wperm after) ->mixed_meaning pred nl rho [] after inv pc ->disjoint pc po')as Separate.
    { intros pc Subpc Target; eapply disjoint_subframe; [|exact Included].
      destruct(proj1(proj2(Prefixes count after Prefix)))as[events Effects].
      eapply mixed_prefix_frame_vc_separates;
        [exact(mixed_program_solver Base)|exact(mixed_program_predicates Base)|exact Effects|exact Model|
         exact Bound|exact Bi|exact Sub|exact Scope|exact FrameVC|exact Subpc|exact Target]. }
    exact(@mixed_tree_exit_from_syntax pred nl specs impl rho rho1 check(loop_modified(config loc s))residual inv guard body w consumed count after loc po'
      (mixed_program_predicates Base)(mixed_program_contracts Base)(bounded_agreement Bp A)Ready Prefix Residual Sub' Scope' Cache Separate).
Qed.

