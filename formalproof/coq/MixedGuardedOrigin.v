From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit LoopAfter TracedLoopExit
  DeclarationCPS FiniteExecution ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredLoop StructuredEffects StructuredFrames StructuredPrefixAnalysis
  EffectAnalysis FootprintFrames StructuredAnalysis StructuredFootprints StructuredExitAnalysis ResidualLayout MixedAssertions MixedConsumeTagged MixedContractKinds MixedTemplateCall MixedProgram MixedTree
  MixedTreeSoundness MixedLoopRules MixedLoopPrefixes MixedLoopLayout MixedTreeEffects MixedPrefixEffects
  MixedTreeAnalysis MixedTreeFootprints MixedTreeExitAnalysis MixedFrameVCSeparation MixedPrefixSeparation RetainedHeap RetainedLoopExit MixedAnalysisAgreement MixedCacheOrigin.
From HybridQCP Require Import MixedGuardedExit MixedGuardedEvidence.
Import ListNotations.
Set Implicit Arguments.
Theorem guarded_prefixes_from_syntax pred nl specs impl rho cert check loc kb kc retain select run s initial
    invariant guard body n po log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->selector_scoped select ->
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  functions_preserve_finiteness impl ->body_keeps_log run ->
  body_sound pred nl run(mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)
    (fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->finite_world initial ->
  below n(mixed_tree_vars specs body) ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  (forall next,preserves_log(Q next)) ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter kb(h(freeze s)))(wmem initial)po ->
  mixed_guarded_exec_loop pred nl cert check kb kc retain(select_havoc check s(mixed_tree_write_hints body))select loc run s invariant guard n log Q=(true,final) ->
  log_valid pred nl final ->
  forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\
    (exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->mixed_tree_ready_safe pred nl specs impl body rho reached.
Proof.
 intros Sound Policy Local Select Contracts Finite Keep Body Model Wf Bound Fin Bb Bi Bg Sub Qkeep Heap Run Valid.
 set(selected:=select_havoc check s(mixed_tree_write_hints body))in *.
 destruct(@guarded_loop_attempts pred nl rho cert check loc kb kc retain selected select run s initial invariant guard n log Q final
 Model Qkeep Run Valid)as[rb[lb[la[Checked[After[Vb[Va[Recovery Precise]]]]]]]].
 destruct(@mixed_consume_loop_entry_sound pred nl rho cert check kc select s initial invariant guard n lb
  (fun next out ll=>mixed_reconstruct_loop_exit check selected(guarded_loop_residual retain out)invariant guard next ll Q)la
  Sound Policy Select Model Wf Bound Bi Bg
  ltac:(intros next out ll vc Member; apply mixed_reconstruct_loop_exit_keeps_log; assumption)After Va)
 as[Guard[rho1[next[pc[out[ll[lf[A[Le[Subc[Inv Rest]]]]]]]]]]].
 assert(mixed_cutpoint pred nl rho invariant guard initial)as Initial.
 { split; [exact Fin|]. split; [exact Guard|exists pc; auto]. }
 destruct rb.
 - eapply(@framed_mixed_prefixes_from_effects pred nl specs impl rho cert check kb kc selected select run s initial
   invariant guard body n po log lb); try eassumption.
   intros count reached events Prefix; eapply mixed_tree_scope_from_syntax; [exact Prefix|exact Sub|].
   eapply mixed_tree_analyzed_scope; eassumption.
 - intros count reached Prefix; destruct(@false_guard_has_no_iteration
   (fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached(Recovery eq_refl)Prefix)as[-> ->].
   split; [exact Initial|]. split; [exists[]; constructor|].
   intros value Eval NZ; exfalso; apply NZ; eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.

(* Only the entry analysis is supplied. Actual residual coverage, empty-cache
   preservation, and invariant/frame separation are derived below. *)
Record guarded_origin_certificate pred nl specs check(config:loop_configuration)rho s w loc body : Prop := {
 guarded_matching_scoped : selector_scoped(loop_select(config loc s));
 guarded_havoc_computed : loop_modified(config loc s)=select_havoc check s(mixed_tree_write_hints body);
 guarded_entry_frame : exists frame,subperm frame(wperm w) /\
  mixed_tree_analyzed_heap pred nl specs rho(wenv w)body(filter(loop_keep_body(config loc s))(h(freeze s)))(wmem w)frame
}.

Theorem checked_guarded_while_from_origin pred nl impl rho cert check wu cu du lu specs config loc inv guard body run s w n log Q final :
  mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->
  guarded_origin_certificate pred nl specs check config rho s w loc body ->
  body_keeps_log run ->body_sound pred nl run
    (mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)(fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n(mixed_tree_vars specs(MWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
  mixed_guarded_exec_loop pred nl cert check(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
    (loop_keep_body(config loc s))(loop_modified(config loc s))(loop_select(config loc s))loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  mixed_tree_ready_safe pred nl specs impl(MWhile loc inv guard body)rho w /\
  forall after,mixed_tree_runs impl rho w(MWhile loc inv guard body)after ->program_post pred nl rho n after Q.
Proof.
  intros Interfaces Certificate Log Body Model Wf Bound Fin Bp Keep Run Valid.
  pose proof(mixed_tree_base_interfaces Interfaces)as Base.
  pose proof Certificate as[Select Modified[po[Sub Scope]]].
  pose proof Bp as Bparts; cbn[mixed_tree_vars]in Bparts; apply below_app in Bparts as[Bi Bparts]; apply below_app in Bparts as[Bg Bb].
  assert(vc_valid pred nl(HVC 0(freeze(fst(loop_seed(loop_keep_body(config loc s))
      (select_havoc check s(mixed_tree_write_hints body))s n)))
    (mixed_local_frame_goal pred nl(fst(loop_seed(loop_keep_body(config loc s))
      (select_havoc check s(mixed_tree_write_hints body))s n))inv)))as FrameVC.
  { rewrite <-Modified; eapply guarded_frame_vc_valid;
      [exact Log|exact Model|exact Keep|exact Run|exact Valid]. }
  assert(forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard w count reached ->
    mixed_cutpoint pred nl rho inv guard reached /\
    (exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body w count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->mixed_tree_ready_safe pred nl specs impl body rho reached)as Prefixes.
  { eapply(@guarded_prefixes_from_syntax pred nl specs impl rho cert check loc(loop_keep_body(config loc s))
      (loop_keep_consume(config loc s))(loop_keep_body(config loc s))(loop_select(config loc s))
      run s w inv guard body n po log Q final).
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
  - destruct(@guarded_loop_exit_with_retention pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
      (loop_keep_body(config loc s))(loop_modified(config loc s))(loop_select(config loc s))
      run(fun rho w after=>mixed_tree_runs impl rho w body after)
      s w inv guard n log Q final(mixed_program_solver Base)(mixed_program_policy Base)Select Model Wf Bound Bi Bg Keep
      ltac:(intros count reached Prefix; exact(proj1(Prefixes count reached Prefix)))Run Valid)
      as[rho1[next[consumed[kind[residual[A[Le[Subc[Inv[Residual[Wr[Br[Layout[Ret[CacheRet[Filtered All]]]]]]]]]]]]]]]].
    intros after Actual; destruct(mixed_while_runs_has_prefix Actual)as[count[Prefix Guard]].
    apply(All count after Prefix Guard).
    set(trimmed:=guarded_loop_residual(loop_keep_body(config loc s))residual).
    assert(retained_resources(h(freeze trimmed))(h(freeze s)))as Ret'.
    { eapply retained_trans; [apply retained_filter|exact Ret]. }
    assert(Forall(fun r=>loop_keep_body(config loc s)r=true)(h(freeze trimmed)))as Covered.
    { apply Forall_forall; intros r Member; apply filter_In in Member; tauto. }
    destruct(@source_residual_scope_after_extension pred nl specs rho rho1 check s w body(loop_keep_body(config loc s))
      (h(freeze trimmed))po n(mixed_program_solver Base)Model Bound Bb A Sub Ret' Covered Scope)as[po'[Sub'[Included Scope']]].
    rewrite <-Modified in Scope'.
    assert(forall pc,subperm pc(wperm after) ->mixed_meaning pred nl rho [] after inv pc ->disjoint pc po')as Separate.
    { intros pc Subpc Target; eapply disjoint_subframe; [|exact Included].
      destruct(proj1(proj2(Prefixes count after Prefix)))as[events Effects].
      eapply mixed_prefix_frame_vc_separates;
        [exact(mixed_program_solver Base)|exact(mixed_program_predicates Base)|exact Effects|exact Model|
         exact Bound|exact Bi|exact Sub|exact Scope|exact FrameVC|exact Subpc|exact Target]. }
    exact(@mixed_tree_exit_from_syntax pred nl specs impl rho rho1 check(loop_modified(config loc s))trimmed inv guard body w consumed count after loc po'
      (mixed_program_predicates Base)(mixed_program_contracts Base)(bounded_agreement Bp A)Ready Prefix (@guarded_residual_symbolic pred rho1 (loop_keep_body(config loc s)) residual (transfer w consumed) Residual) Sub' Scope'
        ltac:(intros r Member; contradiction) Separate).
Qed.

