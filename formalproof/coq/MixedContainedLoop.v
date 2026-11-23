From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit LoopAfter TracedLoopExit
  DeclarationCPS FiniteExecution ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredLoop StructuredEffects StructuredFrames StructuredPrefixAnalysis
  EffectAnalysis FootprintFrames StructuredAnalysis StructuredFootprints StructuredExitAnalysis ResidualLayout MixedAssertions MixedConsumeTagged MixedContractKinds MixedTemplateCall MixedProgram MixedTree
  MixedTreeSoundness MixedLoopRules MixedLoopPrefixes MixedLoopLayout MixedTreeEffects MixedPrefixEffects
  MixedTreeAnalysis MixedTreeFootprints MixedTreeExitAnalysis MixedFrameVCSeparation MixedPrefixSeparation.
Import ListNotations.
Set Implicit Arguments.

(* The exit witness is included in the entry frame; separation from the
   invariant is DERIVED from the already emitted local-frame VC. No field
   assumes an invariant/frame separation theorem or an execution result. *)
Record mixed_contained_loop_certificate pred nl specs impl check(config:loop_configuration)rho s w n loc inv guard body : Prop := {
  contained_matching_scoped : selector_scoped(loop_select(config loc s));
  contained_havoc_computed : loop_modified(config loc s)=select_havoc check s(mixed_tree_write_hints body);
  contained_resources : exists frame,subperm frame(wperm w) /\
    mixed_tree_analyzed_heap pred nl specs rho(wenv w)body(filter(loop_keep_body(config loc s))(h(freeze s)))(wmem w)frame /\
    forall rho1 next consumed kind residual count after,
      agrees_below n rho rho1 ->n<=next ->subperm consumed(wperm w) ->
      mixed_kind_meaning pred nl rho [] w inv kind consumed ->symbolic_models pred rho1(freeze residual)(transfer w consumed) ->
      heap_wf(freeze residual) ->bounded_state next residual ->
      (kind=true ->mixed_private_residual(loop_keep_consume(config loc s))residual) ->
      body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard w count after ->cevaluates rho after guard 0 ->
      mixed_cutpoint pred nl rho inv guard after ->
      exists po,subperm po(wperm w) /\
        mixed_tree_scoped_heap(loop_modified(config loc s))pred nl specs rho1(wenv w)body(h(freeze residual))(wmem w)po /\
        (forall r,In r(surviving_cache check(loop_modified(config loc s))residual) ->exists p,subperm p(wperm w) /\
          resource_meaning pred rho1 r(wmem w)p /\mixed_tree_footprint_protected pred nl specs rho1(wenv w)body p /\
          footprint_unwritten(wenv w)(mixed_tree_write_hints body)p) /\subperm po frame
}.

Theorem checked_mixed_while_contained pred nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final :
  mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->
  mixed_contained_loop_certificate pred nl specs impl check config rho s w n loc inv guard body ->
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
  pose proof Certificate as[Select Modified[po[Sub[Scope ExitScope]]]].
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
  - destruct(@mixed_loop_exit_with_layout pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
      (loop_modified(config loc s))(loop_select(config loc s))
      (fun st next ll K=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st body next ll K)(fun rho w after=>mixed_tree_runs impl rho w body after)
      s w inv guard n log Q final(mixed_program_solver Base)(mixed_program_policy Base)Select Model Wf Bound Bi Bg Keep
      ltac:(intros count reached Prefix; exact(proj1(Prefixes count reached Prefix)))Run Valid)
      as[rho1[next[consumed[kind[residual[A[Le[Subc[Inv[Residual[Wr[Br[Layout All]]]]]]]]]]]]].
    intros after Actual; destruct(mixed_while_runs_has_prefix Actual)as[count[Prefix Guard]].
    apply(All count after Prefix Guard).
    destruct(ExitScope rho1 next consumed kind residual count after A Le Subc Inv Residual Wr Br Layout Prefix Guard(proj1(Prefixes count after Prefix)))
      as[po'[Sub'[Scope'[Cache Included]]]].
    assert(forall pc,subperm pc(wperm after) ->mixed_meaning pred nl rho [] after inv pc ->disjoint pc po')as Separate.
    { intros pc Subpc Target; eapply disjoint_subframe; [|exact Included].
      destruct(proj1(proj2(Prefixes count after Prefix)))as[events Effects].
      eapply mixed_prefix_frame_vc_separates;
        [exact(mixed_program_solver Base)|exact(mixed_program_predicates Base)|exact Effects|exact Model|
         exact Bound|exact Bi|exact Sub|exact Scope|exact FrameVC|exact Subpc|exact Target]. }
    exact(@mixed_tree_exit_from_syntax pred nl specs impl rho rho1 check(loop_modified(config loc s))residual inv guard body w consumed count after loc po'
      (mixed_program_predicates Base)(mixed_program_contracts Base)(bounded_agreement Bp A)Ready Prefix Residual Sub' Scope' Cache Separate).
Qed.
