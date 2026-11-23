From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit LoopAfter TracedLoopExit
  DeclarationCPS FiniteExecution ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredLoop StructuredEffects StructuredFrames StructuredPrefixAnalysis
  EffectAnalysis FootprintFrames StructuredAnalysis StructuredFootprints StructuredExitAnalysis ResidualLayout.
Import ListNotations.
Set Implicit Arguments.

(* This is an explicit resource-analysis certificate, not a trusted execution
   theorem. Entry and residual heaps use their initial SL witnesses; calls
   protect those footprints and pointer writes are conservative. The final
   invariant/frame separation obligation remains visible and must later be
   discharged by the source elaboration/local-projection analysis. *)
Record loop_resource_certificate pred nl specs impl check(config:loop_configuration)rho s w n loc inv guard body : Prop := {
  loop_matching_scoped : selector_scoped(loop_select(config loc s));
  loop_havoc_computed : loop_modified(config loc s)=select_havoc check s(structured_write_hints body);
  loop_entry_resources : exists po,subperm po(wperm w) /\
    structured_analyzed_heap pred nl specs rho(wenv w)body(filter(loop_keep_body(config loc s))(h(freeze s)))(wmem w)po;
  loop_exit_resources : forall rho1 next consumed residual count after,
    agrees_below n rho rho1 ->n<=next ->symbolic_models pred rho1(freeze residual)(transfer w consumed) ->
    heap_wf(freeze residual) ->bounded_state next residual ->
    residual_layoutb(loop_keep_consume(config loc s))inv residual=true ->
    body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard w count after ->cevaluates rho after guard 0 ->
    cutpoint pred nl rho inv guard after ->
    exists po,subperm po(wperm w) /\
      structured_scoped_heap(loop_modified(config loc s))pred nl specs rho1(wenv w)body(h(freeze residual))(wmem w)po /\
      (forall r,In r(surviving_cache check(loop_modified(config loc s))residual) ->exists p,subperm p(wperm w) /\
        resource_meaning pred rho1 r(wmem w)p /\structured_footprint_protected pred nl specs rho1(wenv w)body p /\
        footprint_unwritten(wenv w)(structured_write_hints body)p) /\
      (forall pc,subperm pc(wperm after) ->hybrid_meaning pred nl rho after inv pc ->disjoint pc po)
}.

(* Extract just the real after-loop continuation, independently of how the
   induction has established all loop cutpoints. *)
Theorem structured_loop_exit_outcome pred nl rho cert check loc kb kc selected select run impl s w inv guard body n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->models pred nl rho s w ->
  heap_wf(freeze s) ->bounded_state n s ->below n(hybrid_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  (forall count after,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard w count after ->cutpoint pred nl rho inv guard after) ->
  exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rho1 next consumed residual,
    agrees_below n rho rho1 /\n<=next /\symbolic_models pred rho1(freeze residual)(transfer w consumed) /\
    heap_wf(freeze residual) /\bounded_state next residual /\residual_layoutb kc inv residual=true /\
    forall count after,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard w count after ->cevaluates rho after guard 0 ->
      exit_resource_scope pred nl rho rho1 check selected residual inv after ->program_post pred nl rho n after Q.
Proof.
  intros Solver Policy Select Model Wf Bound Bi Bg Qkeep Cutpoints Run Valid.
  destruct(@loop_with_layout_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)
    as[rho1[next[consumed[residual[ll[lf[A[Le[Sub[Inv[Residual[Wr[Br[Layout[Exit[Vl Vf]]]]]]]]]]]]]]]].
  exists rho1,next,consumed,residual; split; [exact A|]. split; [exact Le|]. split; [exact Residual|]. split; [exact Wr|]. split; [exact Br|]. split; [exact Layout|].
  intros count after Prefix FalseGuard Scope.
  destruct(Cutpoints count after Prefix)as[FinAfter[Gafter[pc[Subc InvAfter]]]].
  destruct(Scope pc Subc InvAfter)as[po[Base[Shape[Subo D]]]].
  destruct(@exit_seed_realizes pred nl rho1 check selected residual next after po Wr Br Base Shape Subo)
    as[rho2[A2[Le2[Seed[Wseed[Bseed Heap]]]]]].
  assert(agrees_below n rho rho2)as A0 by(intros z H; rewrite A2 by lia; apply A,H).
  assert(hybrid_meaning pred nl rho2 after inv pc)as I2.
  { apply(@hybrid_meaning_agree inv pred nl rho rho2 after pc(bounded_agreement Bi A0)); exact InvAfter. }
  assert(cevaluates rho2 after guard 0)as G2.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg A0)|exact FalseGuard]. }
  unfold reconstruct_loop_exit in Exit; destruct(loop_exit_seed check selected residual next)as[seed last]; cbn in Le2,Seed,Wseed,Bseed,Heap.
  apply(@program_post_weaken pred nl rho rho2 n last after Q A0 ltac:(lia)).
  exact(@produce_exit_guarded_sound pred nl rho2 check seed after inv guard last po pc ll Q lf
    Solver Seed Wseed Bseed(@below_mono n last _ ltac:(lia)Bi)(@below_mono n last _ ltac:(lia)Bg)
    Heap Subo I2 Subc D G2 Qkeep Exit Vf).
Qed.

Theorem checked_structured_while_complete pred nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final :
  lexical_interfaces pred nl cert check wu cu du lu specs impl ->
  loop_resource_certificate pred nl specs impl check config rho s w n loc inv guard body ->
  body_sound pred nl(fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K)
    (structured_vars specs body)(structured_ready_safe pred nl specs impl body)(fun rho w after=>structured_runs impl rho w body after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n(structured_vars specs(SWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
  exec_structured pred nl cert check wu cu du lu specs code config s(SWhile loc inv guard body)n log Q=(true,final) ->log_valid pred nl final ->
  structured_ready_safe pred nl specs impl(SWhile loc inv guard body)rho w /\
  forall after,structured_runs impl rho w(SWhile loc inv guard body)after ->program_post pred nl rho n after Q.
Proof.
  intros Interfaces Certificate Body Model Wf Bound Fin Bp Keep Run Valid.
  pose proof(lexical_base_interfaces Interfaces)as Base.
  pose proof Certificate as[Select Modified[po[Sub Scope]]ExitScope].
  pose proof Bp as Bparts; cbn[structured_vars]in Bparts; apply below_app in Bparts as[Bi Bparts]; apply below_app in Bparts as[Bg Bb].
  assert(body_keeps_log(fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K))as Log.
  { intros st next ll K KK v H; apply exec_structured_keeps_log; assumption. }
  cbn[exec_structured]in Run.
  assert(forall count reached,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard w count reached ->
    cutpoint pred nl rho inv guard reached /\
    (exists events,structured_effect_prefix pred nl specs impl rho guard body w count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->structured_ready_safe pred nl specs impl body rho reached)as Prefixes.
  { eapply(@source_structured_prefixes_from_syntax pred nl specs impl rho cert check loc(loop_keep_body(config loc s))
      (loop_keep_consume(config loc s))(loop_select(config loc s))
      (fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K)s w inv guard body n po log Q final).
    - exact(program_solver Base).
    - exact(program_policy Base).
    - exact(program_predicates Base).
    - exact Select.
    - exact(program_contracts Base).
    - exact(lexical_finite_calls Interfaces).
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
  assert(structured_calls_ready pred nl specs impl rho w(SWhile loc inv guard body))as Ready.
  { intros count reached Prefix value Eval NZ; exact(proj2(proj2(proj2(Prefixes count reached Prefix))value Eval NZ)). }
  split.
  - split; [|exact Ready]. intros count reached Prefix; split.
    + exact(proj1(proj2(proj1(Prefixes count reached Prefix)))).
    + intros value Eval NZ; exact(proj1(proj2(proj2(Prefixes count reached Prefix))value Eval NZ)).
  - destruct(@structured_loop_exit_outcome pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
      (loop_modified(config loc s))(loop_select(config loc s))
      (fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K)impl
      s w inv guard body n log Q final(program_solver Base)(program_policy Base)Select Model Wf Bound Bi Bg Keep
      ltac:(intros count reached Prefix; exact(proj1(Prefixes count reached Prefix)))Run Valid)
      as[rho1[next[consumed[residual[A[Le[Residual[Wr[Br[Layout All]]]]]]]]]].
    intros after Actual; destruct(while_runs_has_prefix Actual)as[count[Prefix Guard]].
    apply(All count after Prefix Guard).
    destruct(ExitScope rho1 next consumed residual count after A Le Residual Wr Br Layout Prefix Guard(proj1(Prefixes count after Prefix)))
      as[po'[Sub'[Scope'[Cache Separate]]]].
    exact(@structured_exit_from_syntax pred nl specs impl rho rho1 check(loop_modified(config loc s))residual inv guard body w consumed count after loc po'
      (program_predicates Base)(program_contracts Base)(bounded_agreement Bp A)Ready Prefix Residual Sub' Scope' Cache Separate).
Qed.
