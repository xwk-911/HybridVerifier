From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame ProgramExec SourceCall HybridContracts HybridProgram
  Havoc HavocExit LoopAfter TracedLoopExit DeclarationCPS FiniteExecution LoopBodyInterface RecursiveLoopPrefixes StructuredProgram.
Import ListNotations.
Set Implicit Arguments.

(* These are resource obligations, NOT a claimed proof of an arbitrary
   analysis. They mention the actual exit world's memory/permissions, retained
   cache, and the footprint separating retained H from the produced invariant.
   They do not assume the correctness of exec or of the continuation. *)
Definition exit_resource_scope pred nl rho0 rho1 check selected residual invariant after :=
  forall pc,subperm pc(wperm after) ->hybrid_meaning pred nl rho0 after invariant pc ->
  exists po,models pred nl rho1(havoc_exit_base check selected residual)after /\
    havoc_heap_meaning selected pred rho1(h(freeze residual))(wmem after)po /\
    subperm po(wperm after) /\disjoint pc po.

Theorem loop_with_outcome pred nl rho cert check loc kb kc selected select run vars safe runs s w invariant guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->body_keeps_log run ->
  body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n vars ->below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
  (forall count reached,body_prefix runs rho guard w count reached ->
    seed_realizes pred nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached) ->
  exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  (forall count reached,body_prefix runs rho guard w count reached ->cutpoint pred nl rho invariant guard reached /\
    forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached) /\
  exists rho1 next consumed residual,
    agrees_below n rho rho1 /\n<=next /\symbolic_models pred rho1(freeze residual)(transfer w consumed) /\
    forall count after,body_prefix runs rho guard w count after ->cevaluates rho after guard 0 ->
      exit_resource_scope pred nl rho rho1 check selected residual invariant after ->program_post pred nl rho n after Q.
Proof.
  intros Solver Policy Select Keep Body Agree Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Seeds Run Valid.
  pose proof(@source_prefixes_with pred nl rho cert check loc kb kc selected select run vars safe runs s w invariant guard n log Q final
    Solver Policy Select Keep Body Agree Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Seeds Run Valid)as Prefixes.
  split; [exact Prefixes|].
  destruct(@loop_with_evidence pred nl rho cert check loc kb kc selected select run s w invariant guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)
    as[rb[lb[BodyAttempt[Vb[Recovery[Guard[rho1[next[consumed[residual[ll[lf[A[Le[Sub[Inv[Residual[Wr[Br[Exit[Vl Vf]]]]]]]]]]]]]]]]]]]]].
  exists rho1,next,consumed,residual; split; [exact A|]. split; [exact Le|]. split; [exact Residual|].
  intros count after Prefix FalseGuard Scope.
  destruct(proj1(Prefixes count after Prefix))as[FinAfter[Gafter[pc[Subc InvAfter]]]].
  destruct(Scope pc Subc InvAfter)as[po[Base[Shape[Subo D]]]].
  destruct(@exit_seed_realizes pred nl rho1 check selected residual next after po Wr Br Base Shape Subo)
    as[rho2[A2[Le2[Seed[Wseed[Bseed Heap]]]]]].
  assert(agrees_below n rho rho2)as A0 by(intros z H; rewrite A2 by lia; apply A,H).
  assert(hybrid_meaning pred nl rho2 after invariant pc)as I2.
  { apply(@hybrid_meaning_agree invariant pred nl rho rho2 after pc(bounded_agreement Bi A0)); exact InvAfter. }
  assert(cevaluates rho2 after guard 0)as G2.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg A0)|exact FalseGuard]. }
  unfold reconstruct_loop_exit in Exit; destruct(loop_exit_seed check selected residual next)as[seed last]; cbn in Le2,Seed,Wseed,Bseed,Heap.
  apply(@program_post_weaken pred nl rho rho2 n last after Q A0 ltac:(lia)).
  exact(@produce_exit_guarded_sound pred nl rho2 check seed after invariant guard last po pc ll Q lf
    Solver Seed Wseed Bseed(@below_mono n last _ ltac:(lia)Bi)(@below_mono n last _ ltac:(lia)Bg)
    Heap Subo I2 Subc D G2 Qkeep Exit Vf).
Qed.

(* The recursive while induction step. The body-soundness premise is exactly
   the induction hypothesis for the smaller syntax tree. The independent seed
   and exit obligations still have to be established by resource analysis. *)
Theorem checked_structured_while pred nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped(loop_select(config loc s)) ->functions_preserve_finiteness impl ->
  body_sound pred nl(fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K)
    (structured_vars specs body)(fun rho w=>structured_safe impl rho w body)(fun rho w after=>structured_runs impl rho w body after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n(structured_vars specs(SWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
  (forall count reached,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard w count reached ->
    seed_realizes pred nl rho n(fst(loop_seed(loop_keep_body(config loc s))(loop_modified(config loc s))s n))
      (snd(loop_seed(loop_keep_body(config loc s))(loop_modified(config loc s))s n))reached) ->
  exec_structured pred nl cert check wu cu du lu specs code config s(SWhile loc inv guard body)n log Q=(true,final) ->log_valid pred nl final ->
  structured_safe impl rho w(SWhile loc inv guard body) /\
  exists rho1 next consumed residual,agrees_below n rho rho1 /\n<=next /\symbolic_models pred rho1(freeze residual)(transfer w consumed) /\
    forall after,structured_runs impl rho w(SWhile loc inv guard body)after ->
      exit_resource_scope pred nl rho rho1 check(loop_modified(config loc s))residual inv after ->program_post pred nl rho n after Q.
Proof.
  intros Solver Policy Select Finite Body Model Wf Bound Fin Bp Keep Seeds Run Valid.
  cbn[structured_vars]in Bp; apply below_app in Bp as[Bi Bp]; apply below_app in Bp as[Bg Bb].
  assert(body_keeps_log(fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K))as Log.
  { intros st next ll K KK v H; apply exec_structured_keeps_log; assumption. }
  assert(body_agrees(structured_vars specs body)(fun rho w=>structured_safe impl rho w body)
    (fun rho w after=>structured_runs impl rho w body after))as Agree.
  { split.
    - intros r r' before A Safe; eapply structured_safe_agree; eassumption.
    - intros r r' before after A Actual; eapply structured_runs_agree; eassumption. }
  destruct(@loop_with_outcome pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
    (loop_modified(config loc s))(loop_select(config loc s))
    (fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K)
    (structured_vars specs body)(fun rho w=>structured_safe impl rho w body)(fun rho w after=>structured_runs impl rho w body after)
    s w inv guard n log Q final Solver Policy Select Log Body Agree
    ltac:(intros before after F Actual; exact(@structured_finite impl rho before body after Finite Actual F))Model Wf Bound Fin Bb Bi Bg Keep Seeds Run Valid)
    as[Prefixes[rho1[next[consumed[residual[A[Le[Residual All]]]]]]]].
  split.
  - intros count reached Prefix; destruct(Prefixes count reached Prefix)as[[F[G I]]Safe]; split; assumption.
  - exists rho1,next,consumed,residual; split; [exact A|]. split; [exact Le|]. split; [exact Residual|].
    intros after Actual Scope; destruct(while_runs_has_prefix Actual)as[count[Prefix Exit]].
    exact(All count after Prefix Exit Scope).
Qed.
