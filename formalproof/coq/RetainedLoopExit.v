From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds EvalWellFormed
  MemoryFrame ProgramExec ConsumeBounds SourceCall HybridContracts HybridProgram WellFormedCPS LoopBackedge LoopControl Havoc HavocExit LoopAfter
  DeclarationCPS LoopBodyInterface RecursiveLoopPrefixes MixedAssertions MixedProduction MixedConsumeCPS MixedConsumeBounds MixedProgram MixedContractKinds MixedConsumeTagged MixedLoopRules MixedLoopPrefixes TracedLoopExit RetainedHeap RetainedTaggedSoundness.
Import ListNotations.
Set Implicit Arguments.

Theorem mixed_loop_exit_with_retention pred nl rho cert check loc kb kc selected select run runs s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->models pred nl rho s w ->
  heap_wf(freeze s) ->bounded_state n s ->below n(hformula_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  (forall count after,body_prefix runs rho guard w count after ->mixed_cutpoint pred nl rho inv guard after) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rho1 next pc kind residual,
    agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w inv kind pc /\
    symbolic_models pred rho1(freeze residual)(transfer w pc) /\heap_wf(freeze residual) /\bounded_state next residual /\
    (kind=true ->mixed_private_residual kc residual) /\
    retained_resources(h(freeze residual))(h(freeze s)) /\
    retained_resources(hopt(freeze residual))(hopt(freeze s)) /\
    (kind=true ->retained_resources(h(freeze residual))(filter kc(h(freeze s)))) /\
    forall count after,body_prefix runs rho guard w count after ->cevaluates rho after guard 0 ->
      mixed_exit_resource_scope pred nl rho rho1 check selected residual inv after ->program_post pred nl rho n after Q.
Proof.
  intros Solver Policy Select Model Wf Bound Bi Bg Qkeep Cutpoints Run Valid.
  destruct(@mixed_loop_with_retained_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)
    as[rho1[next[pc[kind[residual[ll[lf[A[Le[Sub[Inv[Residual[Wr[Br[Layout[Ret[CacheRet[Filtered[Exit[Vl Vf]]]]]]]]]]]]]]]]]]]].
  exists rho1,next,pc,kind,residual; split; [exact A|]. split; [exact Le|]. split; [exact Sub|]. split; [exact Inv|].
  split; [exact Residual|]. split; [exact Wr|]. split; [exact Br|]. split; [exact Layout|]. split; [exact Ret|]. split; [exact CacheRet|]. split; [exact Filtered|].
  intros count after Prefix FalseGuard Scope.
  destruct(Cutpoints count after Prefix)as[FinAfter[Gafter[pc'[Subc InvAfter]]]].
  destruct(Scope pc' Subc InvAfter)as[po[Base[Shape[Subo D]]]].
  destruct(@exit_seed_realizes pred nl rho1 check selected residual next after po Wr Br Base Shape Subo)
    as[rho2[A2[Le2[Seed[Wseed[Bseed Heap]]]]]].
  assert(agrees_below n rho rho2)as A0 by(intros z H; rewrite A2 by lia; apply A,H).
  assert(mixed_meaning pred nl rho2[]after inv pc')as I2.
  { apply(@mixed_meaning_agree inv pred nl rho rho2[]after pc'(bounded_agreement Bi A0)); exact InvAfter. }
  assert(cevaluates rho2 after guard 0)as G2.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg A0)|exact FalseGuard]. }
  unfold mixed_reconstruct_loop_exit in Exit; destruct(loop_exit_seed check selected residual next)as[seed last]; cbn in Le2,Seed,Wseed,Bseed,Heap.
  apply(@program_post_weaken pred nl rho rho2 n last after Q A0 ltac:(lia)).
  exact(@mixed_produce_exit_guarded_sound pred nl rho2 check seed after inv guard last po pc' ll Q lf
    Solver Seed Wseed Bseed(@below_mono n last _ ltac:(lia)Bi)(@below_mono n last _ ltac:(lia)Bg)
    Heap Subo I2 Subc D G2 Qkeep Exit Vf).
Qed.
