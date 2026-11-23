From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume ResourceFilter QuantifiedSupport ProductionBinders WriteBounds MemoryFrame ProgramExec SourceCall
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopEntry LoopPrefixes Havoc HavocExit LoopAfter
  LocalFrame HybridEffects HybridHavoc HybridLoopEffects SourceLoop FramedLoopPrefixes.
Import ListNotations.
Set Implicit Arguments.

Definition surviving_cache check selected s := hopt(freeze(havoc_exit_base check selected s)).

(* Only resources actually represented by the retained optimistic cache
   require value preservation. Unrepresented permissions are not caches. *)
Lemma traced_exit_base pred nl rho check selected s initial consumed after events :
  predicates_local pred -> symbolic_models pred rho(freeze s)(transfer initial consumed) ->
  traced_frame events initial after ->
  traced_heap_scope(fun _=>false)pred rho initial events(surviving_cache check selected s) ->
  models pred nl rho(havoc_exit_base check selected s)after.
Proof.
  intros Local [_ [Opt [Env Path]]] Frame Scope.
  split; [exists(fun _=>False); split; intros a F; contradiction|]. split.
  - apply Forall_forall; intros r Member.
    pose proof(Scope r Member)as Protected.
    apply filter_In in Member as[Member Kept].
    apply Forall_forall with(x:=r)in Opt; [|exact Member].
    destruct Opt as[p [Sub Resource]].
    assert(subperm p(wperm initial))as Sub0 by(intros a H; exact(proj1(Sub a H))).
    assert(forall p,resource_meaning pred rho r(wmem initial)p -> forall a,p a ->events_preserve events a)as Preserve.
    { destruct r; exact Protected. }
    destruct(@traced_unchanged_resource pred rho r initial after events p Local Frame Sub0 Preserve Resource)as[Sub' R']. exists p; split; assumption.
  - split.
    + unfold env_matches; rewrite(traced_environment Frame); exact Env.
    + split; [exact Path|constructor].
Qed.

Lemma exit_seed_realizes pred nl rho check selected s n after po :
  heap_wf(freeze s) -> bounded_state n s -> models pred nl rho(havoc_exit_base check selected s)after ->
  havoc_heap_meaning selected pred rho(h(freeze s))(wmem after)po -> subperm po(wperm after) ->
  exists rho',agrees_below n rho rho' /\ n<=snd(loop_exit_seed check selected s n) /\
    models pred nl rho'(fst(loop_exit_seed check selected s n))after /\
    heap_wf(freeze(fst(loop_exit_seed check selected s n))) /\
    bounded_state(snd(loop_exit_seed check selected s n))(fst(loop_exit_seed check selected s n)) /\
    heap_meaning pred rho'(h(freeze(fst(loop_exit_seed check selected s n))))(wmem after)po.
Proof.
  intros Wf Bound Base Shape Sub.
  pose proof(@havoc_exit_base_bounded check selected s n Bound)as Bbase.
  pose proof(@havoc_exit_base_wf check selected s Wf)as Wbase.
  destruct(@havoc_heap_realizes(h(freeze s))selected pred rho n(wmem after)po(bound_h Bound)Shape)as[rho'[Agree Heap]].
  pose proof(@havoc_heap_monotone(h(freeze s))selected n)as Le.
  pose proof(@havoc_heap_bounded(h(freeze s))selected n(bound_h Bound))as Bh.
  assert(models pred nl rho'(havoc_exit_base check selected s)after)as Base'.
  { apply(@snapshot_agree pred nl rho rho'(freeze(havoc_exit_base check selected s))after(bounded_agreement Bbase Agree)); exact Base. }
  unfold loop_exit_seed; destruct(havoc_heap selected(h(freeze s))n)as[hs next]; cbn in Heap,Le,Bh|-*.
  exists rho'; split; [exact Agree|]. split; [exact Le|]. split.
  - destruct Base' as[_ Rest]; split; [exists po; auto|exact Rest].
  - split; [exact Wbase|]. split; [|exact Heap]. apply with_heaps_bounded.
    + exact(@below_mono n next _ Le Bbase).
    + exact Bh.
    + exact(@below_mono n next _ Le(bound_hopt Bbase)).
Qed.

Theorem reconstruct_exit_from_effects pred nl rho check selected s invariant guard n initial consumed after events pc log Q final :
  predicates_local pred -> symcheck_sound check ->
  symbolic_models pred rho(freeze s)(transfer initial consumed) -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) ->
  traced_frame events initial after -> traced_storage events initial after ->
  traced_heap_scope selected pred rho initial events(h(freeze s)) ->
  traced_heap_scope(fun _=>false)pred rho initial events(surviving_cache check selected s) ->
  hybrid_meaning pred nl rho after invariant pc -> subperm pc(wperm after) ->
  (forall po,heap_meaning pred rho(h(freeze s))(wmem initial)po -> disjoint pc po) ->
  cevaluates rho after guard 0 -> (forall next,preserves_log(Q next)) ->
  reconstruct_loop_exit check selected s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  program_post pred nl rho n after Q.
Proof.
  intros Local Sound Symbolic Wf Bound Bi Bg Frame Storage Scope Cache Inv Subc Separate Guard Keep Run Valid.
  pose proof Symbolic as[[po[Sub Heap]]Rest].
  assert(subperm po(wperm initial))as Sub0 by(intros a H; exact(proj1(Sub a H))).
  destruct(@traced_havoc_heap(h(freeze s))selected pred rho initial after events po
    Local Frame Storage Sub0 Scope Heap)as[Sub' Shape].
  pose proof(@traced_exit_base pred nl rho check selected s initial consumed after events Local Symbolic Frame Cache)as Base.
  destruct(@exit_seed_realizes pred nl rho check selected s n after po Wf Bound Base Shape Sub')
    as[rho1[Agree[Le[Model[Wf1[Bound1 Heap1]]]]]].
  assert(hybrid_meaning pred nl rho1 after invariant pc)as Inv1.
  { apply(@hybrid_meaning_agree invariant pred nl rho rho1 after pc(bounded_agreement Bi Agree)); exact Inv. }
  assert(cevaluates rho1 after guard 0)as Guard1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
  unfold reconstruct_loop_exit in Run; destruct(loop_exit_seed check selected s n)as[base next]; cbn in Le,Model,Wf1,Bound1,Heap1.
  apply(@program_post_weaken pred nl rho rho1 n next after Q Agree Le).
  exact(@produce_exit_guarded_sound pred nl rho1 check base after invariant guard next po pc log Q final
    Sound Model Wf1 Bound1(@below_mono _ _ _ Le Bi)(@below_mono _ _ _ Le Bg)Heap1 Sub' Inv1 Subc
    (Separate po Heap)Guard1 Keep Run Valid).
Qed.

(* This is the remaining, explicit exit-frame obligation. It is not a
   soundness axiom: its components mention only footprints and actual
   memory events, and concrete examples discharge them below. *)
Definition exit_effect_scope pred nl rho0 rho1 check selected residual invariant initial after events :=
  traced_heap_scope selected pred rho1 initial events(h(freeze residual)) /\
  traced_heap_scope(fun _=>false)pred rho1 initial events(surviving_cache check selected residual) /\
  forall pc po,hybrid_meaning pred nl rho0 after invariant pc ->
    heap_meaning pred rho1(h(freeze residual))(wmem initial)po -> disjoint pc po.

Theorem source_loop_to_continuation pred nl impl rho cert check wu cu specs code loc kb kc selected select s initial
    invariant guard body n log Q final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s initial -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (forall next,preserves_log(Q next)) ->
  (forall count reached events,hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
    traced_heap_scope selected pred rho initial events(filter kb(h(freeze s)))) ->
  exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q=(true,final) ->
  log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  exists rho1 next consumed residual,
    agrees_below n rho rho1 /\ n<=next /\
    symbolic_models pred rho1(freeze residual)(transfer initial consumed) /\
    forall count after events,
      hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
      cevaluates rho after guard 0 ->
      exit_effect_scope pred nl rho rho1 check selected residual invariant initial after events ->
      program_post pred nl rho n after Q.
Proof.
  intros Interfaces Select Model Wf Bound Bi Bg Bb Keep Scope Run Valid.
  destruct(@source_loop_prefix_sound pred nl impl rho cert check wu cu specs code loc kb kc selected select s initial
    invariant guard body n log Q final Interfaces Select Model Wf Bound Bi Bg Bb Keep Scope Run Valid)as[Safe Prefixes].
  split; [exact Safe|].
  destruct(@exec_source_loop_evidence pred nl impl rho cert check wu cu specs code loc kb kc selected select s initial
    invariant guard body n log Q final Interfaces Select Model Wf Bound Bi Bg Keep Run Valid)
    as[rb[lb[Body[Vb[Recovery[G[rho1[next[consumed[residual[ll[lf[Agree[Le[Sub[Inv[Residual[Wr[Br[Exit[Vl Vf]]]]]]]]]]]]]]]]]]]]].
  exists rho1,next,consumed,residual; split; [exact Agree|]. split; [exact Le|]. split; [exact Residual|].
  intros count after events Effects FalseGuard[ScopeH[ScopeOpt Separate]].
  destruct(Prefixes count after(hybrid_effect_prefix_is_actual Effects))as[[pc[Subc InvAfter]]Eff].
  destruct(hybrid_prefix_preserves Effects)as[Frame Storage].
  assert(hybrid_meaning pred nl rho1 after invariant pc)as Inv1.
  { apply(@hybrid_meaning_agree invariant pred nl rho rho1 after pc(bounded_agreement Bi Agree)); exact InvAfter. }
  assert(cevaluates rho1 after guard 0)as Guard1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact FalseGuard]. }
  apply(@program_post_weaken pred nl rho rho1 n next after Q Agree Le).
  eapply(@reconstruct_exit_from_effects pred nl rho1 check selected residual invariant guard next initial consumed
    after events pc ll Q lf(program_predicates Interfaces)(program_solver Interfaces)Residual Wr Br
    (@below_mono _ _ _ Le Bi)(@below_mono _ _ _ Le Bg)Frame Storage ScopeH ScopeOpt Inv1 Subc).
  - intros po Heap; exact(Separate pc po InvAfter Heap).
  - exact Guard1.
  - exact Keep.
  - exact Exit.
  - exact Vf.
Qed.
