From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds EvalWellFormed
  MemoryFrame ProgramExec ConsumeBounds SourceCall HybridContracts HybridProgram WellFormedCPS LoopBackedge LoopControl Havoc HavocExit LoopAfter
  DeclarationCPS LoopBodyInterface RecursiveLoopPrefixes MixedAssertions MixedProduction MixedConsumeCPS MixedConsumeBounds MixedProgram MixedContractKinds MixedConsumeTagged MixedLoopRules MixedLoopPrefixes TracedLoopExit.
Import ListNotations.
Set Implicit Arguments.

Theorem mixed_consume_loop_entry_with_layout pred nl rho cert check keep select s w invariant guard n log Q final :
  symcheck_sound check -> policy_sound pred cert -> selector_scoped select ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hformula_vars invariant) -> below n (cexpr_vars guard) ->
  (forall next, preserves_log(Q next)) ->
  mixed_consume_loop_entry pred nl cert check keep select s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  (exists value, cevaluates rho w guard value) /\
  exists rho1 next pc kind out ll lf,
    agrees_below n rho rho1 /\ n<=next /\ subperm pc (wperm w) /\
    mixed_kind_meaning pred nl rho [] w invariant kind pc /\
    symbolic_models pred rho1 (freeze out) (transfer w pc) /\ heap_wf(freeze out) /\ bounded_state next out /\
    (kind=true ->mixed_private_residual keep out) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  set (K := fun answer=>consume_mixed pred nl cert check keep 0 (checks_only s (output_state answer)) invariant
    (select s [] (next_symbol answer)) (output_log answer) (Q(next_symbol answer))).
  assert (kont_keeps_log K) as KK.
  { intros out vc Member; apply consume_mixed_keeps_log; [apply Keep|exact Member]. }
  destruct (@ceval_sound_wf guard pred nl rho Executing check s w n log K final
    Sound Model Wf Bs Bg ltac:(discriminate) KK Run Valid)
    as [rho1 [answer [last [A [Le [Ba [Bt [Ma [Wa [Guard [Next Vf]]]]]]]]]]].
  assert (models pred nl rho1 (checks_only s (output_state answer)) w) as Original.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A)); exact Model. }
  assert (below(next_symbol answer)(plan_vars(select s [] (next_symbol answer)))) as Bplan.
  { apply Select; [exact (@below_mono n (next_symbol answer) _ Le Bs)|intros x H; contradiction]. }
  unfold K in Next; rewrite <-consume_mixed_tag_forgetting in Next.
  destruct (@consume_mixed_tagged_sound_bounded pred nl rho1 cert check keep 0 (checks_only s (output_state answer)) w invariant
    (select s [] (next_symbol answer)) (next_symbol answer) (output_log answer) (fun _=>Q(next_symbol answer)) last
    Sound Policy Original Wf (@below_mono n (next_symbol answer) _ Le Bs) (@below_mono n (next_symbol answer) _ Le Bi)
    Bplan ltac:(intro; apply Keep) Next Vf)
    as [pc [kind [out [ll [lf [Sub [Inv [Frame [Wo [Bo [Layout [End [Vl Vlf]]]]]]]]]]]]].
  split; [exists (denote rho1(output_value answer)); exact Guard|].
  assert (mixed_kind_meaning pred nl rho [] w invariant kind pc) as Inv0.
  { apply (@mixed_kind_meaning_agree invariant pred nl rho rho1 [] w kind pc (bounded_agreement Bi A)); exact Inv. }
  exists rho1,(next_symbol answer),pc,kind,out,ll,lf; tauto.
Qed.

Theorem mixed_loop_with_layout_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(hformula_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rho1 next pc kind out ll lf,agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w inv kind pc /\
    symbolic_models pred rho1(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state next out /\(kind=true ->mixed_private_residual kc out) /\
    mixed_reconstruct_loop_exit check selected out inv guard next ll Q=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Solver Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  unfold mixed_exec_loop_with in Run; destruct(loop_seed kb selected s n)as[seed ns].
  destruct(@loop_checks_sound pred nl rho s w loc guard
    (fun ll=>mixed_check_framed_with pred nl cert check kc select run seed inv guard ns ll)
    (fun ll=>mixed_source_loop_after pred nl cert check kc selected select s inv guard n ll Q)log final
    Model ltac:(intros ll v H; apply mixed_source_loop_after_keeps_log; assumption)Run Valid)
    as[rb[lb[la[Body[After[Vb[Va Rest]]]]]]].
  exact(proj2(@mixed_consume_loop_entry_with_layout pred nl rho cert check kc select s w inv guard n lb
    (fun next out ll=>mixed_reconstruct_loop_exit check selected out inv guard next ll Q)la Solver Policy Select Model Wf Bs Bi Bg
    ltac:(intros next out ll v H; apply mixed_reconstruct_loop_exit_keeps_log; assumption)After Va)).
Qed.

Theorem mixed_loop_exit_with_layout pred nl rho cert check loc kb kc selected select run runs s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->models pred nl rho s w ->
  heap_wf(freeze s) ->bounded_state n s ->below n(hformula_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  (forall count after,body_prefix runs rho guard w count after ->mixed_cutpoint pred nl rho inv guard after) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rho1 next pc kind residual,
    agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w inv kind pc /\
    symbolic_models pred rho1(freeze residual)(transfer w pc) /\heap_wf(freeze residual) /\bounded_state next residual /\
    (kind=true ->mixed_private_residual kc residual) /\
    forall count after,body_prefix runs rho guard w count after ->cevaluates rho after guard 0 ->
      mixed_exit_resource_scope pred nl rho rho1 check selected residual inv after ->program_post pred nl rho n after Q.
Proof.
  intros Solver Policy Select Model Wf Bound Bi Bg Qkeep Cutpoints Run Valid.
  destruct(@mixed_loop_with_layout_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)
    as[rho1[next[pc[kind[residual[ll[lf[A[Le[Sub[Inv[Residual[Wr[Br[Layout[Exit[Vl Vf]]]]]]]]]]]]]]]]].
  exists rho1,next,pc,kind,residual; split; [exact A|]. split; [exact Le|]. split; [exact Sub|]. split; [exact Inv|].
  split; [exact Residual|]. split; [exact Wr|]. split; [exact Br|]. split; [exact Layout|].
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
Lemma mixed_discarded_layout s : mixed_private_residual(fun _=>false)s ->h(freeze s)=[] /\hopt(freeze s)=[].
Proof. intros[Keep Opt]; split; [|exact Opt]. destruct(h(freeze s)); [reflexivity|inversion Keep; discriminate]. Qed.
