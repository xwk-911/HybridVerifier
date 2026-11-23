From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS PredicateConsume PredicatePrecision
  ResourceFilter ConsumeSplit ConsumeFrame ConditionalConsume Consolidate QuantifiedAssertions QuantifiedSupport
  ProductionBinders ProductionBounds WriteBounds ConsumeBounds MixedAssertions MixedMatching MixedContractKinds MixedConsumeCPS MixedConsumeBounds MixedConsumeTagged RetainedHeap RetainedMixedSoundness.
Import ListNotations.
Set Implicit Arguments.
Theorem consume_mixed_tagged_sound_retained pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  (forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind out ll lf,
    subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w f kind pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    (kind=true ->mixed_private_residual keep out) /\
    retained_resources(h(freeze out))(h(freeze s)) /\
    retained_resources(hopt(freeze out))(hopt(freeze s)) /\
    (kind=true ->retained_resources(h(freeze out))(filter keep(h(freeze s)))) /\
    Q kind out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  set(K:=fun matched chosen logs=>let seed:=consolidate matched in
    consume_mixed_pending pred cert check seed(h(freeze seed))(hopt(freeze seed))chosen false logs
      (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out)))in *.
  destruct(@check_mixed_plan_sound pred nl rho loc s f plan log K final w Model
    ltac:(intros chosen matched logs v H; apply consume_mixed_pending_keeps; [intros seen out vc Member; apply Keep,Member|exact H])Run Valid)
    as[chosen[target[matched[logs[Choice[Freeze[Sub[Target[Source[Next Vl]]]]]]]]]].
  assert(models pred nl rho(consolidate matched)w)as Mseed.
  { apply consolidate_sound; change(snapshot_models pred nl rho(freeze matched)w); rewrite Freeze; exact Model. }
  assert(resources_hold pred rho(h(freeze(consolidate matched)))(hopt(freeze(consolidate matched)))(wmem w)(wperm w))as Resources.
  { destruct Mseed as[H[O _]]; split; assumption. }
  assert(exists pc,subperm pc(wperm w) /\mixed_control_meaning pred nl rho w chosen pc /\
    retained_mixed_pending_result(h(freeze(consolidate matched)))(hopt(freeze(consolidate matched)))pred nl rho w(wperm w)pc(isHybrid(freeze s))(mixed_active rho chosen)
      (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out)))as Result.
  { destruct(isHybrid(freeze s))eqn:Mode.
    - exists target; split; [exact Sub|]. split; [exact Target|].
      eapply(@consume_mixed_pending_hybrid_retained chosen pred nl rho cert check(consolidate matched)
        (h(freeze(consolidate matched)))(hopt(freeze(consolidate matched)))w(wperm w)target false logs
        (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out))final);
        [exact Sound|exact Policy|exact Mseed| | |exact Resources|exact Target| |exact Next|exact Valid].
      + change(isHybrid(freeze matched)=true); rewrite Freeze; exact Mode.
      + change(storage_only(hopt(freeze matched))); rewrite Freeze; exact(proj1 Wf).
      + intros seen out v H; apply Keep,H.
    - assert(hopt(freeze(consolidate matched))=[])as Empty.
      { change(hopt(freeze matched)=[]); rewrite Freeze; apply(proj2 Wf),Mode. }
      change(consume_mixed_pending pred cert check(consolidate matched)(h(freeze(consolidate matched)))
        (hopt(freeze(consolidate matched)))chosen false logs
        (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out))=(true,final))in Next.
      rewrite Empty in Next,Resources; rewrite Empty.
      eapply(@consume_mixed_pending_precise_retained chosen pred nl rho cert check(consolidate matched)
        (h(freeze(consolidate matched)))w(wperm w)false logs
        (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out))final);
        [exact Sound|exact Mseed| |exact Resources| | |exact Next|exact Valid].
      + change(isHybrid(freeze matched)=false); rewrite Freeze; exact Mode.
      + exact(proj2(proj1(mixed_control_decomposition chosen pred nl rho w target)Target)).
      + intros seen out v H; apply Keep,H. }
  destruct Result as[pc[Subpc[Targetpc[seen[Seen[answer[lf[Ma[Modeout[Wo[Frame[Ret[CacheRet[End Vf]]]]]]]]]]]]]].
  assert(log_valid pred nl(consume_log answer))as Vlogs.
  { eapply valid_sublog; [|exact Vf]. intros v H; pose proof(Keep seen(finish_mixed keep seen answer)(consume_log answer)v H)as Kept.
    rewrite End in Kept; exact Kept. }
  change(retained_resources(remaining_h answer)(h(freeze matched)))in Ret; rewrite Freeze in Ret.
  change(retained_resources(remaining_opt answer)(hopt(freeze matched)))in CacheRet; rewrite Freeze in CacheRet.
  exists pc,seen,(finish_mixed keep seen answer),(consume_log answer),lf.
  split; [exact Subpc|]. split.
  - rewrite Seen; exact(@normalize_mixed_kind_sound f pred nl rho[]plan chosen w pc Choice Targetpc).
  - split.
    + destruct Frame as[H O]; destruct Ma as[_[_[Env[Path NL]]]]. destruct seen.
      * split.
        -- destruct H as[ph[Sh Hh]]; destruct(@filter_heap_subperm pred rho keep(remaining_h answer)(wmem w)ph Hh)as[q[Sq Hq]].
           exists q; split; [intros a Ha; apply Sh,Sq,Ha|exact Hq].
        -- split; [constructor|]. split; assumption.
      * split; [exact H|]. split; [exact O|]. split; assumption.
    + split; [destruct seen; [apply mixed_finish_nl_wf|exact Wo]|].
      split; [intro E; rewrite E; apply finish_mixed_private|]. split.
      * destruct seen; cbn; [eapply retained_trans; [apply retained_filter|exact Ret]|exact Ret].
      * split; [destruct seen; cbn; [constructor|exact CacheRet]|].
        split; [intro E; rewrite E; cbn; apply retained_filter_mono,Ret|].
        split; [exact End|]. split; assumption.
Qed.

Theorem consume_mixed_tagged_retained_bounded pred nl rho cert check keep loc s w f plan n log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  bounded_state n s ->below n(hformula_vars f) ->below n(plan_vars plan) ->(forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind out ll lf,
    subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w f kind pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state n out /\
    (kind=true ->mixed_private_residual keep out) /\
    retained_resources(h(freeze out))(h(freeze s)) /\
    retained_resources(hopt(freeze out))(hopt(freeze s)) /\
    (kind=true ->retained_resources(h(freeze out))(filter keep(h(freeze s)))) /\
    Q kind out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Bs Bf Bp Keep Run Valid.
  assert(consume_mixed_tagged pred nl cert check keep loc s f plan log Q=
    consume_mixed_tagged pred nl cert check keep loc s f plan log(fun kind=>bounded_continuation n(Q kind)))as Eq.
  { eapply consume_mixed_tagged_bounded_congruence; [exact Bs|exact Bf|exact Bp|].
    intros kind out l B; unfold bounded_continuation; apply state_boundb_spec in B; rewrite B; reflexivity. }
  rewrite Eq in Run.
  destruct(@consume_mixed_tagged_sound_retained pred nl rho cert check keep loc s w f plan log
    (fun kind=>bounded_continuation n(Q kind))final Sound Policy Model Wf
    ltac:(intro kind; apply bounded_continuation_keeps,Keep)Run Valid)
    as[pc[kind[out[ll[lf[Sub[Target[Frame[Wo[Private[Ret[CacheRet[Filtered[End[Vl Vf]]]]]]]]]]]]]]].
  unfold bounded_continuation in End; destruct(state_boundb n out)eqn:B; [|discriminate].
  apply state_boundb_spec in B; exists pc,kind,out,ll,lf; tauto.
Qed.

From HybridQCP Require Import ConditionalEval Expressions EvalWellFormed SourceCall LoopBackedge WellFormedCPS MixedLoopRules MixedLoopLayout.

Theorem mixed_consume_loop_entry_retained pred nl rho cert check keep select s w invariant guard n log Q final :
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
    (kind=true ->mixed_private_residual keep out) /\
    retained_resources(h(freeze out))(h(freeze s)) /\
    retained_resources(hopt(freeze out))(hopt(freeze s)) /\
    (kind=true ->retained_resources(h(freeze out))(filter keep(h(freeze s)))) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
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
  destruct (@consume_mixed_tagged_retained_bounded pred nl rho1 cert check keep 0 (checks_only s (output_state answer)) w invariant
    (select s [] (next_symbol answer)) (next_symbol answer) (output_log answer) (fun _=>Q(next_symbol answer)) last
    Sound Policy Original Wf (@below_mono n (next_symbol answer) _ Le Bs) (@below_mono n (next_symbol answer) _ Le Bi)
    Bplan ltac:(intro; apply Keep) Next Vf)
    as [pc [kind [out [ll [lf [Sub [Inv [Frame [Wo [Bo [Layout [Ret [CacheRet [Filtered [End [Vl Vlf]]]]]]]]]]]]]]]].
  split; [exists (denote rho1(output_value answer)); exact Guard|].
  assert (mixed_kind_meaning pred nl rho [] w invariant kind pc) as Inv0.
  { apply (@mixed_kind_meaning_agree invariant pred nl rho rho1 [] w kind pc (bounded_agreement Bi A)); exact Inv. }
  exists rho1,(next_symbol answer),pc,kind,out,ll,lf; tauto.
Qed.


From HybridQCP Require Import LoopControl Havoc.

Theorem mixed_loop_with_retained_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(hformula_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rho1 next pc kind out ll lf,agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w inv kind pc /\
    symbolic_models pred rho1(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state next out /\(kind=true ->mixed_private_residual kc out) /\
    retained_resources(h(freeze out))(h(freeze s)) /\
    retained_resources(hopt(freeze out))(hopt(freeze s)) /\
    (kind=true ->retained_resources(h(freeze out))(filter kc(h(freeze s)))) /\
    mixed_reconstruct_loop_exit check selected out inv guard next ll Q=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Solver Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  unfold mixed_exec_loop_with in Run; destruct(loop_seed kb selected s n)as[seed ns].
  destruct(@loop_checks_sound pred nl rho s w loc guard
    (fun ll=>mixed_check_framed_with pred nl cert check kc select run seed inv guard ns ll)
    (fun ll=>mixed_source_loop_after pred nl cert check kc selected select s inv guard n ll Q)log final
    Model ltac:(intros ll v H; apply mixed_source_loop_after_keeps_log; assumption)Run Valid)
    as[rb[lb[la[Body[After[Vb[Va Rest]]]]]]].
  exact(proj2(@mixed_consume_loop_entry_retained pred nl rho cert check kc select s w inv guard n lb
    (fun next out ll=>mixed_reconstruct_loop_exit check selected out inv guard next ll Q)la Solver Policy Select Model Wf Bs Bi Bg
    ltac:(intros next out ll v H; apply mixed_reconstruct_loop_exit_keeps_log; assumption)After Va)).
Qed.

