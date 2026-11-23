From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS PredicateConsume PredicatePrecision
  ResourceFilter ConsumeSplit ConsumeFrame ConditionalConsume Consolidate QuantifiedAssertions QuantifiedSupport
  ProductionBinders ProductionBounds WriteBounds ConsumeBounds MixedAssertions MixedMatching MixedContractKinds MixedConsumeCPS MixedConsumeBounds.
Import ListNotations.
Set Implicit Arguments.
Definition finish_mixed keep (seen:bool) out := finish_consume(if seen then mixed_finish_nl keep out else out).
Definition mixed_private_residual keep s := Forall(fun r=>keep r=true)(h(freeze s)) /\hopt(freeze s)=[].
Lemma finish_mixed_private keep out : mixed_private_residual keep(finish_mixed keep true out).
Proof.
  split; [|reflexivity]. apply Forall_forall; intros r H; apply filter_In in H; exact(proj2 H).
Qed.
Definition consume_mixed_tagged pred nl cert check keep loc s f plan log(Q:bool->continuation) :=
  check_mixed_plan pred nl loc s f plan log(fun matched chosen logs=>let seed:=consolidate matched in
    consume_mixed_pending pred cert check seed(h(freeze seed))(hopt(freeze seed))chosen false logs
      (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out))).
Lemma consume_control_pointwise f : forall pred cert check s hs os log K K',
  (forall out,K out=K' out) ->consume_control pred cert check s hs os f log K=consume_control pred cert check s hs os f log K'.
Proof.
  induction f as[body|a IHa b IHb|t a IHa b IHb]; intros pred cert check s hs os log K K' Equal; cbn.
  - destruct(consume_split pred cert check s hs os body log); [apply Equal|reflexivity].
  - apply IHa; intro out; apply IHb,Equal.
  - apply branch_pointwise; intro l; [apply IHa|apply IHb]; exact Equal.
Qed.
Lemma consume_mixed_pending_pointwise f : forall pred cert check s hs os pending log K K',
  (forall seen out,K seen out=K' seen out) ->
  consume_mixed_pending pred cert check s hs os f pending log K=consume_mixed_pending pred cert check s hs os f pending log K'.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb]; intros pred cert check s hs os pending log K K' Equal; cbn.
  - apply consume_control_pointwise,Equal.
  - apply consume_control_pointwise,Equal.
  - apply IHa; intros seen out; apply IHb,Equal.
  - apply branch_pointwise; intro l; [apply IHa|apply IHb]; exact Equal.
Qed.
Lemma consume_mixed_tag_forgetting pred nl cert check keep loc s f plan log Q :
  consume_mixed_tagged pred nl cert check keep loc s f plan log(fun _=>Q)=
  consume_mixed pred nl cert check keep loc s f plan log Q.
Proof.
  unfold consume_mixed_tagged,consume_mixed,consume_mixed_control,finish_mixed.
  unfold check_mixed_plan; cbn[addcheck]; destruct(normalize_mixed[]f plan); [|reflexivity].
  apply consume_mixed_pending_pointwise; intros seen out; destruct seen; reflexivity.
Qed.
Lemma consume_mixed_tagged_keeps pred nl cert check keep loc s f plan log Q :
  (forall kind,preserves_log(Q kind)) ->forall v,In v log ->
  In v(snd(consume_mixed_tagged pred nl cert check keep loc s f plan log Q)).
Proof.
  intros Keep; apply check_mixed_plan_keeps; intros chosen matched logs v H.
  apply consume_mixed_pending_keeps; [intros seen out vc Member; apply Keep,Member|exact H].
Qed.
Theorem consume_mixed_tagged_sound pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  (forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind out ll lf,
    subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w f kind pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    (kind=true ->mixed_private_residual keep out) /\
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
    mixed_pending_result pred nl rho w(wperm w)pc(isHybrid(freeze s))(mixed_active rho chosen)
      (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out)))as Result.
  { destruct(isHybrid(freeze s))eqn:Mode.
    - exists target; split; [exact Sub|]. split; [exact Target|].
      eapply(@consume_mixed_pending_hybrid_sound chosen pred nl rho cert check(consolidate matched)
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
      rewrite Empty in Next,Resources.
      eapply(@consume_mixed_pending_precise_sound chosen pred nl rho cert check(consolidate matched)
        (h(freeze(consolidate matched)))w(wperm w)false logs
        (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out))final);
        [exact Sound|exact Mseed| |exact Resources| | |exact Next|exact Valid].
      + change(isHybrid(freeze matched)=false); rewrite Freeze; exact Mode.
      + exact(proj2(proj1(mixed_control_decomposition chosen pred nl rho w target)Target)).
      + intros seen out v H; apply Keep,H. }
  destruct Result as[pc[Subpc[Targetpc[seen[Seen[answer[lf[Ma[Modeout[Wo[Frame[End Vf]]]]]]]]]]]].
  assert(log_valid pred nl(consume_log answer))as Vlogs.
  { eapply valid_sublog; [|exact Vf]. intros v H; pose proof(Keep seen(finish_mixed keep seen answer)(consume_log answer)v H)as Kept.
    rewrite End in Kept; exact Kept. }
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
      split; [intro E; rewrite E; apply finish_mixed_private|]. split; [exact End|]. split; assumption.
Qed.
Theorem consume_mixed_tagged_bounded_congruence pred nl cert check keep loc s f plan log Q Q' n :
  bounded_state n s ->below n(hformula_vars f) ->below n(plan_vars plan) ->
  (forall kind out l,bounded_state n out ->Q kind out l=Q' kind out l) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=consume_mixed_tagged pred nl cert check keep loc s f plan log Q'.
Proof.
  intros Bs Bf Bp Equal; unfold consume_mixed_tagged,check_mixed_plan; cbn[addcheck].
  destruct(normalize_mixed[]f plan)as[chosen|]eqn:Choice; [|reflexivity].
  apply(@consume_mixed_pending_bounded_congruence chosen n).
  - apply consolidate_bounded; exact Bs.
  - apply bound_h,consolidate_bounded; exact Bs.
  - apply bound_hopt,consolidate_bounded; exact Bs.
  - exact(@normalize_mixed_bounded f[]plan chosen n ltac:(intros x H; contradiction)Bf Bp Choice).
  - intros seen out B; apply Equal,finish_consume_bounded; destruct seen; [apply mixed_finish_nl_bounded|]; exact B.
Qed.
Theorem consume_mixed_tagged_sound_bounded pred nl rho cert check keep loc s w f plan n log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  bounded_state n s ->below n(hformula_vars f) ->below n(plan_vars plan) ->(forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind out ll lf,
    subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w f kind pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state n out /\
    (kind=true ->mixed_private_residual keep out) /\
    Q kind out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Bs Bf Bp Keep Run Valid.
  assert(consume_mixed_tagged pred nl cert check keep loc s f plan log Q=
    consume_mixed_tagged pred nl cert check keep loc s f plan log(fun kind=>bounded_continuation n(Q kind)))as Eq.
  { eapply consume_mixed_tagged_bounded_congruence; [exact Bs|exact Bf|exact Bp|].
    intros kind out l B; unfold bounded_continuation; apply state_boundb_spec in B; rewrite B; reflexivity. }
  rewrite Eq in Run.
  destruct(@consume_mixed_tagged_sound pred nl rho cert check keep loc s w f plan log
    (fun kind=>bounded_continuation n(Q kind))final Sound Policy Model Wf
    ltac:(intro kind; apply bounded_continuation_keeps,Keep)Run Valid)
    as[pc[kind[out[ll[lf[Sub[Target[Frame[Wo[Private[End[Vl Vf]]]]]]]]]]]].
  unfold bounded_continuation in End; destruct(state_boundb n out)eqn:B; [|discriminate].
  apply state_boundb_spec in B; exists pc,kind,out,ll,lf; tauto.
Qed.
