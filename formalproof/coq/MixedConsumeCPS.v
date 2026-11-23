From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS ConditionalEval PredicateConsume PredicatePrecision
  ResourceFilter ConsumeSplit ConsumeFrame ConditionalConsume Consolidate QuantifiedAssertions QuantifiedSupport ProductionBinders
  MixedAssertions MixedMatching MixedContractKinds.
Import ListNotations.
Set Implicit Arguments.

(* The mode and residual heaps are threaded through the entire formal
   consumption. Nested NL records a pending boundary effect; it does not make
   a later conjunct optimistic before the whole assertion has been consumed.
   Arguments here have already been resolved: f? belongs to expression eval. *)
Definition mixed_finish_nl keep out := ConsumeAnswer(with_mode(eval_state out)true)(filter keep(remaining_h out))[](consume_log out).
Definition mixed_pending_cont := bool -> consume_cont.
Definition mixed_pending_keeps (K:mixed_pending_cont) := forall pending,consume_cont_keeps(K pending).
Fixpoint consume_mixed_pending pred cert check s hs os f pending log(K:mixed_pending_cont) := match f with
  | MCFormal body => consume_control pred cert check s hs os body log(K pending)
  | MCNL atom body => consume_control pred cert check s hs os body log(K true)
  | MCSequence a b => consume_mixed_pending pred cert check s hs os a pending log(fun seen out =>
      consume_mixed_pending pred cert check(eval_state out)(remaining_h out)(remaining_opt out)b seen(consume_log out)K)
  | MCConditional t a b => BranchCPS.branch check s(truthy t)
      (fun st ll=>consume_mixed_pending pred cert check st hs os a pending ll K)
      (fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K)log end.
Definition consume_mixed_control pred cert check keep s hs os f log(K:consume_cont) :=
  consume_mixed_pending pred cert check s hs os f false log(fun seen out =>
    K(if seen then mixed_finish_nl keep out else out)).
Theorem consume_mixed_pending_keeps f : forall pred cert check s hs os pending log K,
  mixed_pending_keeps K ->forall v,In v log ->In v(snd(consume_mixed_pending pred cert check s hs os f pending log K)).
Proof.
  induction f as[f|atom f|a IHa b IHb|t a IHa b IHb]; intros pred cert check s hs os pending log K Keep v H; cbn.
  - apply consume_control_keeps; [apply Keep|exact H].
  - apply consume_control_keeps; [apply Keep|exact H].
  - apply IHa; [|exact H]. intros seen out vc Member; apply IHb; assumption.
  - apply branch_keeps_log; try exact H; intros st ll vc Member; [apply IHa|apply IHb]; assumption.
Qed.
Theorem consume_mixed_control_keeps f : forall pred cert check keep s hs os log K,
  consume_cont_keeps K ->forall v,In v log ->In v(snd(consume_mixed_control pred cert check keep s hs os f log K)).
Proof.
  intros pred cert check keep s hs os log K Keep; apply consume_mixed_pending_keeps.
  intros seen out v Member; destruct seen; apply Keep,Member.
Qed.
Lemma mixed_finish_nl_resources pred rho keep hs os m owned : resources_hold pred rho hs os m owned ->
  resources_hold pred rho(filter keep hs)[]m owned.
Proof.
  intros[[p[Sub Heap]]Opt]; split; [|constructor].
  destruct(@filter_heap_subperm pred rho keep hs m p Heap)as[q[Sq Hq]].
  exists q; split; [intros a H; apply Sub,Sq,H|exact Hq].
Qed.
Lemma mixed_finish_nl_wf keep out : heap_wf(freeze(finish_consume(mixed_finish_nl keep out))).
Proof. split; [constructor|reflexivity]. Qed.
Definition mixed_pending_result pred nl rho w owned pc mode expected(K:mixed_pending_cont) :=
  exists seen,seen=expected /\control_result pred nl rho w owned pc mode(K seen).

Theorem consume_mixed_pending_hybrid_sound f : forall pred nl rho cert check s hs os w owned pc pending log K final,
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  isHybrid(freeze s)=true ->storage_only os ->resources_hold pred rho hs os(wmem w)owned ->
  mixed_control_meaning pred nl rho w f pc ->mixed_pending_keeps K ->
  consume_mixed_pending pred cert check s hs os f pending log K=(true,final) ->log_valid pred nl final ->
  mixed_pending_result pred nl rho w owned pc true(pending || mixed_active rho f)K.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs os w owned pc pending log K final Sound Cert Model Mode Only Resources Target Keep Run Valid;
    cbn in Run,Target.
  - exists pending; split; [cbn; symmetry; apply orb_false_r|]. eapply consume_control_hybrid_sound; try eassumption; apply Keep.
  - exists true; split; [cbn; symmetry; apply orb_true_r|]. destruct Target as[NL Formal]; eapply consume_control_hybrid_sound; try eassumption; apply Keep.
  - destruct Target as[pa[pb[D[J[Ta Tb]]]]].
    assert(mixed_pending_keeps(fun seen out=>consume_mixed_pending pred cert check(eval_state out)
      (remaining_h out)(remaining_opt out)b seen(consume_log out)K))as Ka.
    { intros seen out v H; apply consume_mixed_pending_keeps; auto. }
    destruct(IHa pred nl rho cert check s hs os w owned pa pending log _ final Sound Cert Model Mode Only Resources Ta Ka Run Valid)
      as[seen[Seen[first[midlog[Ma[Modea[Wfa[Ra[Runb Vb]]]]]]]]].
    destruct(IHb pred nl rho cert check(eval_state first)(remaining_h first)(remaining_opt first)w
      (subtract_perm owned pa)pb seen(consume_log first)K midlog Sound Cert Ma Modea(proj1 Wfa)Ra Tb Keep Runb Vb)
      as[done[Done[out[endlog[Mout[Modeout[Wfout[Rb[End Vend]]]]]]]]].
    exists done; split; [cbn; rewrite Done,Seen; symmetry; apply orb_assoc|]. eapply(@control_pack pred nl rho w owned pc true(K done)out endlog); try eassumption.
    eapply resources_remove_join; eauto.
  - destruct(Nat.eqb(denote rho t)0)eqn:Zero.
    + assert(~prop_meaning(truthy t)rho)as FalseGuard by(apply Nat.eqb_eq in Zero; cbn; tauto).
      destruct(@branch_false_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_mixed_pending pred cert check st hs os a pending ll K)
        (fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K)
        log final Sound Model FalseGuard Run Valid)as[before[after[R[V M]]]]. cbn[mixed_active]; try rewrite Zero; eapply IHb; eauto.
    + assert(prop_meaning(truthy t)rho)as TrueGuard by(apply Nat.eqb_neq in Zero; exact Zero).
      assert(preserves_log(fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K))as Fkeep.
      { intros st ll v H; apply consume_mixed_pending_keeps; auto. }
      destruct(@branch_true_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_mixed_pending pred cert check st hs os a pending ll K)
        (fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K)
        log final Sound Model TrueGuard Fkeep Run Valid)as[after[R[V M]]]. cbn[mixed_active]; try rewrite Zero; eapply IHa; eauto.
Qed.

(* Precise consumption chooses its actual separating footprint from the
   current ordinary heap. NL truth is independent of that footprint; no
   uniqueness premise is imposed on opaque predicates in this mode. *)
Theorem consume_mixed_pending_precise_sound f : forall pred nl rho cert check s hs w owned pending log K final,
  symcheck_sound check ->models pred nl rho s w ->isHybrid(freeze s)=false ->
  resources_hold pred rho hs[](wmem w)owned ->
  Forall(fun atom=>nl_holds nl rho atom w)(mixed_path_nl rho f) ->mixed_pending_keeps K ->
  consume_mixed_pending pred cert check s hs[]f pending log K=(true,final) ->log_valid pred nl final ->
  exists pc,subperm pc owned /\mixed_control_meaning pred nl rho w f pc /\
    mixed_pending_result pred nl rho w owned pc false(pending || mixed_active rho f)K.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs w owned pending log K final Sound Model Mode Resources NL Keep Run Valid;
    cbn in Run,NL |- *.
  - destruct(@consume_control_precise_sound body pred nl rho cert check s hs w owned log(K pending)final
      Sound Model Mode Resources(Keep pending)Run Valid)as[pc[Sub[Target Result]]].
    exists pc; split; [exact Sub|]. split; [exact Target|]. exists pending; split; [symmetry; apply orb_false_r|exact Result].
  - destruct(@consume_control_precise_sound body pred nl rho cert check s hs w owned log(K true)final
      Sound Model Mode Resources(Keep true)Run Valid)as[pc[Sub[Target Result]]].
    exists pc; split; [exact Sub|]. split; [split; [exact(Forall_inv NL)|exact Target]|]. exists true; split; [symmetry; apply orb_true_r|exact Result].
  - apply Forall_app in NL as[Na Nb].
    assert(mixed_pending_keeps(fun seen out=>consume_mixed_pending pred cert check(eval_state out)
      (remaining_h out)(remaining_opt out)b seen(consume_log out)K))as Ka.
    { intros seen out v H; apply consume_mixed_pending_keeps; auto. }
    destruct(IHa pred nl rho cert check s hs w owned pending log _ final Sound Model Mode Resources Na Ka Run Valid)
      as[pa[Suba[Ta[seen[Seen[first[midlog[Ma[Modea[Wfa[Ra[Runb Vb]]]]]]]]]]]].
    assert(remaining_opt first=[])as Oa by(apply(proj2 Wfa); exact Modea).
    rewrite Oa in Runb,Ra.
    destruct(IHb pred nl rho cert check(eval_state first)(remaining_h first)w(subtract_perm owned pa)seen
      (consume_log first)K midlog Sound Ma Modea Ra Nb Keep Runb Vb)
      as[pb[Subb[Tb[done[Done[out[endlog[Mout[Modeout[Wfout[Rb[End Vend]]]]]]]]]]]].
    exists(union_perm pa pb); split.
    + intros x[Ha|Hb]; [apply Suba,Ha|exact(proj1(Subb x Hb))].
    + split.
      * exists pa,pb; split; [intros x Ha Hb; exact(proj2(Subb x Hb)Ha)|]. split; [intro x; reflexivity|auto].
      * exists done; split; [cbn; rewrite Done,Seen; symmetry; apply orb_assoc|]. eapply(@control_pack pred nl rho w owned(union_perm pa pb)false(K done)out endlog); try eassumption.
        eapply(@resources_remove_join pred rho(remaining_h out)(remaining_opt out)(wmem w)owned pa pb(union_perm pa pb)); [intro x; reflexivity|exact Rb].
  - destruct(Nat.eqb(denote rho t)0)eqn:Zero.
    + assert(~prop_meaning(truthy t)rho)as FalseGuard by(apply Nat.eqb_eq in Zero; cbn; tauto).
      destruct(@branch_false_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_mixed_pending pred cert check st hs[]a pending ll K)
        (fun st ll=>consume_mixed_pending pred cert check st hs[]b pending ll K)
        log final Sound Model FalseGuard Run Valid)as[before[after[R[V M]]]]. cbn[mixed_active]; try rewrite Zero; eapply IHb; eauto.
    + assert(prop_meaning(truthy t)rho)as TrueGuard by(apply Nat.eqb_neq in Zero; exact Zero).
      assert(preserves_log(fun st ll=>consume_mixed_pending pred cert check st hs[]b pending ll K))as Fkeep.
      { intros st ll v H; apply consume_mixed_pending_keeps; auto. }
      destruct(@branch_true_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_mixed_pending pred cert check st hs[]a pending ll K)
        (fun st ll=>consume_mixed_pending pred cert check st hs[]b pending ll K)
        log final Sound Model TrueGuard Fkeep Run Valid)as[after[R[V M]]]. cbn[mixed_active]; try rewrite Zero; eapply IHa; eauto.
Qed.

Theorem consume_mixed_control_hybrid_sound f : forall pred nl rho cert check keep s hs os w owned pc log K final,
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->isHybrid(freeze s)=true ->
  storage_only os ->resources_hold pred rho hs os(wmem w)owned ->mixed_control_meaning pred nl rho w f pc ->
  consume_cont_keeps K ->consume_mixed_control pred cert check keep s hs os f log K=(true,final) ->
  log_valid pred nl final ->control_result pred nl rho w owned pc true K.
Proof.
  intros pred nl rho cert check keep s hs os w owned pc log K final Sound Cert Model Mode Only Resources Target Keep Run Valid.
  destruct(@consume_mixed_pending_hybrid_sound f pred nl rho cert check s hs os w owned pc false log
    (fun seen out=>K(if seen then mixed_finish_nl keep out else out))final Sound Cert Model Mode Only Resources Target
    ltac:(intros seen out v H; destruct seen; apply Keep,H)Run Valid)
    as[seen[Seen[out[lf[Mout[Modeout[Wfout[Frame[End Vf]]]]]]]]].
  destruct seen; [|eapply control_pack; eassumption].
  eapply(@control_pack pred nl rho w owned pc true K(mixed_finish_nl keep out)lf);
    [exact Mout|reflexivity|apply mixed_finish_nl_wf|eapply mixed_finish_nl_resources; exact Frame|exact End|exact Vf].
Qed.

Definition consume_mixed pred nl cert check keep loc s f plan log(Q:continuation) :=
  check_mixed_plan pred nl loc s f plan log(fun matched chosen logs=>
    let seed:=consolidate matched in
    consume_mixed_control pred cert check keep seed(h(freeze seed))(hopt(freeze seed))chosen logs
      (fun out=>Q(finish_consume out)(consume_log out))).
Theorem consume_mixed_keeps_log pred nl cert check keep loc s f plan log Q : preserves_log Q ->forall v,
  In v log ->In v(snd(consume_mixed pred nl cert check keep loc s f plan log Q)).
Proof.
  intro Keep; apply check_mixed_plan_keeps; intros chosen matched logs v H.
  apply consume_mixed_control_keeps; [intros out vc Member; apply Keep,Member|exact H].
Qed.
Theorem consume_mixed_hybrid_sound pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  isHybrid(freeze s)=true ->preserves_log Q ->
  consume_mixed pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc(wperm w) /\mixed_meaning pred nl rho[]w f pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    Q out local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Mode Keep Run Valid.
  set(K:=fun matched chosen logs=>let seed:=consolidate matched in
    consume_mixed_control pred cert check keep seed(h(freeze seed))(hopt(freeze seed))chosen logs
      (fun out=>Q(finish_consume out)(consume_log out)))in *.
  destruct(@check_mixed_plan_sound pred nl rho loc s f plan log K final w Model
    ltac:(intros chosen matched logs v H; apply consume_mixed_control_keeps; [intros out vc Member; apply Keep,Member|exact H])Run Valid)
    as[chosen[pc[matched[logs[Choice[Freeze[Sub[Target[Source[Next Vl]]]]]]]]]].
  assert(models pred nl rho(consolidate matched)w)as Mseed.
  { apply consolidate_sound; change(snapshot_models pred nl rho(freeze matched)w); rewrite Freeze; exact Model. }
  assert(resources_hold pred rho(h(freeze(consolidate matched)))(hopt(freeze(consolidate matched)))(wmem w)(wperm w))as Resources.
  { destruct Mseed as[H[O _]]; split; assumption. }
  destruct(@consume_mixed_control_hybrid_sound chosen pred nl rho cert check keep(consolidate matched)
    (h(freeze(consolidate matched)))(hopt(freeze(consolidate matched)))w(wperm w)pc logs
    (fun out=>Q(finish_consume out)(consume_log out))final Sound Policy Mseed
    ltac:(change(isHybrid(freeze matched)=true); rewrite Freeze; exact Mode)
    ltac:(change(storage_only(hopt(freeze matched))); rewrite Freeze; exact(proj1 Wf))Resources Target
    ltac:(intros out v H; apply Keep,H)Next Valid)
    as[answer[lf[Ma[ModeOut[Wout[Frame[End Vf]]]]]]].
  assert(log_valid pred nl(consume_log answer))as Vlogs.
  { eapply valid_sublog; [|exact Vf]. intros v H; pose proof(Keep(finish_consume answer)(consume_log answer)v H)as Kept.
    rewrite End in Kept; exact Kept. }
  exists pc,(finish_consume answer),(consume_log answer),lf; split; [exact Sub|]. split; [exact Source|]. split.
  - destruct Frame as[H O]; destruct Ma as[_[_[Env[Path NL]]]]; split; [exact H|]. split; [exact O|]. split; assumption.
  - split; [exact Wout|]. split; [exact End|]. split; assumption.
Qed.

(* Both entry modes, without requiring precise SL predicates in precise mode.
   The NL-wrapped boundary effect is applied once, after the selected whole
   formal assertion. There is no intermediate transfer of the eval snapshot. *)
Theorem consume_mixed_sound pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
  consume_mixed pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc(wperm w) /\mixed_meaning pred nl rho[]w f pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    Q out local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  destruct(isHybrid(freeze s))eqn:Mode.
  - eapply consume_mixed_hybrid_sound; eassumption.
  - set(K:=fun matched chosen logs=>let seed:=consolidate matched in
      consume_mixed_control pred cert check keep seed(h(freeze seed))(hopt(freeze seed))chosen logs
        (fun out=>Q(finish_consume out)(consume_log out)))in *.
    destruct(@check_mixed_plan_sound pred nl rho loc s f plan log K final w Model
      ltac:(intros chosen matched logs v H; apply consume_mixed_control_keeps; [intros out vc Member; apply Keep,Member|exact H])Run Valid)
      as[chosen[target[matched[logs[Choice[Freeze[Sub[Target[Source[Next Vl]]]]]]]]]].
    assert(models pred nl rho(consolidate matched)w)as Mseed.
    { apply consolidate_sound; change(snapshot_models pred nl rho(freeze matched)w); rewrite Freeze; exact Model. }
    assert(hopt(freeze(consolidate matched))=[])as Empty.
    { change(hopt(freeze matched)=[]); rewrite Freeze; apply(proj2 Wf),Mode. }
    assert(resources_hold pred rho(h(freeze(consolidate matched)))[](wmem w)(wperm w))as Resources.
    { destruct Mseed as[H[O _]]; split; [exact H|constructor]. }
    change(consume_mixed_pending pred cert check(consolidate matched)(h(freeze(consolidate matched)))
      (hopt(freeze(consolidate matched)))chosen false logs
      (fun seen out=>let answer:=if seen then mixed_finish_nl keep out else out in
         Q(finish_consume answer)(consume_log answer))=(true,final))in Next.
    rewrite Empty in Next.
    destruct(@consume_mixed_pending_precise_sound chosen pred nl rho cert check(consolidate matched)
      (h(freeze(consolidate matched)))w(wperm w)false logs
      (fun seen out=>let answer:=if seen then mixed_finish_nl keep out else out in
         Q(finish_consume answer)(consume_log answer))final Sound Mseed
      ltac:(change(isHybrid(freeze matched)=false); rewrite Freeze; exact Mode)Resources
      (proj2(proj1(mixed_control_decomposition chosen pred nl rho w target)Target))
      ltac:(intros seen out v H; destruct seen; apply Keep,H)Next Valid)
      as[pc[Subpc[Targetpc[seen[Seen[answer[lf[Ma[ModeOut[Wout[Frame[End Vf]]]]]]]]]]]].
    set(out:=if seen then mixed_finish_nl keep answer else answer)in *.
    change(Q(finish_consume out)(consume_log out)=(true,lf))in End.
    assert(models pred nl rho(eval_state out)w)as Mout by(unfold out; destruct seen; exact Ma).
    assert(heap_wf(freeze(finish_consume out)))as Wout'.
    { unfold out; destruct seen; [apply mixed_finish_nl_wf|exact Wout]. }
    assert(resources_hold pred rho(remaining_h out)(remaining_opt out)(wmem w)(subtract_perm(wperm w)pc))as Rout.
    { unfold out; destruct seen; [eapply mixed_finish_nl_resources; exact Frame|exact Frame]. }
    assert(log_valid pred nl(consume_log out))as Vlogs.
    { eapply valid_sublog; [|exact Vf]. intros v H; pose proof(Keep(finish_consume out)(consume_log out)v H)as Kept.
      rewrite End in Kept; exact Kept. }
    exists pc,(finish_consume out),(consume_log out),lf; split; [exact Subpc|]. split.
    + exact(@normalize_mixed_sound f pred nl rho[]plan chosen w pc Choice Targetpc).
    + split.
      * destruct Rout as[H O]; destruct Mout as[_[_[Env[Path NL]]]]; split; [exact H|]. split; [exact O|]. split; assumption.
      * split; [exact Wout'|]. split; [exact End|]. split; assumption.
Qed.

Lemma mixed_formal_control_unchanged pred cert check keep s hs os body log K :
  consume_mixed_control pred cert check keep s hs os(MCFormal body)log K=
  consume_control pred cert check s hs os body log K.
Proof. reflexivity. Qed.
Lemma mixed_top_nl_boundary_unchanged pred cert check keep s hs os atom body log K :
  consume_mixed_control pred cert check keep s hs os(MCNL atom body)log K=
  consume_control pred cert check s hs os body log(fun out=>K(mixed_finish_nl keep out)).
Proof. reflexivity. Qed.
