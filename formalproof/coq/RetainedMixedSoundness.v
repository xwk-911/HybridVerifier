From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS ConditionalEval PredicateConsume PredicatePrecision
  ResourceFilter ConsumeSplit ConsumeFrame ConditionalConsume Consolidate QuantifiedAssertions QuantifiedSupport ProductionBinders
  MixedAssertions MixedMatching MixedContractKinds MixedConsumeCPS RetainedHeap RetainedControlSoundness.
Import ListNotations.
Set Implicit Arguments.

Definition retained_mixed_pending_result (hs os:list resource) pred nl rho w owned pc mode expected(K:mixed_pending_cont) :=
  exists seen,seen=expected /\retained_control_result hs os pred nl rho w owned pc mode(K seen).

Theorem consume_mixed_pending_hybrid_retained f : forall pred nl rho cert check s hs os w owned pc pending log K final,
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  isHybrid(freeze s)=true ->storage_only os ->resources_hold pred rho hs os(wmem w)owned ->
  mixed_control_meaning pred nl rho w f pc ->mixed_pending_keeps K ->
  consume_mixed_pending pred cert check s hs os f pending log K=(true,final) ->log_valid pred nl final ->
  retained_mixed_pending_result hs os pred nl rho w owned pc true(pending || mixed_active rho f)K.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs os w owned pc pending log K final Sound Cert Model Mode Only Resources Target Keep Run Valid;
    cbn in Run,Target.
  - exists pending; split; [cbn; symmetry; apply orb_false_r|]. eapply consume_control_hybrid_retained; try eassumption; apply Keep.
  - exists true; split; [cbn; symmetry; apply orb_true_r|]. destruct Target as[NL Formal]; eapply consume_control_hybrid_retained; try eassumption; apply Keep.
  - destruct Target as[pa[pb[D[J[Ta Tb]]]]].
    assert(mixed_pending_keeps(fun seen out=>consume_mixed_pending pred cert check(eval_state out)
      (remaining_h out)(remaining_opt out)b seen(consume_log out)K))as Ka.
    { intros seen out v H; apply consume_mixed_pending_keeps; auto. }
    destruct(IHa pred nl rho cert check s hs os w owned pa pending log _ final Sound Cert Model Mode Only Resources Ta Ka Run Valid)
      as[seen[Seen[first[midlog[Ma[Modea[Wfa[Ra[Reta[Cacha[Runb Vb]]]]]]]]]]].
    destruct(IHb pred nl rho cert check(eval_state first)(remaining_h first)(remaining_opt first)w
      (subtract_perm owned pa)pb seen(consume_log first)K midlog Sound Cert Ma Modea(proj1 Wfa)Ra Tb Keep Runb Vb)
      as[done[Done[out[endlog[Mout[Modeout[Wfout[Rb[Retb[Cachb[End Vend]]]]]]]]]]].
    exists done; split; [cbn; rewrite Done,Seen; symmetry; apply orb_assoc|]. eapply(@retained_control_pack hs os pred nl rho w owned pc true(K done)out endlog); try eassumption.
    + eapply resources_remove_join; eauto.
    + eapply retained_trans; eassumption.
    + eapply retained_trans; eassumption.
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
Theorem consume_mixed_pending_precise_retained f : forall pred nl rho cert check s hs w owned pending log K final,
  symcheck_sound check ->models pred nl rho s w ->isHybrid(freeze s)=false ->
  resources_hold pred rho hs[](wmem w)owned ->
  Forall(fun atom=>nl_holds nl rho atom w)(mixed_path_nl rho f) ->mixed_pending_keeps K ->
  consume_mixed_pending pred cert check s hs[]f pending log K=(true,final) ->log_valid pred nl final ->
  exists pc,subperm pc owned /\mixed_control_meaning pred nl rho w f pc /\
    retained_mixed_pending_result hs [] pred nl rho w owned pc false(pending || mixed_active rho f)K.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs w owned pending log K final Sound Model Mode Resources NL Keep Run Valid;
    cbn in Run,NL |- *.
  - destruct(@consume_control_precise_retained body pred nl rho cert check s hs w owned log(K pending)final
      Sound Model Mode Resources(Keep pending)Run Valid)as[pc[Sub[Target Result]]].
    exists pc; split; [exact Sub|]. split; [exact Target|]. exists pending; split; [symmetry; apply orb_false_r|exact Result].
  - destruct(@consume_control_precise_retained body pred nl rho cert check s hs w owned log(K true)final
      Sound Model Mode Resources(Keep true)Run Valid)as[pc[Sub[Target Result]]].
    exists pc; split; [exact Sub|]. split; [split; [exact(Forall_inv NL)|exact Target]|]. exists true; split; [symmetry; apply orb_true_r|exact Result].
  - apply Forall_app in NL as[Na Nb].
    assert(mixed_pending_keeps(fun seen out=>consume_mixed_pending pred cert check(eval_state out)
      (remaining_h out)(remaining_opt out)b seen(consume_log out)K))as Ka.
    { intros seen out v H; apply consume_mixed_pending_keeps; auto. }
    destruct(IHa pred nl rho cert check s hs w owned pending log _ final Sound Model Mode Resources Na Ka Run Valid)
      as[pa[Suba[Ta[seen[Seen[first[midlog[Ma[Modea[Wfa[Ra[Reta[Cacha[Runb Vb]]]]]]]]]]]]]].
    assert(remaining_opt first=[])as Oa by(apply(proj2 Wfa); exact Modea).
    rewrite Oa in Runb,Ra.
    destruct(IHb pred nl rho cert check(eval_state first)(remaining_h first)w(subtract_perm owned pa)seen
      (consume_log first)K midlog Sound Ma Modea Ra Nb Keep Runb Vb)
      as[pb[Subb[Tb[done[Done[out[endlog[Mout[Modeout[Wfout[Rb[Retb[Cachb[End Vend]]]]]]]]]]]]]].
    exists(union_perm pa pb); split.
    + intros x[Ha|Hb]; [apply Suba,Ha|exact(proj1(Subb x Hb))].
    + split.
      * exists pa,pb; split; [intros x Ha Hb; exact(proj2(Subb x Hb)Ha)|]. split; [intro x; reflexivity|auto].
      * exists done; split; [cbn; rewrite Done,Seen; symmetry; apply orb_assoc|]. eapply(@retained_control_pack hs [] pred nl rho w owned(union_perm pa pb)false(K done)out endlog); try eassumption.
        -- eapply(@resources_remove_join pred rho(remaining_h out)(remaining_opt out)(wmem w)owned pa pb(union_perm pa pb)); [intro x; reflexivity|exact Rb].
        -- eapply retained_trans; eassumption.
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

