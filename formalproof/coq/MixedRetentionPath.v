From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval PredicateConsume
  ConsumeSplit ConsumeFrame ConditionalConsume RetainedHeap ConsumeRetention ControlRetention Consolidate QuantifiedAssertions MixedAssertions MixedMatching MixedContractKinds MixedConsumeCPS MixedConsumeTagged.
Import ListNotations.
Set Implicit Arguments.

Theorem consume_mixed_pending_retained_path f : forall pred nl rho cert check s hs os w pending log K final,
  symcheck_sound check ->models pred nl rho s w ->mixed_pending_keeps K ->
  consume_mixed_pending pred cert check s hs os f pending log K=(true,final) ->log_valid pred nl final ->
  exists seen out last,seen=(pending || mixed_active rho f) /\retained_resources(remaining_h out)hs /\
    models pred nl rho(eval_state out)w /\K seen out=(true,last) /\log_valid pred nl last.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs os w pending log K final Sound Model Keep Run Valid; cbn in Run.
  - destruct(@consume_control_retained_path body pred nl rho cert check s hs os w log(K pending)final
      Sound Model(Keep pending)Run Valid)as[out[last[R[M[End V]]]]].
    exists pending,out,last; split; [cbn; symmetry; apply orb_false_r|auto].
  - destruct(@consume_control_retained_path body pred nl rho cert check s hs os w log(K true)final
      Sound Model(Keep true)Run Valid)as[out[last[R[M[End V]]]]].
    exists true,out,last; split; [cbn; symmetry; apply orb_true_r|auto].
  - assert(mixed_pending_keeps(fun seen out=>consume_mixed_pending pred cert check(eval_state out)
      (remaining_h out)(remaining_opt out)b seen(consume_log out)K))as Ka.
    { intros seen out v H; apply consume_mixed_pending_keeps; assumption. }
    destruct(IHa pred nl rho cert check s hs os w pending log _ final Sound Model Ka Run Valid)
      as[seen[first[mid[Seen[Ra[Ma[Next Vm]]]]]]].
    destruct(IHb pred nl rho cert check(eval_state first)(remaining_h first)(remaining_opt first)w seen(consume_log first)K mid
      Sound Ma Keep Next Vm)as[done[out[last[Done[Rb[Mb[End Vlast]]]]]]].
    exists done,out,last; split; [cbn; rewrite Done,Seen; symmetry; apply orb_assoc|].
    split; [eapply retained_trans; eassumption|auto].
  - destruct(Nat.eqb(denote rho t)0)eqn:Zero.
    + assert(~prop_meaning(truthy t)rho)as FalseGuard by(apply Nat.eqb_eq in Zero; cbn; tauto).
      destruct(@branch_false_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_mixed_pending pred cert check st hs os a pending ll K)
        (fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K)log final Sound Model FalseGuard Run Valid)
        as[before[after[R[V M]]]]. cbn[mixed_active]; rewrite Zero; eapply IHb; eassumption.
    + assert(prop_meaning(truthy t)rho)as TrueGuard by(apply Nat.eqb_neq in Zero; exact Zero).
      assert(preserves_log(fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K))as Fkeep.
      { intros st ll v H; apply consume_mixed_pending_keeps; assumption. }
      destruct(@branch_true_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_mixed_pending pred cert check st hs os a pending ll K)
        (fun st ll=>consume_mixed_pending pred cert check st hs os b pending ll K)log final Sound Model TrueGuard Fkeep Run Valid)
        as[after[R[V M]]]. cbn[mixed_active]; rewrite Zero; eapply IHa; eassumption.
Qed.

Theorem consume_mixed_tagged_retained_path pred nl rho cert check keep loc s w f plan log Q final :
  symcheck_sound check ->models pred nl rho s w ->(forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists kind out ll lf,retained_resources(h(freeze out))(h(freeze s)) /\
    (kind=true ->retained_resources(h(freeze out))(filter keep(h(freeze s)))) /\
    Q kind out ll=(true,lf) /\log_valid pred nl lf.
Proof.
  intros Sound Model Keep Run Valid.
  set(K:=fun matched chosen logs=>let seed:=consolidate matched in
    consume_mixed_pending pred cert check seed(h(freeze seed))(hopt(freeze seed))chosen false logs
      (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out)))in *.
  destruct(@check_mixed_plan_sound pred nl rho loc s f plan log K final w Model
    ltac:(intros chosen matched logs v H; apply consume_mixed_pending_keeps; [intros seen out vc Member; apply Keep,Member|exact H])Run Valid)
    as[chosen[target[matched[logs[Choice[Freeze[Sub[Target[Source[Next Vl]]]]]]]]]].
  assert(models pred nl rho(consolidate matched)w)as Mseed.
  { apply consolidate_sound; change(snapshot_models pred nl rho(freeze matched)w); rewrite Freeze; exact Model. }
  destruct(@consume_mixed_pending_retained_path chosen pred nl rho cert check(consolidate matched)
    (h(freeze(consolidate matched)))(hopt(freeze(consolidate matched)))w false logs
    (fun seen out=>Q seen(finish_mixed keep seen out)(consume_log out))final
    Sound Mseed ltac:(intros seen out v H; apply Keep,H)Next Valid)
    as[seen[answer[last[Seen[Ret[Ma[End Vlast]]]]]]].
  change(retained_resources(remaining_h answer)(h(freeze matched)))in Ret; rewrite Freeze in Ret.
  exists seen,(finish_mixed keep seen answer),(consume_log answer),last.
  split.
  - destruct seen; cbn; [eapply retained_trans; [apply retained_filter|exact Ret]|exact Ret].
  - split; [intro Eq; rewrite Eq; cbn; apply retained_filter_mono,Ret|auto].
Qed.
