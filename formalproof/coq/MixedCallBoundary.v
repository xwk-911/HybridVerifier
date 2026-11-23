From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
  PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds
  WriteBounds ConsumeBounds MemoryFrame CallBoundary CallBounds ReturnCall FreshCall TemplateCall HybridContracts HybridCallBoundary
  MixedAssertions MixedMatching MixedContractKinds MixedProduction MixedConsumeCPS MixedConsumeBounds MixedConsumeTagged.
Import ListNotations.
Set Implicit Arguments.

Definition mixed_call_effect (kind:bool) before consumed protected after :=
  if kind then protected_call_effect before protected after else call_frame_effect before consumed after.
Definition mixed_retained_region (kind:bool) before consumed protected :=
  if kind then protected else subtract_perm(wperm before)consumed.
Definition mixed_return_disjoint kind before consumed protected returned :=
  disjoint returned(mixed_retained_region kind before consumed protected).
Lemma kept_heap_private hs pred rho before keep protected p :
  private_resources pred rho before keep protected ->Forall(fun r=>keep r=true)hs ->
  heap_meaning pred rho hs(wmem before)p ->subperm p protected.
Proof.
  intros Private; revert p; induction hs as[|r hs IH]; intros p Kept Heap; cbn in Heap.
  - intros a Own; exfalso; exact(Heap a Own).
  - inversion Kept as[|? ? Kr Khs]; subst. destruct Heap as[pr[ph[D[J[R H]]]]].
    intros a Own; apply J in Own as[Own|Own]; [exact(Private r pr Kr R a Own)|exact(IH ph Khs H a Own)].
Qed.
Definition framed_mixed_residual pred nl rho before kind pc protected residual po :=
  subperm po(subtract_perm(wperm before)pc) /\
  subperm po(mixed_retained_region kind before pc protected) /\
  heap_meaning pred rho(h(freeze residual))(wmem before)po /\
  forall after,mixed_call_effect kind before pc protected after ->
    models pred nl rho(call_post_boundary residual)after /\
    heap_meaning pred rho(h(freeze residual))(wmem after)po /\subperm po(wperm after).
Theorem consume_mixed_call_frame pred nl rho cert check keep loc s before pre plan n protected log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  private_resources pred rho before keep protected ->
  models pred nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
  below n(hformula_vars pre) ->below n(plan_vars plan) ->(forall kind,preserves_log(Q kind)) ->
  consume_mixed_tagged pred nl cert check keep loc s pre plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind residual po ll lf,
    subperm pc(wperm before) /\mixed_kind_meaning pred nl rho[]before pre kind pc /\
    framed_mixed_residual pred nl rho before kind pc protected residual po /\
    heap_wf(freeze residual) /\bounded_state n residual /\
    Q kind residual ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Private Model Wf Bs Bpre Bplan Keep Run Valid.
  destruct(@consume_mixed_tagged_sound_bounded pred nl rho cert check keep loc s before pre plan n log Q final
    Sound Policy Model Wf Bs Bpre Bplan Keep Run Valid)
    as[pc[kind[residual[ll[lf[Sub[Pre[Frame[Wr[Br[Retain[End[Vl Vf]]]]]]]]]]]]].
  pose proof Frame as[[po[Subo Heap]][Opt[Env Path]]].
  exists pc,kind,residual,po,ll,lf; split; [exact Sub|]. split; [exact Pre|]. split; [|tauto].
  split; [exact Subo|]. destruct kind.
  - destruct(Retain eq_refl)as[Kept Empty].
    assert(subperm po protected)as Protected by(eapply kept_heap_private; eassumption).
    split; [exact Protected|]. split; [exact Heap|]. intros after Effect.
    destruct(@protected_heap_after_call pred rho(h(freeze residual))before after protected po Local Effect Protected Heap)as[After Owned].
    split.
    + apply reattach_updated_nl; [|constructor]. split; [exists po; split; assumption|].
      split; [change(Forall(fun r=>holds_in(resource_meaning pred rho r)after)(hopt(freeze residual))); rewrite Empty; constructor|].
      split; [rewrite(protected_environment Effect); exact Env|exact Path].
    + split; assumption.
  - split; [exact Subo|]. split; [exact Heap|]. intros after Effect; split.
    + eapply call_post_boundary_sound; eauto.
    + split; [eapply assertion_after_call; [apply heap_local; exact Local|exact Effect|exact Subo|exact Heap]|].
      intros a Own; apply(call_frame_permission Effect),Subo,Own.
Qed.

(* The executable boundary uses the full mixed grammar. The kind is a proof
   witness supplied by consume, so an inactive NL alternative does not cause
   an extra heap clear. Existing NL is cleared before postcondition produce. *)
Definition mixed_contract_call pred nl cert check keep loc s pre plan post n log Q :=
  consume_mixed pred nl cert check keep loc s pre plan log
    (fun residual ll=>produce_mixed check(call_post_boundary residual)post n ll Q).
Lemma mixed_contract_call_keeps_log pred nl cert check keep loc s pre plan post n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(mixed_contract_call pred nl cert check keep loc s pre plan post n log Q)).
Proof. intros Keep; apply consume_mixed_keeps_log; intros residual ll; apply produce_mixed_keeps_log,Keep. Qed.
Theorem mixed_contract_call_sound pred nl rho cert check keep loc s before after pre plan post n protected log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  private_resources pred rho before keep protected ->
  models pred nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
  below n(hformula_vars pre) ->below n(plan_vars plan) ->below n(hformula_vars post) ->
  (forall pc kind,subperm pc(wperm before) ->mixed_kind_meaning pred nl rho[]before pre kind pc ->exists pp,
    mixed_call_effect kind before pc protected after /\mixed_meaning pred nl rho[]after post pp /\
    subperm pp(wperm after) /\mixed_return_disjoint kind before pc protected pp) ->
  (forall next,preserves_log(Q next)) ->
  mixed_contract_call pred nl cert check keep loc s pre plan post n log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out after /\
    heap_wf(freeze out) /\Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Private Model Wf Bs Bpre Bplan Bpost Contract Keep Run Valid.
  set(Tail:=fun _ :bool=>fun residual ll=>produce_mixed check(call_post_boundary residual)post n ll Q).
  assert(forall kind,preserves_log(Tail kind))as KT by(intros kind residual ll; apply produce_mixed_keeps_log,Keep).
  change(consume_mixed pred nl cert check keep loc s pre plan log(Tail false)=(true,final))in Run.
  rewrite <-consume_mixed_tag_forgetting in Run.
  destruct(@consume_mixed_call_frame pred nl rho cert check keep loc s before pre plan n protected log Tail final
    Sound Policy Local Private Model Wf Bs Bpre Bplan KT Run Valid)
    as[pc[kind[residual[po[ll[lf[Sub[Pre[[Subo[Region[Heap Frame]]][Wr[Br[PostRun[Vl Vf]]]]]]]]]]]]].
  destruct(Contract pc kind Sub Pre)as[pp[Effect[Post[Subp D]]]].
  destruct(Frame after Effect)as[Mr[Hr Sr]].
  assert(disjoint pp po)as Disjoint by(intros a Hp Ho; apply(D a Hp),Region,Ho).
  destruct(@produce_mixed_sound pred nl rho check(call_post_boundary residual)after post n po pp ll Q lf
    Sound Mr Wr(@empty_eta_bounded n residual Br)Bpost Hr Sr Post Subp Disjoint Keep PostRun Vf)
    as[rho'[next[out[pout[local_log[after_log[Agree[Le[Bound[M[Wo[Hout[Join[End[Vlocal Vafter]]]]]]]]]]]]]]].
  exists rho',next,out,local_log,after_log; tauto.
Qed.
Definition mixed_return_call pred nl cert check keep upd code before s event pre plan post n log Q :=
  mixed_contract_call pred nl cert check keep(call_location event)s pre plan post n log
    (fun next returned ll=>template_return_cps pred check upd code before event next returned ll Q).
Lemma mixed_return_call_keeps_log pred nl cert check keep upd code before s event pre plan post n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(mixed_return_call pred nl cert check keep upd code before s event pre plan post n log Q)).
Proof.
  intros Keep; apply mixed_contract_call_keeps_log; intros next returned ll; apply template_return_keeps_log,Keep.
Qed.
Theorem mixed_return_call_sound pred nl rho cert check keep upd code before s event pre plan post n protected
    impl w middle log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  call_updater_sound pred nl(interpreted_call impl)upd ->call_updater_scoped upd ->
  private_resources pred rho w keep protected ->
  models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->
  bounded_state n before ->bounded_state n s ->below n(hformula_vars pre) ->
  below n(plan_vars plan) ->below n(hformula_vars post) ->
  below n(terms_vars(call_arguments event)) ->below n(term_vars(call_destination event)) ->
  below n(term_vars(call_result event)) ->interpreted_call impl rho event w middle ->
  (forall pc kind,subperm pc(wperm w) ->mixed_kind_meaning pred nl rho[]w pre kind pc ->exists pp,
    mixed_call_effect kind w pc protected middle /\mixed_meaning pred nl rho[]middle post pp /\
    subperm pp(wperm middle) /\mixed_return_disjoint kind w pc protected pp) ->
  (forall next,preserves_log(Q next)) ->
  mixed_return_call pred nl cert check keep upd code before s event pre plan post n log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out w' ll lf,
    agrees_below n rho rho' /\n<=next /\
    concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))w' /\
    models pred nl rho' out w' /\heap_wf(freeze out) /\bounded_state next out /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Update Scope Private Before Model Wf Bb Bs Bpre Bplan Bpost Bargs Bd Bv Step Contract Keep Run Valid.
  destruct(@mixed_contract_call_sound pred nl rho cert check keep(call_location event)s w middle pre plan post n protected log
    (fun next returned ll=>template_return_cps pred check upd code before event next returned ll Q)final
    Sound Policy Local Private Model Wf Bs Bpre Bplan Bpost Contract
    ltac:(intros next returned ll; apply template_return_keeps_log,Keep)Run Valid)
    as[rho'[next[returned[ll[lf[Agree[Le[Br[Mr[Wr[RetRun[Vl Vf]]]]]]]]]]]].
  assert(models pred nl rho' before w)as Before'.
  { apply(@snapshot_agree pred nl rho rho'(freeze before)w(bounded_agreement Bb Agree)); exact Before. }
  assert(interpreted_call impl rho' event w middle)as Step'.
  { unfold interpreted_call in *.
    rewrite <-(@terms_agree rho rho'(call_arguments event)(bounded_agreement Bargs Agree)),
      (@term_below_agree n rho rho'(call_result event)Bv Agree); exact Step. }
  destruct(@template_return_sound pred nl rho' check upd code before event next returned w middle impl ll Q lf
    Sound Local Update Scope Before' Mr Step' Wr(@below_mono n next _ Le Bb)Br
    (@below_mono n next _ Le Bargs)(@below_mono n next _ Le Bd)(@below_mono n next _ Le Bv)
    Keep RetRun Vf)as[out[w'[lw[Write[M[W[B[End Vw]]]]]]]].
  rewrite(@term_below_agree n rho rho'(call_destination event)Bd Agree),
    (@term_below_agree n rho rho'(call_result event)Bv Agree)in Write.
  exists rho',next,out,w',lw,lf; tauto.
Qed.
