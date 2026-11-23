From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
  PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds ConsumeBounds MemoryFrame CallBoundary CallBounds ReturnCall FreshCall TemplateCall
  HybridCallBoundary MixedAssertions MixedMatching MixedContractKinds MixedConsumeCPS MixedConsumeTagged MixedProduction
  MixedCallBoundary ObjectAllocation AllocationFacts.
Import ListNotations.
Set Implicit Arguments.

(* Fig. A9 adaptation: facts are computed using the frozen PRE-consumption
   state, then added AFTER consume and BEFORE Ensure is produced. *)
Definition mixed_fact_call pred nl cert check keep loc s pre plan post n facts log Q :=
  consume_mixed pred nl cert check keep loc s pre plan log
    (fun residual ll=>produce_mixed check(assume_facts(call_post_boundary residual)facts)post n ll Q).
Lemma mixed_fact_call_keeps pred nl cert check keep loc s pre plan post n facts log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(mixed_fact_call pred nl cert check keep loc s pre plan post n facts log Q)).
Proof. intros Keep; apply consume_mixed_keeps_log; intros residual ll; apply produce_mixed_keeps_log,Keep. Qed.
Theorem mixed_fact_call_sound pred nl rho cert check keep loc s before after pre plan post n protected facts log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  private_resources pred rho before keep protected ->
  models pred nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
  below n(hformula_vars pre) ->below n(plan_vars plan) ->below n(hformula_vars post) ->
  below n(flat_map prop_vars facts) ->Forall(fun P=>prop_meaning P rho)facts ->
  (forall pc kind,subperm pc(wperm before) ->mixed_kind_meaning pred nl rho[]before pre kind pc ->exists pp,
    mixed_call_effect kind before pc protected after /\mixed_meaning pred nl rho[]after post pp /\
    subperm pp(wperm after) /\mixed_return_disjoint kind before pc protected pp) ->
  (forall next,preserves_log(Q next)) ->
  mixed_fact_call pred nl cert check keep loc s pre plan post n facts log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out after /\
    heap_wf(freeze out) /\Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Private Model Wf Bs Bpre Bplan Bpost Bfacts Facts Contract Keep Run Valid.
  set(Tail:=fun _ :bool=>fun residual ll=>produce_mixed check(assume_facts(call_post_boundary residual)facts)post n ll Q).
  assert(forall kind,preserves_log(Tail kind))as KT by(intros kind residual ll; apply produce_mixed_keeps_log,Keep).
  change(consume_mixed pred nl cert check keep loc s pre plan log(Tail false)=(true,final))in Run.
  rewrite <-consume_mixed_tag_forgetting in Run.
  destruct(@consume_mixed_call_frame pred nl rho cert check keep loc s before pre plan n protected log Tail final
    Sound Policy Local Private Model Wf Bs Bpre Bplan KT Run Valid)
    as[pc[kind[residual[po[ll[lf[Sub[Pre[[Subo[Region[Heap Frame]]][Wr[Br[PostRun[Vl Vf]]]]]]]]]]]]].
  destruct(Contract pc kind Sub Pre)as[pp[Effect[Post[Subp D]]]].
  destruct(Frame after Effect)as[Mr[Hr Sr]].
  assert(disjoint pp po)as Disjoint by(intros a Hp Ho; apply(D a Hp),Region,Ho).
  pose proof(assume_facts_models Mr Facts)as Added.
  pose proof(assume_facts_heaps(call_post_boundary residual)facts)as[Hfacts _].
  assert(heap_meaning pred rho(h(freeze(assume_facts(call_post_boundary residual)facts)))(wmem after)po)as Hadded.
  { rewrite Hfacts; exact Hr. }
  destruct(@produce_mixed_sound pred nl rho check(assume_facts(call_post_boundary residual)facts)after post n po pp ll Q lf
    Sound Added(@assume_facts_wf (call_post_boundary residual) facts Wr)
    (@assume_facts_bounded n (call_post_boundary residual) facts (@empty_eta_bounded n residual Br) Bfacts)Bpost Hadded Sr Post Subp Disjoint Keep PostRun Vf)
    as[rho'[next[out[pout[local_log[after_log[Agree[Le[Bound[M[Wo[Hout[Join[End[Vlocal Vafter]]]]]]]]]]]]]]].
  exists rho',next,out,local_log,after_log; tauto.
Qed.

Lemma allocated_call_effect kind w pc protected types base : object_fresh w base(length types) ->
  subperm protected(wperm w) ->mixed_call_effect kind w pc protected(object_world w base types).
Proof.
  intros Fresh Sub; destruct kind; constructor.
  - apply allocation_preserves_owned; assumption.
  - intros a Own; left; apply Sub,Own.
  - reflexivity.
  - apply allocation_preserves_owned; [exact Fresh|intros a[Own _]; exact Own].
  - intros a[Own _]; left; exact Own.
  - reflexivity.
Qed.
Lemma allocated_return_disjoint kind w pc protected (types:list nat) base pp : object_fresh w base(length types) ->
  subperm protected(wperm w) ->subperm pp(slot_region base(length types)) ->
  mixed_return_disjoint kind w pc protected pp.
Proof.
  intros Fresh Private New; intros a P Old.
  apply(@fresh_region_disjoint w base(length types)Fresh a(New a P)).
  destruct kind; [apply Private,Old|exact(proj1 Old)].
Qed.
Definition mixed_allocation_call pred nl cert check keep loc s pre plan post n fresh (types:list nat) log Q :=
  mixed_fact_call pred nl cert check keep loc s pre plan post n
    (allocation_facts fresh(length types)(storage_regions(h(freeze s)++hopt(freeze s))))log Q.
Lemma storage_regions_bounded n hs : below n(flat_map resource_vars hs) ->
  below n(flat_map(fun r=>term_vars(region_base r))(storage_regions hs)).
Proof.
  induction hs as[|r hs IH]; cbn; intro Bound; [intros x H; contradiction|].
  apply below_app in Bound as[Br Bh]; destruct r as[[a T v]|id ts]; cbn in *; [|apply IH,Bh].
  apply below_app; split; [apply below_app in Br; tauto|apply IH,Bh].
Qed.
Theorem mixed_allocation_call_sound pred nl rho cert check keep loc s before after pre plan post n protected fresh types log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  private_resources pred rho before keep protected ->subperm protected(wperm before) ->
  models pred nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
  below n(hformula_vars pre) ->below n(plan_vars plan) ->below n(hformula_vars post) ->below n(term_vars fresh) ->
  concrete_allocate before types(denote rho fresh)after ->
  (exists pp,mixed_meaning pred nl rho[]after post pp /\subperm pp(slot_region(denote rho fresh)(length types))) ->
  (forall next,preserves_log(Q next)) ->
  mixed_allocation_call pred nl cert check keep loc s pre plan post n fresh types log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out after /\
    heap_wf(freeze out) /\Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Private Protected Model Wf Bs Bpre Bplan Bpost Bfresh Actual Post Keep Run Valid.
  inversion Actual as[w ts base Nonempty Fresh]; subst.
  assert(symbolic_models pred rho(freeze s)before)as Symbolic by(destruct Model as[H[O[G[P N]]]]; repeat split; assumption).
  eapply (@mixed_fact_call_sound pred nl rho cert check keep loc s before
    (object_world before (denote rho fresh) types) pre plan post n protected
    (allocation_facts fresh(length types)(storage_regions(h(freeze s)++hopt(freeze s)))) log Q final); try eassumption.
  - apply allocation_facts_bounded; [exact Bfresh|apply storage_regions_bounded].
    rewrite flat_map_app; apply below_app; split; [apply bound_h,Bs|apply bound_hopt,Bs].
  - eapply storage_allocation_facts_true; eassumption.
  - intros pc kind Sub Pre; destruct Post as[pp[Post Subp]]; exists pp; split.
    + apply allocated_call_effect; assumption.
    + split; [exact Post|]. split; [intros a Own; right; apply Subp,Own|].
      apply (@allocated_return_disjoint kind before pc protected types (denote rho fresh) pp); assumption.
Qed.

Definition mixed_fact_return_call pred nl cert check keep upd code before s event pre plan post n facts log Q :=
  mixed_fact_call pred nl cert check keep(call_location event)s pre plan post n facts log
    (fun next returned ll=>template_return_cps pred check upd code before event next returned ll Q).
Theorem mixed_fact_return_sound pred nl rho cert check keep upd code before s event pre plan post n protected facts
    impl w middle log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  call_updater_sound pred nl(interpreted_call impl)upd ->call_updater_scoped upd ->
  private_resources pred rho w keep protected ->models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->
  bounded_state n before ->bounded_state n s ->below n(hformula_vars pre) ->below n(plan_vars plan) ->below n(hformula_vars post) ->
  below n(terms_vars(call_arguments event)) ->below n(term_vars(call_destination event)) ->below n(term_vars(call_result event)) ->
  below n(flat_map prop_vars facts) ->Forall(fun P=>prop_meaning P rho)facts ->interpreted_call impl rho event w middle ->
  (forall pc kind,subperm pc(wperm w) ->mixed_kind_meaning pred nl rho[]w pre kind pc ->exists pp,
    mixed_call_effect kind w pc protected middle /\mixed_meaning pred nl rho[]middle post pp /\
    subperm pp(wperm middle) /\mixed_return_disjoint kind w pc protected pp) ->
  (forall next,preserves_log(Q next)) ->
  mixed_fact_return_call pred nl cert check keep upd code before s event pre plan post n facts log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out w' ll lf,
    agrees_below n rho rho' /\n<=next /\
    concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))w' /\
    models pred nl rho' out w' /\heap_wf(freeze out) /\bounded_state next out /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Update Scope Private Before Model Wf Bb Bs Bpre Bplan Bpost Bargs Bd Bv Bfacts Facts Step Contract Keep Run Valid.
  destruct(@mixed_fact_call_sound pred nl rho cert check keep(call_location event)s w middle pre plan post n protected facts log
    (fun next returned ll=>template_return_cps pred check upd code before event next returned ll Q)final
    Sound Policy Local Private Model Wf Bs Bpre Bplan Bpost Bfacts Facts Contract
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
