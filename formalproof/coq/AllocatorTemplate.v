From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions PredicateConsume PredicatePrecision
  QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds ConsumeBounds MemoryFrame WriteBounds
  DeclarationCPS CallBoundary CallBounds ReturnCall FreshCall TemplateCall HybridCallBoundary MixedAssertions MixedMatching
  MixedContractKinds MixedProduction MixedInstantiation MixedCallBoundary MixedTemplateCall MixedAllocationCall
  AllocationFacts FiniteMixedCalls.
Import ListNotations.
Set Implicit Arguments.

Definition allocator_template_call pred nl cert check keep upd code before s loc fn args destination T n
    pre plan post allocation log Q :=
  match instantiate_mixed args pre,instantiate_mixed(Sym n::args)post with
  |Some pre,Some post=>mixed_fact_return_call pred nl cert check keep upd code before s
     (fresh_call_event loc fn args destination T n)pre plan post(S n)
     (call_allocation_facts allocation s(Sym n))log Q
  |_,_=>(false,log)end.
Lemma allocator_template_none pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q :
  allocator_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post None log Q=
  mixed_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q.
Proof.
  unfold allocator_template_call,mixed_template_call.
  destruct(instantiate_mixed args pre),(instantiate_mixed(Sym n::args)post); reflexivity.
Qed.
Lemma allocator_template_keeps pred nl cert check keep upd code before s loc fn args destination T n pre plan post allocation log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(allocator_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post allocation log Q)).
Proof.
  intros Keep; unfold allocator_template_call.
  destruct(instantiate_mixed args pre),(instantiate_mixed(Sym n::args)post); try(intros; assumption).
  apply mixed_fact_call_keeps; intros next returned ll; apply template_return_keeps_log,Keep.
Qed.
Theorem allocator_template_has_result pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post allocation impl private w log Q final :
  symcheck_sound check ->policy_sound pred cert ->finite_mixed_contract pred nl impl fn private pre post allocation ->
  finite_world w ->models pred nl rho s w ->heap_wf(freeze s) ->(forall next,preserves_log(Q next)) ->
  allocator_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post allocation log Q=(true,final) ->
  log_valid pred nl final ->exists v middle,impl fn(terms_denote rho args)w v middle.
Proof.
  intros Sound Policy Contract Fin Model Wf Keep Run Valid; unfold allocator_template_call in Run.
  destruct(instantiate_mixed args pre)as[pre'|]eqn:Ip; [|destruct(instantiate_mixed(Sym n::args)post); discriminate].
  destruct(instantiate_mixed(Sym n::args)post)as[post'|]eqn:Iq; [|discriminate].
  destruct(@mixed_fact_call_entry pred nl rho cert check keep loc s w pre' plan post'(S n)
    (call_allocation_facts allocation s(Sym n))log
    (fun next returned ll=>template_return_cps pred check upd code before(fresh_call_event loc fn args destination T n)next returned ll Q)final
    Sound Policy Model Wf ltac:(intros next returned ll; apply template_return_keeps_log,Keep)Run Valid)
    as[pc[kind[Sub Pre]]].
  apply(@instantiate_mixed_kind_correct args pre pre' pred nl rho w kind pc Ip)in Pre.
  exact(proj1(Contract rho(terms_denote rho args)w pc kind Fin Sub Pre)).
Qed.
Theorem allocator_template_sound pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post allocation impl private w v middle log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  finite_mixed_contract pred nl impl fn private pre post allocation ->finite_world w ->
  call_updater_sound pred nl(interpreted_call impl)upd ->call_updater_scoped upd ->
  (forall rho',agrees_below n rho rho' ->private_resources pred rho' w keep(private(terms_denote rho args)w)) ->
  models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n before ->bounded_state n s ->
  below n(terms_vars args) ->below n(term_vars destination) ->below n(hformula_vars pre) ->below n(hformula_vars post) ->
  below n(plan_vars plan) ->(forall next,preserves_log(Q next)) ->
  allocator_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post allocation log Q=(true,final) ->
  log_valid pred nl final ->impl fn(terms_denote rho args)w v middle ->
  exists rho' next out w' ll lf,
    agrees_below n rho rho' /\n<next /\concrete_write middle(denote rho destination)T v w' /\
    models pred nl rho' out w' /\heap_wf(freeze out) /\bounded_state next out /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Contract Fin Update Scope Private Before Model Wf Bb Bs Bargs Bd Bpre Bpost Bplan Keep Run Valid Step.
  unfold allocator_template_call in Run.
  destruct(instantiate_mixed args pre)as[pre'|]eqn:Ip; [|destruct(instantiate_mixed(Sym n::args)post); discriminate].
  destruct(instantiate_mixed(Sym n::args)post)as[post'|]eqn:Iq; [|discriminate].
  set(rho1:=assign_symbol rho n v).
  assert(agrees_below n rho rho1)as A1 by apply fresh_return_agrees.
  assert(models pred nl rho1 s w)as Model1 by(apply fresh_preserves_full_snapshot; [apply below_no_self,Bs|exact Model]).
  assert(models pred nl rho1 before w)as Before1 by(apply fresh_preserves_full_snapshot; [apply below_no_self,Bb|exact Before]).
  assert(terms_denote rho1 args=terms_denote rho args)as Args1 by(symmetry; apply terms_agree; exact(bounded_agreement Bargs A1)).
  assert(denote rho1(Sym n)=v)as Value1 by apply fresh_return_value.
  assert(below(S n)(terms_vars(Sym n::args)))as Bactual.
  { cbn; intros x[<-|H]; [lia|specialize(Bargs x H); lia]. }
  assert(below(S n)(hformula_vars pre'))as Bp.
  { eapply instantiate_mixed_bounded; [apply(@below_mono n(S n)); [lia|exact Bargs]|apply(@below_mono n(S n)); [lia|exact Bpre]|exact Ip]. }
  assert(below(S n)(hformula_vars post'))as Bq.
  { eapply instantiate_mixed_bounded; [exact Bactual|apply(@below_mono n(S n)); [lia|exact Bpost]|exact Iq]. }
  assert(forall pc kind,subperm pc(wperm w) ->mixed_kind_meaning pred nl rho1[]w pre' kind pc ->exists pp,
    mixed_call_effect kind w pc(private(terms_denote rho args)w)middle /\
    mixed_meaning pred nl rho1[]middle post' pp /\subperm pp(wperm middle) /\
    mixed_return_disjoint kind w pc(private(terms_denote rho args)w)pp /\allocator_effect allocation w v middle)as Callee.
  { intros pc kind Sub Pre.
    apply(@instantiate_mixed_kind_correct args pre pre' pred nl rho1 w kind pc Ip)in Pre; rewrite Args1 in Pre.
    destruct(proj2(Contract rho1(terms_denote rho args)w pc kind Fin Sub Pre)v middle Step)
      as[pp[Effect[Post[Subp[D Alloc]]]]].
    exists pp; split; [exact Effect|]. split; [|tauto].
    apply(@instantiate_mixed_correct(Sym n::args)post post' pred nl rho1 middle pp Iq).
    change(mixed_meaning pred nl rho1(denote rho1(Sym n)::terms_denote rho1 args)middle post pp).
    rewrite Args1,Value1; exact Post. }
  set(event:=fresh_call_event loc fn args destination T n).
  destruct(@mixed_fact_call_entry pred nl rho1 cert check keep loc s w pre' plan post'(S n)
    (call_allocation_facts allocation s(Sym n))log
    (fun next returned ll=>template_return_cps pred check upd code before event next returned ll Q)final
    Sound Policy Model1 Wf ltac:(intros next returned ll; apply template_return_keeps_log,Keep)Run Valid)
    as[pc[kind[Sub Pre]]].
  destruct(Callee pc kind Sub Pre)as[pp[Effect[Post[Subp[D Alloc]]]]].
  assert(Forall(fun P=>prop_meaning P rho1)(call_allocation_facts allocation s(Sym n)))as Facts.
  { eapply (@call_allocation_facts_true pred rho1 allocation s w middle (Sym n)).
    - destruct Model1 as[H[O[G[P NL]]]]; repeat split; assumption.
    - rewrite Value1; exact Alloc. }
  assert(below(S n)(flat_map prop_vars(call_allocation_facts allocation s(Sym n))))as Bfacts.
  { apply call_allocation_facts_bounded; [apply(@below_mono n(S n)); [lia|exact Bs]|intros x[<-|[]]; lia]. }
  assert(interpreted_call impl rho1 event w middle)as Step1.
  { unfold interpreted_call,event; cbn[fresh_call_event call_function call_arguments call_result]; rewrite Args1,Value1; exact Step. }
  destruct(@mixed_fact_return_sound pred nl rho1 cert check keep upd code before s event pre' plan post'(S n)
    (private(terms_denote rho args)w)(call_allocation_facts allocation s(Sym n))impl w middle log Q final
    Sound Policy Local Update Scope(Private rho1 A1)Before1 Model1 Wf
    (@below_mono n(S n)_(Nat.le_succ_diag_r n)Bb)(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bs)
    Bp(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bplan)Bq
    (@below_mono n(S n)_(Nat.le_succ_diag_r n)Bargs)(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bd)
    ltac:(intros x H; cbn in H; destruct H as[<-|[]]; lia)Bfacts Facts Step1
    ltac:(intros pc0 kind0 S0 P0; destruct(Callee pc0 kind0 S0 P0)as[p0 C0]; exists p0; tauto)Keep Run Valid)
    as[rho2[next[out[w'[ll[lf[A2[Le[Write[M[Wo[Bo[End[Vl Vf]]]]]]]]]]]]]].
  assert(agrees_below n rho rho2)as Agree by(intros x H; rewrite A2; [apply A1,H|lia]).
  cbn[event fresh_call_event call_destination call_destination_type call_result]in Write.
  rewrite Value1,(@term_below_agree n rho rho1 destination Bd A1)in Write.
  exists rho2,next,out,w',ll,lf; split; [exact Agree|]. split; [lia|tauto].
Qed.
