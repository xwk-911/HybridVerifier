From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds
  MemoryFrame WriteCPS WriteBounds ConsumeBounds ReturnCall FreshCall CallBounds TemplateCall CallBoundary HybridCallBoundary
  MixedAssertions MixedMatching MixedContractKinds MixedConsumeCPS MixedConsumeTagged MixedProduction MixedInstantiation MixedCallBoundary.
Import ListNotations.
Set Implicit Arguments.

(* A declared external contract guarantees an actual result and constrains
   EVERY result. The selected source alternative determines the frame kind;
   the caller's state-mode bit does not replace that contract information. *)
Definition mixed_declared_contract pred nl(impl:function_semantics)fn
    (private:list nat->world->permission)pre post :=
  forall rho values w pc kind,subperm pc(wperm w) ->mixed_kind_meaning pred nl rho values w pre kind pc ->
    (exists v middle,impl fn values w v middle) /\
    (forall v middle,impl fn values w v middle ->exists pp,
      mixed_call_effect kind w pc(private values w)middle /\
      mixed_meaning pred nl rho(v::values)middle post pp /\subperm pp(wperm middle) /\
      mixed_return_disjoint kind w pc(private values w)pp).
Definition mixed_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q :=
  match instantiate_mixed args pre,instantiate_mixed(Sym n::args)post with
  | Some pre,Some post=>mixed_return_call pred nl cert check keep upd code before s
      (fresh_call_event loc fn args destination T n)pre plan post(S n)log Q
  | _,_=>(false,log)end.
Lemma mixed_template_call_keeps_log pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(mixed_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q)).
Proof.
  intros Keep; unfold mixed_template_call; destruct(instantiate_mixed args pre),(instantiate_mixed(Sym n::args)post);
    try(intros; assumption). apply mixed_return_call_keeps_log,Keep.
Qed.
Theorem mixed_template_call_sound pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post impl private w v middle log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  mixed_declared_contract pred nl impl fn private pre post ->
  call_updater_sound pred nl(interpreted_call impl)upd ->call_updater_scoped upd ->
  (forall rho',agrees_below n rho rho' ->private_resources pred rho' w keep(private(terms_denote rho args)w)) ->
  models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n before ->bounded_state n s ->
  below n(terms_vars args) ->below n(term_vars destination) ->below n(hformula_vars pre) ->below n(hformula_vars post) ->
  below n(plan_vars plan) ->(forall next,preserves_log(Q next)) ->
  mixed_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q=(true,final) ->
  log_valid pred nl final ->impl fn(terms_denote rho args)w v middle ->
  exists rho' next out w' ll lf,
    agrees_below n rho rho' /\n<next /\concrete_write middle(denote rho destination)T v w' /\
    models pred nl rho' out w' /\heap_wf(freeze out) /\bounded_state next out /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Local Contract Update Scope Private Before Model Wf Bb Bs Bargs Bd Bpre Bpost Bplan Keep Run Valid Step.
  unfold mixed_template_call in Run.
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
    mixed_return_disjoint kind w pc(private(terms_denote rho args)w)pp)as Callee.
  { intros pc kind Sub Pre.
    apply(@instantiate_mixed_kind_correct args pre pre' pred nl rho1 w kind pc Ip)in Pre; rewrite Args1 in Pre.
    assert(mixed_kind_meaning pred nl rho(terms_denote rho args)w pre kind pc)as Pre0.
    { apply(@mixed_kind_meaning_agree pre pred nl rho rho1(terms_denote rho args)w kind pc(bounded_agreement Bpre A1)); exact Pre. }
    destruct(proj2(Contract rho(terms_denote rho args)w pc kind Sub Pre0)v middle Step)as[pp[Effect[Post[Subp D]]]].
    exists pp; split; [exact Effect|]. split; [|tauto].
    apply(@instantiate_mixed_correct(Sym n::args)post post' pred nl rho1 middle pp Iq).
    change(mixed_meaning pred nl rho1(denote rho1(Sym n)::terms_denote rho1 args)middle post pp).
    rewrite Args1,Value1; apply(@mixed_meaning_agree post pred nl rho rho1(v::terms_denote rho args)middle pp(bounded_agreement Bpost A1)); exact Post. }
  set(event:=fresh_call_event loc fn args destination T n).
  assert(interpreted_call impl rho1 event w middle)as Step1.
  { unfold interpreted_call,event; cbn[fresh_call_event call_function call_arguments call_result]; rewrite Args1,Value1; exact Step. }
  destruct(@mixed_return_call_sound pred nl rho1 cert check keep upd code before s event pre' plan post'(S n)
    (private(terms_denote rho args)w)impl w middle log Q final Sound Policy Local Update Scope(Private rho1 A1)
    Before1 Model1 Wf(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bb)(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bs)
    Bp(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bplan)Bq
    (@below_mono n(S n)_(Nat.le_succ_diag_r n)Bargs)(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bd)
    ltac:(intros x H; cbn in H; destruct H as[<-|[]]; lia)Step1 Callee Keep Run Valid)
    as[rho2[next[out[w'[ll[lf[A2[Le[Write[M[Wo[Bo[End[Vl Vf]]]]]]]]]]]]]].
  assert(agrees_below n rho rho2)as Agree by(intros x H; rewrite A2; [apply A1,H|lia]).
  cbn[event fresh_call_event call_destination call_destination_type call_result]in Write.
  rewrite Value1,(@term_below_agree n rho rho1 destination Bd A1)in Write.
  exists rho2,next,out,w',ll,lf; split; [exact Agree|]. split; [lia|tauto].
Qed.
Theorem mixed_template_call_has_result pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post impl private w log Q final :
  symcheck_sound check ->policy_sound pred cert ->mixed_declared_contract pred nl impl fn private pre post ->
  models pred nl rho s w ->heap_wf(freeze s) ->(forall next,preserves_log(Q next)) ->
  mixed_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q=(true,final) ->
  log_valid pred nl final ->exists v middle,impl fn(terms_denote rho args)w v middle.
Proof.
  intros Sound Policy Contract Model Wf Keep Run Valid; unfold mixed_template_call in Run.
  destruct(instantiate_mixed args pre)as[pre'|]eqn:Ip; [|destruct(instantiate_mixed(Sym n::args)post); discriminate].
  destruct(instantiate_mixed(Sym n::args)post)as[post'|]eqn:Iq; [|discriminate].
  set(Tail:=fun residual ll=>produce_mixed check(call_post_boundary residual)post'(S n)ll
    (fun next returned lp=>template_return_cps pred check upd code before(fresh_call_event loc fn args destination T n)next returned lp Q)).
  assert(preserves_log Tail)as KT.
  { intros residual ll; apply produce_mixed_keeps_log; intros next returned lp; apply template_return_keeps_log,Keep. }
  change(consume_mixed pred nl cert check keep loc s pre' plan log Tail=(true,final))in Run.
  rewrite <-consume_mixed_tag_forgetting in Run.
  destruct(@consume_mixed_tagged_sound pred nl rho cert check keep loc s w pre' plan log(fun _=>Tail)final
    Sound Policy Model Wf ltac:(intro; exact KT)Run Valid)
    as[pc[kind[out[ll[lf[Sub[Pre Rest]]]]]]].
  apply(@instantiate_mixed_kind_correct args pre pre' pred nl rho w kind pc Ip)in Pre.
  exact(proj1(Contract rho(terms_denote rho args)w pc kind Sub Pre)).
Qed.
