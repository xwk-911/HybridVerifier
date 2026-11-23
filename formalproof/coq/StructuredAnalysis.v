From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame ProgramExec HybridContracts HybridProgram HybridEffects
  EffectAnalysis OwnedCallAnalysis DeclarationCPS ScopeExitCPS StructuredProgram StructuredEffects.
Import ListNotations.
Set Implicit Arguments.

(* Writes to a newly declared x are private to that lexical scope. Pointer
   writes remain conservative. Calls are checked recursively below, using
   their actual lexical environment, not a flattened list of call sites. *)
Definition outer_write x hint := match hint with LocalWrite y=>negb(Nat.eqb y x)|_=>true end.
Definition hide_local x hints := filter(outer_write x)hints.
Fixpoint structured_write_hints p := match p with
  | SProgram p=>effect_hints p
  | SSequence a b | SConditional _ a b=>structured_write_hints a++structured_write_hints b
  | SLocal _ x _ body=>hide_local x(structured_write_hints body)
  | SWhile _ _ _ body=>structured_write_hints body
  | SRewrite _ _ _ _ _=>[] end.
Fixpoint structured_call_protection pred nl specs rho env a p : Prop := match p with
  | SProgram p=>owned_calls_protect pred nl specs rho env(effect_hints p)a
  | SSequence p q | SConditional _ p q=>structured_call_protection pred nl specs rho env a p /\
      structured_call_protection pred nl specs rho env a q
  | SLocal _ x _ body=>forall b,b<>a ->structured_call_protection pred nl specs rho(bind_env env x b)a body
  | SWhile _ _ _ body=>structured_call_protection pred nl specs rho env a body
  | SRewrite _ _ _ _ _=>True end.
Fixpoint structured_write_protection env a p : Prop := match p with
  | SProgram p=>~may_write(effect_hints p)env a
  | SSequence p q | SConditional _ p q=>structured_write_protection env a p /\structured_write_protection env a q
  | SLocal _ x _ body=>forall b,b<>a ->structured_write_protection(bind_env env x b)a body
  | SWhile _ _ _ body=>structured_write_protection env a body
  | SRewrite _ _ _ _ _=>True end.
Lemma may_write_append xs ys env a : may_write(xs++ys)env a <->may_write xs env a \/may_write ys env a.
Proof.
  unfold may_write; rewrite in_app_iff; split.
  - intros[[A|B]|[x[AB E]]]; [auto|auto|]. apply in_app_iff in AB; destruct AB; [left|right]; right; exists x; auto.
  - intros[[A|[x[X E]]]|[B|[x[X E]]]].
    + left; auto.
    + right; exists x; split; [apply in_or_app; auto|exact E].
    + left; auto.
    + right; exists x; split; [apply in_or_app; auto|exact E].
Qed.
Lemma hidden_local_writes env a b x hints : b<>a ->
  may_write hints(bind_env env x b)a ->may_write(hide_local x hints)env a.
Proof.
  intros Ne[Unknown|[y[Member Value]]].
  - left; apply filter_In; split; [exact Unknown|reflexivity].
  - unfold bind_env in Value; destruct(Nat.eq_dec y x)as[Eq|Different]; [congruence|].
    right; exists y; split; [|exact Value]. apply filter_In; split; [exact Member|].
    cbn; apply negb_true_iff,Nat.eqb_neq,Different.
Qed.
Theorem syntactic_writes_protect p : forall env a,
  ~may_write(structured_write_hints p)env a ->structured_write_protection env a p.
Proof.
  induction p as[p|p IHp q IHq|g p IHp q IHq|loc x T p IH|loc inv g p IH|loc lhs rhs select upd]; intros env a Away; cbn in *.
  - exact Away.
  - split; [apply IHp|apply IHq]; intro W; apply Away,may_write_append; auto.
  - split; [apply IHp|apply IHq]; intro W; apply Away,may_write_append; auto.
  - intros b Ne; apply IH; intro W; apply Away; eapply hidden_local_writes; eassumption.
  - apply IH,Away.
  - exact I.
Qed.
Lemma declaration_avoids_owned w x T address entered a :
  concrete_declare w x T address entered ->wperm w a ->address<>a.
Proof. intros Decl Own; inversion Decl; subst; destruct H as[N[M Fresh]]; intro Eq; subst address; contradiction. Qed.
Lemma declaration_environment w x T address entered :
  concrete_declare w x T address entered ->wenv entered=bind_env(wenv w)x address.
Proof. intro Decl; inversion Decl; reflexivity. Qed.
Lemma declaration_retains_owned w x T address entered a :
  concrete_declare w x T address entered ->wperm w a ->wperm entered a.
Proof. intros Decl Own; inversion Decl; subst; left; exact Own. Qed.
Lemma leave_retains_other before address T saved after a :
  concrete_leave before address T saved after ->address<>a ->wperm before a ->wperm after a.
Proof. intros Leave Ne Own; inversion Leave; subst; split; [exact Own|congruence]. Qed.
Lemma release_other_protected address a : address<>a ->
  events_preserve[release_marker address]a /\events_preserve_storage[release_marker address]a.
Proof. intro Ne; split; constructor; [cbn; congruence|constructor|cbn; congruence|constructor]. Qed.

Theorem structured_calls_preserve pred nl specs impl rho before p after events a :
  structured_effect_run pred nl specs impl rho before p after events ->
  structured_call_protection pred nl specs rho(wenv before)a p ->wperm before a ->
  events_preserve_storage(project_events events)a /\wperm after a.
Proof.
  intro Run; induction Run; intros Protect Own; cbn in Protect.
  - rewrite project_existing; eapply owned_call_effects_preserve; eassumption.
  - destruct Protect as[Pa Pb]; destruct(IHRun1 Pa Own)as[Sa Oa].
    pose proof(traced_environment(proj1(structured_effects_preserve Run1)))as Env.
    rewrite <-Env in Pb; destruct(IHRun2 Pb Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - apply IHRun; [exact(proj1 Protect)|exact Own].
  - apply IHRun; [exact(proj2 Protect)|exact Own].
  - pose proof(@declaration_avoids_owned w x T address entered a H Own)as Ne.
    assert(structured_call_protection pred nl specs rho(wenv entered)a body)as Pbody.
    { rewrite(@declaration_environment w x T address entered H); apply Protect,Ne. }
    destruct(IHRun Pbody(@declaration_retains_owned w x T address entered a H Own))as[Sb Ob].
    split.
    + change(events_preserve_storage(project_events(events++[Released address]))a).
      rewrite project_events_app; apply Forall_app; split; [exact Sb|exact(proj2(release_other_protected Ne))].
    + eapply leave_retains_other; eassumption.
  - split; [constructor|exact Own].
  - destruct(IHRun1 Protect Own)as[Sa Oa].
    pose proof(traced_environment(proj1(structured_effects_preserve Run1)))as Env.
    rewrite <-Env in Protect; destruct(IHRun2 Protect Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - split; [constructor|exact Own].
Qed.
Theorem structured_writes_preserve pred nl specs impl rho before p after events a :
  structured_effect_run pred nl specs impl rho before p after events ->
  structured_call_protection pred nl specs rho(wenv before)a p ->
  structured_write_protection(wenv before)a p ->wperm before a ->
  events_preserve(project_events events)a /\wperm after a.
Proof.
  intro Run; induction Run; intros Protect Away Own; cbn in Protect,Away.
  - rewrite project_existing; destruct(@owned_call_effects_preserve pred nl specs impl rho w p after events a H Protect Own)as[Shape Owned].
    split; [|exact Owned]. eapply storage_and_write_bounds_preserve; [eapply actual_effects_match_syntax; exact H|exact Shape|exact Away].
  - destruct Protect as[Pa Pb]; destruct Away as[Wa Wb]; destruct(IHRun1 Pa Wa Own)as[Sa Oa].
    pose proof(traced_environment(proj1(structured_effects_preserve Run1)))as Env.
    rewrite <-Env in Pb,Wb; destruct(IHRun2 Pb Wb Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - apply IHRun; [exact(proj1 Protect)|exact(proj1 Away)|exact Own].
  - apply IHRun; [exact(proj2 Protect)|exact(proj2 Away)|exact Own].
  - pose proof(@declaration_avoids_owned w x T address entered a H Own)as Ne.
    pose proof(@declaration_environment w x T address entered H)as Env.
    assert(structured_call_protection pred nl specs rho(wenv entered)a body)as Pbody by(rewrite Env; apply Protect,Ne).
    assert(structured_write_protection(wenv entered)a body)as Wbody by(rewrite Env; apply Away,Ne).
    destruct(IHRun Pbody Wbody(@declaration_retains_owned w x T address entered a H Own))as[Sb Ob].
    split.
    + change(events_preserve(project_events(events++[Released address]))a).
      rewrite project_events_app; apply Forall_app; split; [exact Sb|exact(proj1(release_other_protected Ne))].
    + eapply leave_retains_other; eassumption.
  - split; [constructor|exact Own].
  - destruct(IHRun1 Protect Away Own)as[Sa Oa].
    pose proof(traced_environment(proj1(structured_effects_preserve Run1)))as Env.
    rewrite <-Env in Protect,Away; destruct(IHRun2 Protect Away Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - split; [constructor|exact Own].
Qed.
Theorem structured_prefix_calls_preserve pred nl specs impl rho guard body initial count after events a :
  structured_effect_prefix pred nl specs impl rho guard body initial count after events ->
  structured_call_protection pred nl specs rho(wenv initial)a body ->wperm initial a ->
  events_preserve_storage(project_events events)a /\wperm after a.
Proof.
  intro Prefix; induction Prefix; intros Protect Own; [split; [constructor|exact Own]|].
  destruct(IHPrefix Protect Own)as[Sa Oa].
  pose proof(traced_environment(proj1(structured_prefix_preserves Prefix)))as Env.
  rewrite <-Env in Protect; destruct(@structured_calls_preserve pred nl specs impl rho before body after eb a H1 Protect Oa)as[Sb Ob].
  split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
Qed.
Theorem structured_prefix_writes_preserve pred nl specs impl rho guard body initial count after events a :
  structured_effect_prefix pred nl specs impl rho guard body initial count after events ->
  structured_call_protection pred nl specs rho(wenv initial)a body ->
  ~may_write(structured_write_hints body)(wenv initial)a ->wperm initial a ->
  events_preserve(project_events events)a /\wperm after a.
Proof.
  intro Prefix; induction Prefix; intros Protect Away Own; [split; [constructor|exact Own]|].
  destruct(IHPrefix Protect Away Own)as[Sa Oa].
  pose proof(traced_environment(proj1(structured_prefix_preserves Prefix)))as Env.
  rewrite <-Env in Protect,Away.
  destruct(@structured_writes_preserve pred nl specs impl rho before body after eb a H1 Protect
    (syntactic_writes_protect body Away)Oa)as[Sb Ob].
  split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
Qed.

Fixpoint structured_call_free p : Prop := match p with
  | SProgram p=>forall fn es,~In(CallSite fn es)(effect_hints p)
  | SSequence a b | SConditional _ a b=>structured_call_free a /\structured_call_free b
  | SLocal _ _ _ body | SWhile _ _ _ body=>structured_call_free body
  | SRewrite _ _ _ _ _=>True end.
Lemma call_free_protection p : forall pred nl specs rho env a,
  structured_call_free p ->structured_call_protection pred nl specs rho env a p.
Proof.
  induction p as[p|p IHp q IHq|g p IHp q IHq|loc x T p IH|loc inv g p IH|loc lhs rhs select upd]; intros pred nl specs rho env a Free; cbn in Free|-*.
  - apply unconditional_implies_owned,no_calls_need_no_protection,Free.
  - split; [apply IHp,Free|apply IHq,Free].
  - split; [apply IHp,Free|apply IHq,Free].
  - intros b Ne; apply IH,Free.
  - apply IH,Free.
  - exact I.
Qed.
