From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame ProgramExec HybridEffects EffectAnalysis
  DeclarationCPS ScopeExitCPS StructuredEffects StructuredAnalysis
  MixedProgram MixedTree MixedEffects MixedTreeEffects MixedEffectAnalysis.
Import ListNotations.
Set Implicit Arguments.

(* Lexical writes are hidden only for the newly allocated local. Pointer writes
   remain conservative; call protection follows actual lexical environments. *)
Fixpoint mixed_tree_write_hints p := match p with
  | MProgram p=>effect_hints p
  | MSequence a b | MConditional _ a b=>mixed_tree_write_hints a++mixed_tree_write_hints b
  | MLocal _ x _ body=>hide_local x(mixed_tree_write_hints body)
  | MWhile _ _ _ body=>mixed_tree_write_hints body
  | MRewrite _ _ _ _ _=>[] end.
Fixpoint mixed_tree_call_protection pred nl specs rho env a p : Prop := match p with
  | MProgram p=>mixed_owned_calls_protect pred nl specs rho env(effect_hints p)a
  | MSequence p q | MConditional _ p q=>mixed_tree_call_protection pred nl specs rho env a p /\
      mixed_tree_call_protection pred nl specs rho env a q
  | MLocal _ x _ body=>forall b,b<>a ->mixed_tree_call_protection pred nl specs rho(bind_env env x b)a body
  | MWhile _ _ _ body=>mixed_tree_call_protection pred nl specs rho env a body
  | MRewrite _ _ _ _ _=>True end.
Fixpoint mixed_tree_write_protection env a p : Prop := match p with
  | MProgram p=>~may_write(effect_hints p)env a
  | MSequence p q | MConditional _ p q=>mixed_tree_write_protection env a p /\mixed_tree_write_protection env a q
  | MLocal _ x _ body=>forall b,b<>a ->mixed_tree_write_protection(bind_env env x b)a body
  | MWhile _ _ _ body=>mixed_tree_write_protection env a body
  | MRewrite _ _ _ _ _=>True end.
Theorem mixed_syntactic_writes_protect p : forall env a,
  ~may_write(mixed_tree_write_hints p)env a ->mixed_tree_write_protection env a p.
Proof.
  induction p as[p|p IHp q IHq|g p IHp q IHq|loc x T p IH|loc inv g p IH|loc lhs rhs select upd]; intros env a Away; cbn in *.
  - exact Away.
  - split; [apply IHp|apply IHq]; intro W; apply Away,may_write_append; auto.
  - split; [apply IHp|apply IHq]; intro W; apply Away,may_write_append; auto.
  - intros b Ne; apply IH; intro W; apply Away; eapply hidden_local_writes; eassumption.
  - apply IH,Away.
  - exact I.
Qed.
Theorem mixed_tree_calls_preserve pred nl specs impl rho before p after events a :
  mixed_tree_effect_run pred nl specs impl rho before p after events ->
  mixed_tree_call_protection pred nl specs rho(wenv before)a p ->wperm before a ->
  events_preserve_storage(project_events events)a /\wperm after a.
Proof.
  intro Run; induction Run; intros Protect Own; cbn in Protect.
  - rewrite project_existing; eapply mixed_owned_effects_preserve; eassumption.
  - destruct Protect as[Pa Pb]; destruct(IHRun1 Pa Own)as[Sa Oa].
    pose proof(traced_environment(proj1(mixed_tree_effects_preserve Run1)))as Env.
    rewrite <-Env in Pb; destruct(IHRun2 Pb Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - apply IHRun; [exact(proj1 Protect)|exact Own].
  - apply IHRun; [exact(proj2 Protect)|exact Own].
  - pose proof(@declaration_avoids_owned w x T address entered a H Own)as Ne.
    assert(mixed_tree_call_protection pred nl specs rho(wenv entered)a body)as Pbody.
    { rewrite(@declaration_environment w x T address entered H); apply Protect,Ne. }
    destruct(IHRun Pbody(@declaration_retains_owned w x T address entered a H Own))as[Sb Ob].
    split.
    + change(events_preserve_storage(project_events(events++[Released address]))a).
      rewrite project_events_app; apply Forall_app; split; [exact Sb|exact(proj2(release_other_protected Ne))].
    + eapply leave_retains_other; eassumption.
  - split; [constructor|exact Own].
  - destruct(IHRun1 Protect Own)as[Sa Oa].
    pose proof(traced_environment(proj1(mixed_tree_effects_preserve Run1)))as Env.
    rewrite <-Env in Protect; destruct(IHRun2 Protect Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - split; [constructor|exact Own].
Qed.
Theorem mixed_tree_writes_preserve pred nl specs impl rho before p after events a :
  mixed_tree_effect_run pred nl specs impl rho before p after events ->
  mixed_tree_call_protection pred nl specs rho(wenv before)a p ->
  mixed_tree_write_protection(wenv before)a p ->wperm before a ->
  events_preserve(project_events events)a /\wperm after a.
Proof.
  intro Run; induction Run; intros Protect Away Own; cbn in Protect,Away.
  - rewrite project_existing; destruct(@mixed_owned_effects_preserve pred nl specs impl rho w p after events a H Protect Own)as[Shape Owned].
    split; [|exact Owned]. eapply mixed_storage_write_preserve; [eapply mixed_effects_match_syntax; exact H|exact Shape|exact Away].
  - destruct Protect as[Pa Pb]; destruct Away as[Wa Wb]; destruct(IHRun1 Pa Wa Own)as[Sa Oa].
    pose proof(traced_environment(proj1(mixed_tree_effects_preserve Run1)))as Env.
    rewrite <-Env in Pb,Wb; destruct(IHRun2 Pb Wb Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - apply IHRun; [exact(proj1 Protect)|exact(proj1 Away)|exact Own].
  - apply IHRun; [exact(proj2 Protect)|exact(proj2 Away)|exact Own].
  - pose proof(@declaration_avoids_owned w x T address entered a H Own)as Ne.
    pose proof(@declaration_environment w x T address entered H)as Env.
    assert(mixed_tree_call_protection pred nl specs rho(wenv entered)a body)as Pbody by(rewrite Env; apply Protect,Ne).
    assert(mixed_tree_write_protection(wenv entered)a body)as Wbody by(rewrite Env; apply Away,Ne).
    destruct(IHRun Pbody Wbody(@declaration_retains_owned w x T address entered a H Own))as[Sb Ob].
    split.
    + change(events_preserve(project_events(events++[Released address]))a).
      rewrite project_events_app; apply Forall_app; split; [exact Sb|exact(proj1(release_other_protected Ne))].
    + eapply leave_retains_other; eassumption.
  - split; [constructor|exact Own].
  - destruct(IHRun1 Protect Away Own)as[Sa Oa].
    pose proof(traced_environment(proj1(mixed_tree_effects_preserve Run1)))as Env.
    rewrite <-Env in Protect,Away; destruct(IHRun2 Protect Away Oa)as[Sb Ob].
    split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
  - split; [constructor|exact Own].
Qed.
Theorem mixed_tree_prefix_calls_preserve pred nl specs impl rho guard body initial count after events a :
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  mixed_tree_call_protection pred nl specs rho(wenv initial)a body ->wperm initial a ->
  events_preserve_storage(project_events events)a /\wperm after a.
Proof.
  intro Prefix; induction Prefix; intros Protect Own; [split; [constructor|exact Own]|].
  destruct(IHPrefix Protect Own)as[Sa Oa].
  pose proof(traced_environment(proj1(mixed_tree_prefix_preserves Prefix)))as Env.
  rewrite <-Env in Protect; destruct(@mixed_tree_calls_preserve pred nl specs impl rho before body after eb a H1 Protect Oa)as[Sb Ob].
  split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
Qed.
Theorem mixed_tree_prefix_writes_preserve pred nl specs impl rho guard body initial count after events a :
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  mixed_tree_call_protection pred nl specs rho(wenv initial)a body ->
  ~may_write(mixed_tree_write_hints body)(wenv initial)a ->wperm initial a ->
  events_preserve(project_events events)a /\wperm after a.
Proof.
  intro Prefix; induction Prefix; intros Protect Away Own; [split; [constructor|exact Own]|].
  destruct(IHPrefix Protect Away Own)as[Sa Oa].
  pose proof(traced_environment(proj1(mixed_tree_prefix_preserves Prefix)))as Env.
  rewrite <-Env in Protect,Away.
  destruct(@mixed_tree_writes_preserve pred nl specs impl rho before body after eb a H1 Protect
    (mixed_syntactic_writes_protect body Away)Oa)as[Sb Ob].
  split; [rewrite project_events_app; apply Forall_app; auto|exact Ob].
Qed.

Fixpoint mixed_tree_call_free p : Prop := match p with
  | MProgram p=>forall fn es,~In(CallSite fn es)(effect_hints p)
  | MSequence a b | MConditional _ a b=>mixed_tree_call_free a /\mixed_tree_call_free b
  | MLocal _ _ _ body | MWhile _ _ _ body=>mixed_tree_call_free body
  | MRewrite _ _ _ _ _=>True end.
Lemma mixed_tree_call_free_protection p : forall pred nl specs rho env a,
  mixed_tree_call_free p ->mixed_tree_call_protection pred nl specs rho env a p.
Proof.
  induction p as[p|p IHp q IHq|g p IHp q IHq|loc x T p IH|loc inv g p IH|loc lhs rhs select upd]; intros pred nl specs rho env a Free; cbn in Free|-*.
  - apply mixed_call_free_protects,Free.
  - split; [apply IHp,Free|apply IHq,Free].
  - split; [apply IHp,Free|apply IHq,Free].
  - intros b Ne; apply IH,Free.
  - apply IH,Free.
  - exact I.
Qed.
