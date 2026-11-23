From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS
  ConditionalEval PredicateConsume EvalWellFormed ProductionBinders.
Import ListNotations.
Set Implicit Arguments.

Definition arguments_kont := state -> list term -> nat -> list hybrid_vc -> bool * list hybrid_vc.
Definition arguments_keeps_log (K : arguments_kont) := forall s ts n log v,
  In v log -> In v (snd (K s ts n log)).
Fixpoint eval_arguments check s es n log (K : arguments_kont) := match es with
  | [] => K s [] n log
  | e::rest => ceval Executing check s e n log (fun out =>
      eval_arguments check (output_state out) rest (next_symbol out) (output_log out)
        (fun s' ts n' log' => K s' (output_value out::ts) n' log')) end.
Theorem eval_arguments_keeps_log es : forall check s n log K,
  arguments_keeps_log K -> forall v, In v log -> In v (snd (eval_arguments check s es n log K)).
Proof.
  induction es as [|e es IH]; intros check s n log K Keep v Hin; cbn.
  - apply Keep; exact Hin.
  - apply ceval_keeps_log; [|exact Hin]. intros out u Hu.
    apply IH; [|exact Hu]. intros s' ts n' log' q Hq; apply Keep; exact Hq.
Qed.
Definition arguments_evaluate rho w es vs := Forall2 (cevaluates rho w) es vs.
Lemma arguments_evaluate_agree rho rho' w es vs :
  agree_on (flat_map cexpr_vars es) rho rho' -> arguments_evaluate rho w es vs ->
  arguments_evaluate rho' w es vs.
Proof.
  intros Agree E; induction E; constructor.
  - eapply cevaluates_agree; [|exact H]. intros z Hz; apply Agree; cbn; apply in_or_app; auto.
  - apply IHE; intros z Hz; apply Agree; cbn; apply in_or_app; auto.
Qed.

Theorem eval_arguments_sound es : forall pred nl rho check s w n log K final,
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s ->
  below n (flat_map cexpr_vars es) -> arguments_keeps_log K ->
  eval_arguments check s es n log K = (true,final) -> log_valid pred nl final ->
  exists rho' out ts next local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\ below next (terms_vars ts) /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    arguments_evaluate rho w es (terms_denote rho' ts) /\
    K out ts next local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  induction es as [|e es IH]; intros pred nl rho check s w n log K final
    Sound Model Wf Bs Be Keep Run Valid; cbn in Run,Be.
  - exists rho,s,[],n,log,final.
    assert (log_valid pred nl log) as Vl.
    { eapply valid_sublog; [|exact Valid]. intros v H; specialize (Keep s [] n log v H); rewrite Run in Keep; exact Keep. }
    split; [intros x H; reflexivity|]. split; [lia|]. split; [exact Bs|].
    split; [intros x H; contradiction|]. split; [exact Model|]. split; [exact Wf|].
    split; [constructor|tauto].
  - apply below_app in Be as [Be Bes].
    assert (kont_keeps_log (fun out => eval_arguments check (output_state out) es
      (next_symbol out) (output_log out) (fun s' ts n' log' => K s' (output_value out::ts) n' log'))) as KeepTail.
    { intros out v H; apply eval_arguments_keeps_log; [|exact H]. intros s' ts n' log' q Hq; apply Keep; exact Hq. }
    destruct (@ceval_sound_wf e pred nl rho Executing check s w n log _ final
      Sound Model Wf Bs Be ltac:(discriminate) KeepTail Run Valid)
      as [rho1 [first [tail_final [A1 [Le1 [B1 [Bt [M1 [W1 [E1 [Tail Vtail]]]]]]]]]]].
    assert (below (next_symbol first) (flat_map cexpr_vars es)) as Bes1 by (eapply below_mono; eauto).
    destruct (IH pred nl rho1 check (output_state first) w (next_symbol first) (output_log first)
      (fun s' ts n' log' => K s' (output_value first::ts) n' log') tail_final Sound M1 W1 B1 Bes1
      ltac:(intros s' ts n' log' q Hq; apply Keep; exact Hq) Tail Vtail)
      as [rho2 [out [ts [next [local_log [after_log [A2 [Le2 [B2 [Bts [M2 [W2 [E2 [End [Vl Va]]]]]]]]]]]]]]].
    exists rho2,out,(output_value first::ts),next,local_log,after_log.
    split.
    + intros x H; rewrite A2; [apply A1; exact H|lia].
    + split; [lia|]. split; [exact B2|]. split.
      * cbn; apply below_app; split; [eapply below_mono; eauto|exact Bts].
      * split; [exact M2|]. split; [exact W2|]. split.
        -- constructor.
           ++ rewrite (@term_below_agree (next_symbol first) rho1 rho2 (output_value first) Bt A2); exact E1.
           ++ eapply arguments_evaluate_agree; [|exact E2].
              intros x H; apply A1,Bes,H.
        -- tauto.
Qed.

Lemma arguments_evaluate_deterministic rho w es values : arguments_evaluate rho w es values ->
  forall values', arguments_evaluate rho w es values' -> values=values'.
Proof.
  intro E; induction E; intros values' Other; inversion Other; subst; [reflexivity|].
  f_equal; [eapply cevaluates_deterministic; eauto|apply IHE; assumption].
Qed.
