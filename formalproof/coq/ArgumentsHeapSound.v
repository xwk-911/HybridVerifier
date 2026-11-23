From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS
  ConditionalEval PredicateConsume EvalWellFormed ProductionBinders.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import CallArguments EvaluationHeapSound.
Theorem eval_arguments_sound_same_heap es : forall pred nl rho check s w n log K final,
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s ->
  below n (flat_map cexpr_vars es) -> arguments_keeps_log K ->
  eval_arguments check s es n log K = (true,final) -> log_valid pred nl final ->
  exists rho' out ts next local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\ below next (terms_vars ts) /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    arguments_evaluate rho w es (terms_denote rho' ts) /\
    K out ts next local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log /\ h(freeze out)=h(freeze s).
Proof.
  induction es as [|e es IH]; intros pred nl rho check s w n log K final
    Sound Model Wf Bs Be Keep Run Valid; cbn in Run,Be.
  - exists rho,s,[],n,log,final.
    assert (log_valid pred nl log) as Vl.
    { eapply valid_sublog; [|exact Valid]. intros v H; specialize (Keep s [] n log v H); rewrite Run in Keep; exact Keep. }
    split; [intros x H; reflexivity|]. split; [lia|]. split; [exact Bs|].
    split; [intros x H; contradiction|]. split; [exact Model|]. split; [exact Wf|].
    split; [constructor|repeat split; auto].
  - apply below_app in Be as [Be Bes].
    assert (kont_keeps_log (fun out => eval_arguments check (output_state out) es
      (next_symbol out) (output_log out) (fun s' ts n' log' => K s' (output_value out::ts) n' log'))) as KeepTail.
    { intros out v H; apply eval_arguments_keeps_log; [|exact H]. intros s' ts n' log' q Hq; apply Keep; exact Hq. }
    destruct (@ceval_sound_same_heap_wf e pred nl rho Executing check s w n log _ final
      Sound Model Wf Bs Be ltac:(discriminate) KeepTail Run Valid)
      as (rho1 & first & tail_final & A1 & Le1 & B1 & Bt & M1 & W1 & E1 & Tail & Vtail & Heap1).
    assert (below (next_symbol first) (flat_map cexpr_vars es)) as Bes1 by (eapply below_mono; eauto).
    destruct (IH pred nl rho1 check (output_state first) w (next_symbol first) (output_log first)
      (fun s' ts n' log' => K s' (output_value first::ts) n' log') tail_final Sound M1 W1 B1 Bes1
      ltac:(intros s' ts n' log' q Hq; apply Keep; exact Hq) Tail Vtail)
      as (rho2 & out & ts & next & local_log & after_log & A2 & Le2 & B2 & Bts & M2 & W2 & E2 & End & Vl & Va & Heap2).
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
        -- repeat split; auto; congruence.
Qed.

