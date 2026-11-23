From Coq Require Import List Bool.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions EvalTrace BranchCPS ConditionalEval PredicateConsume.
Import ListNotations.
Set Implicit Arguments.

Lemma mode_read_heap_wf mode check s a T n log out t final :
  heap_wf (freeze s) -> mode_read_step mode check s a T n log = Some (out,t,final) ->
  heap_wf (freeze out).
Proof.
  intros Wf Step; unfold mode_read_step in Step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s)));
    [inversion Step; subst; exact Wf|].
  destruct (lookup check (pi (freeze s)) a T (hopt (freeze s)));
    [inversion Step; subst; exact Wf|].
  destruct (isHybrid (freeze s)) eqn:Mode; [|discriminate].
  destruct mode; cbn in Step; inversion Step; subst; auto.
  all: destruct Wf as [Only Precise]; split; cbn; [constructor; auto|rewrite Mode; discriminate].
Qed.
Lemma read_answer_heap_wf mode check s a T n log out :
  heap_wf (freeze s) -> read_answer mode check s a T n log = Some out ->
  heap_wf (freeze (output_state out)).
Proof.
  intros Wf Step; unfold read_answer in Step.
  destruct (mode_read_step mode check s a T n log) as [[[s' t] log']|] eqn:E; [|discriminate].
  inversion Step; subst; cbn. eapply mode_read_heap_wf; eauto.
Qed.
Theorem eval_step_heap_wf e : forall mode check s n log out,
  heap_wf (freeze s) -> eval_step mode check s e n log = Some out ->
  heap_wf (freeze (output_state out)).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb];
    intros mode check s n log out Wf Step; cbn in Step.
  - inversion Step; subst; exact Wf.
  - destruct (get_local x (gamma (freeze s))); [|discriminate].
    eapply read_answer_heap_wf; eauto.
  - destruct (eval_step mode check s e n log) as [a|] eqn:E; [|discriminate].
    eapply read_answer_heap_wf; [eapply IH; eauto|exact Step].
  - destruct (eval_step mode check s e n log) as [a|] eqn:E; [|discriminate].
    inversion Step; subst; cbn. eapply IH; eauto.
  - destruct (eval_step mode check s a n log) as [a'|] eqn:Ea; [|discriminate].
    destruct (eval_step mode check (output_state a') b (next_symbol a') (output_log a')) as [b'|] eqn:Eb; [|discriminate].
    inversion Step; subst; cbn. eapply IHb; [eapply IHa; eauto|exact Eb].
Qed.
Lemma assume_heap_wf s P : heap_wf (freeze s) -> heap_wf (freeze (assume s P)).
Proof. exact (fun H => H). Qed.
Lemma branch_arms_ext check s P Qt Qt' Qf Qf' log :
  (forall l, Qt (assume s P) l = Qt' (assume s P) l) ->
  (forall l, Qf (assume s (sprop_not P)) l = Qf' (assume s (sprop_not P)) l) ->
  BranchCPS.branch check s P Qt Qf log = BranchCPS.branch check s P Qt' Qf' log.
Proof.
  intros T F; unfold BranchCPS.branch.
  destruct (check (pi (freeze s)) (sprop_not P)); [|rewrite T];
    destruct (Qt' (assume s P) log) as [rt lt];
    destruct (check (pi (freeze s)) P); try rewrite F; reflexivity.
Qed.

(* Every invoked continuation receives a well-formed heap. This extensional
   statement covers all explored paths, even paths that ultimately fail, and
   needs neither solver correctness nor valid VCs. It uses no functional
   extensionality axiom. *)
Theorem ceval_only_calls_well_formed e : forall mode check s n log K K',
  heap_wf (freeze s) ->
  (forall out, heap_wf (freeze (output_state out)) -> K out = K' out) ->
  ceval mode check s e n log K = ceval mode check s e n log K'.
Proof.
  induction e as [a|g IHg y IHy f IHf|op a IH|op a IHa b IHb|a IH T];
    intros mode check s n log K K' Wf Agree; cbn.
  - destruct (eval_attempt mode check s a n log) as [out|failed] eqn:E; [|reflexivity].
    apply Agree. eapply eval_step_heap_wf; [exact Wf|]. eapply eval_attempt_success; exact E.
  - apply IHg; [exact Wf|]. intros out Hout.
    apply branch_arms_ext; intros l; [apply IHy|apply IHf]; auto using assume_heap_wf.
  - apply IH; [exact Wf|]. intros out Hout. apply Agree; exact Hout.
  - apply IHa; [exact Wf|]. intros out Hout.
    apply IHb; [exact Hout|]. intros out' Hout'. apply Agree; exact Hout'.
  - apply IH; [exact Wf|]. intros out Hout.
    destruct (read_attempt mode check (output_state out) (output_value out) T (next_symbol out) (output_log out))
      as [out'|failed] eqn:E; [|reflexivity].
    apply Agree. eapply read_answer_heap_wf; [exact Hout|]. eapply read_attempt_success; exact E.
Qed.
