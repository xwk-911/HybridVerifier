From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions.
Import ListNotations.
Set Implicit Arguments.

(* The original option-returning evaluator describes successful traces. CPS
   verification additionally needs the log of FAILED traces: a global addcheck
   is not rolled back merely because a later operand fails. *)
Inductive attempt := Done (out : answer) | Failed (log : list hybrid_vc).
Definition attempt_log a := match a with Done out => output_log out | Failed log => log end.
Definition erase_attempt a := match a with Done out => Some out | Failed _ => None end.
Definition read_attempt mode check s a T n log :=
  match read_answer mode check s a T n log with Some out => Done out | None => Failed log end.
Fixpoint eval_attempt mode check s e n log := match e with
  | EValue t => Done (Answer s t n log)
  | ELocal x T => match get_local x (gamma (freeze s)) with
      Some a => read_attempt mode check s a T n log | None => Failed log end
  | ERead e T => match eval_attempt mode check s e n log with
      Done a => read_attempt mode check (output_state a) (output_value a) T (next_symbol a) (output_log a)
    | Failed failed_log => Failed failed_log end
  | EUnary op e => match eval_attempt mode check s e n log with
      Done a => Done (Answer (output_state a) (Unary op (output_value a)) (next_symbol a) (output_log a))
    | Failed failed_log => Failed failed_log end
  | EBinary op e1 e2 => match eval_attempt mode check s e1 n log with
      Done a => match eval_attempt mode check (output_state a) e2 (next_symbol a) (output_log a) with
        Done b => Done (Answer (output_state b) (Binary op (output_value a) (output_value b))
          (next_symbol b) (output_log b))
      | Failed failed_log => Failed failed_log end
    | Failed failed_log => Failed failed_log end end.
Lemma erase_read_attempt mode check s a T n log :
  erase_attempt (read_attempt mode check s a T n log) = read_answer mode check s a T n log.
Proof. unfold read_attempt; destruct (read_answer mode check s a T n log); reflexivity. Qed.
Theorem erase_eval_attempt e : forall mode check s n log,
  erase_attempt (eval_attempt mode check s e n log) = eval_step mode check s e n log.
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2]; intros mode check s n log; simpl.
  - reflexivity.
  - destruct (get_local x (gamma (freeze s))); [apply erase_read_attempt|reflexivity].
  - rewrite <- IH; destruct (eval_attempt mode check s e n log); simpl; [apply erase_read_attempt|reflexivity].
  - rewrite <- IH; destruct (eval_attempt mode check s e n log); reflexivity.
  - rewrite <- IH1; destruct (eval_attempt mode check s e1 n log) as [a|]; simpl; [|reflexivity].
    rewrite <- IH2; destruct (eval_attempt mode check (output_state a) e2 (next_symbol a) (output_log a)); reflexivity.
Qed.
Lemma read_attempt_keeps_log mode check s a T n log v :
  In v log -> In v (attempt_log (read_attempt mode check s a T n log)).
Proof.
  intro H; unfold read_attempt; destruct (read_answer mode check s a T n log) eqn:E; simpl; auto.
  eapply read_answer_log; eauto.
Qed.
Theorem eval_attempt_keeps_log e : forall mode check s n log v,
  In v log -> In v (attempt_log (eval_attempt mode check s e n log)).
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2]; intros mode check s n log v H; simpl.
  - exact H.
  - destruct (get_local x (gamma (freeze s))); [apply read_attempt_keeps_log|]; auto.
  - pose proof (IH mode check s n log v H) as K.
    destruct (eval_attempt mode check s e n log) as [a|]; simpl in *; auto using read_attempt_keeps_log.
  - pose proof (IH mode check s n log v H) as K.
    destruct (eval_attempt mode check s e n log); exact K.
  - pose proof (IH1 mode check s n log v H) as K.
    destruct (eval_attempt mode check s e1 n log) as [a|]; simpl in *; [|exact K].
    pose proof (IH2 mode check (output_state a) (next_symbol a) (output_log a) v K) as R.
    destruct (eval_attempt mode check (output_state a) e2 (next_symbol a) (output_log a)); exact R.
Qed.
Lemma eval_attempt_success e mode check s n log out :
  eval_attempt mode check s e n log = Done out -> eval_step mode check s e n log = Some out.
Proof. intro H; rewrite <- erase_eval_attempt,H; reflexivity. Qed.
