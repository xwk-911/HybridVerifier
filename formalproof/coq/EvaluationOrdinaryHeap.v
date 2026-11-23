From Coq Require Import List Bool.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions EvalTrace BranchCPS ConditionalEval PredicateConsume HeapWellFormed AssignmentCPS.
Import ListNotations.
Set Implicit Arguments.
Lemma mode_read_ordinary_heap mode check s a T n log out t final :
 mode_read_step mode check s a T n log=Some(out,t,final) ->h(freeze out)=h(freeze s).
Proof.
 unfold mode_read_step; destruct(lookup check(pi(freeze s))a T(h(freeze s)));
 [intro E; inversion E; reflexivity|].
 destruct(lookup check(pi(freeze s))a T(hopt(freeze s))); [intro E; inversion E; reflexivity|].
 destruct(isHybrid(freeze s)); [|discriminate].
 destruct mode; cbn; intro E; inversion E; reflexivity.
Qed.
Lemma read_answer_ordinary_heap mode check s a T n log out :
 read_answer mode check s a T n log=Some out ->h(freeze(output_state out))=h(freeze s).
Proof.
 unfold read_answer; destruct(mode_read_step mode check s a T n log)as[[[s' t]log']|]eqn:E; [|discriminate].
 intro Step; inversion Step; subst; cbn; eapply mode_read_ordinary_heap; exact E.
Qed.
Theorem eval_step_ordinary_heap e :forall mode check s n log out,
 eval_step mode check s e n log=Some out ->h(freeze(output_state out))=h(freeze s).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros mode check s n log out Step; cbn in Step.
 - inversion Step; reflexivity.
 - destruct(get_local x(gamma(freeze s))); [eapply read_answer_ordinary_heap; exact Step|discriminate].
 - destruct(eval_step mode check s e n log)as[a|]eqn:E; [|discriminate].
   rewrite(@read_answer_ordinary_heap mode check(output_state a)(output_value a)T(next_symbol a)(output_log a)out Step).
   eapply IH; exact E.
 - destruct(eval_step mode check s e n log)as[a|]eqn:E; [|discriminate].
   inversion Step; subst; cbn; eapply IH; exact E.
 - destruct(eval_step mode check s a n log)as[a'|]eqn:Ea; [|discriminate].
   destruct(eval_step mode check(output_state a')b(next_symbol a')(output_log a'))as[b'|]eqn:Eb; [|discriminate].
   inversion Step; subst; cbn; rewrite(IHb _ _ _ _ _ _ Eb); eapply IHa; exact Ea.
Qed.
(* This equality covers every invoked continuation, including failing paths.
   It needs neither a correct solver nor a valid verification log. *)
Theorem ceval_only_calls_same_heap e :forall mode check s n log K K',
 (forall out,h(freeze(output_state out))=h(freeze s) ->K out=K' out) ->
 ceval mode check s e n log K=ceval mode check s e n log K'.
Proof.
 induction e as[a|g IHg y IHy f IHf|op a IH|op a IHa b IHb|a IH T]; intros mode check s n log K K' Agree; cbn.
 - destruct(eval_attempt mode check s a n log)as[out|failed]eqn:E; [|reflexivity].
   apply Agree; eapply eval_step_ordinary_heap,eval_attempt_success; exact E.
 - apply IHg; intros out Heap; apply branch_arms_ext; intros l.
   + apply IHy; intros out' Heap'; apply Agree; cbn in Heap'; congruence.
   + apply IHf; intros out' Heap'; apply Agree; cbn in Heap'; congruence.
 - apply IH; intros out Heap; apply Agree; exact Heap.
 - apply IHa; intros out Heap; apply IHb; intros out' Heap'; apply Agree; cbn; congruence.
 - apply IH; intros out Heap.
   destruct(read_attempt mode check(output_state out)(output_value out)T(next_symbol out)(output_log out))as[out'|failed]eqn:E; [|reflexivity].
   apply Agree; rewrite(@read_answer_ordinary_heap mode check(output_state out)(output_value out)T(next_symbol out)(output_log out)out'
     (@read_attempt_success mode check(output_state out)(output_value out)T(next_symbol out)(output_log out)out' E)); exact Heap.
Qed.
Theorem addr_only_calls_same_heap check s l n log K K' :
 (forall out,h(freeze(output_state out))=h(freeze s) ->K out=K' out) ->
 addr_cps check s l n log K=addr_cps check s l n log K'.
Proof.
 revert s n log K K'; induction l as[x|receiver|base IH field|base index op]; intros s n log K K' Agree; cbn.
 - destruct(get_local x(gamma(freeze s))); [apply Agree|]; reflexivity.
 - apply ceval_only_calls_same_heap; exact Agree.
 - apply IH; intros out Heap; apply Agree; exact Heap.
 - apply ceval_only_calls_same_heap; intros a HeapA; apply ceval_only_calls_same_heap; intros b HeapB.
   apply Agree; cbn; congruence.
Qed.
