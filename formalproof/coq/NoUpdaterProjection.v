From Coq Require Import List.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes WriteCPS Expressions EvalTrace ConditionalEval BranchCPS.
Import ListNotations.

(* These lemmas justify forgetting NL, not copying obsolete NL after a write.
   The trusted symbolic transition and all its VC obligations remain required. *)
Definition forget_live_nl (s : state) := with_eta s [].

Theorem forget_live_nl_sound pred nl rho after w :
  symbolic_models pred rho (freeze after) w ->
  models pred nl rho (forget_live_nl after) w.
Proof.
  intro Symbolic; apply reattach_updated_nl; [exact Symbolic | constructor].
Qed.

Theorem forget_live_nl_keeps_components s :
  isHybrid (freeze (forget_live_nl s)) = isHybrid (freeze s) /\
  h (freeze (forget_live_nl s)) = h (freeze s) /\
  hopt (freeze (forget_live_nl s)) = hopt (freeze s) /\
  gamma (freeze (forget_live_nl s)) = gamma (freeze s) /\
  pi (freeze (forget_live_nl s)) = pi (freeze s) /\
  vcs (forget_live_nl s) = vcs s.
Proof. repeat split; reflexivity. Qed.

Definition no_write_updater : write_updater := fun _ _ _ _ => [].
Theorem no_write_updater_sound pred nl :
  write_updater_sound pred nl no_write_updater.
Proof. intros code before event after rho w w' Before Write After; constructor. Qed.

(* Branch selection occurs AFTER expression evaluation. The same-world
   premise deliberately excludes evaluating calls, writes and scope exits. *)
Theorem branch_selection_keeps_nl pred nl rho before after w :
  models pred nl rho before w ->
  symbolic_models pred rho (freeze after) w ->
  models pred nl rho (with_eta after (eta (freeze before))) w.
Proof.
  intros [_ [_ [_ [_ NL]]]] Symbolic.
  apply reattach_updated_nl; assumption.
Qed.

Theorem stale_nl_is_not_restorable pred nl rho before after w :
  (exists atom, In atom (eta (freeze before)) /\ ~ nl_holds nl rho atom w) ->
  ~ models pred nl rho (with_eta after (eta (freeze before))) w.
Proof.
  intros [atom [Member Invalid]] [_ [_ [_ [_ NL]]]].
  apply Invalid; rewrite Forall_forall in NL; exact (NL atom Member).
Qed.

Print Assumptions forget_live_nl_sound.
Print Assumptions forget_live_nl_keeps_components.
Print Assumptions no_write_updater_sound.
Print Assumptions branch_selection_keeps_nl.
Print Assumptions stale_nl_is_not_restorable.

(* Executing an expression in this grammar only reads its world. Fresh
   logical symbols and observations are representation growth, not allocation
   or a memory update. Calls/volatile/creation require a different interface. *)
Lemma mode_read_retains_current_nl mode check s a T n log s' t log' :
  mode_read_step mode check s a T n log = Some (s',t,log') ->
  eta (freeze s') = eta (freeze s).
Proof.
  unfold mode_read_step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s)));
    [intro E; inversion E; reflexivity|].
  destruct (lookup check (pi (freeze s)) a T (hopt (freeze s)));
    [intro E; inversion E; reflexivity|].
  destruct (isHybrid (freeze s)); [|discriminate].
  destruct mode; intro E; inversion E; reflexivity.
Qed.

Lemma read_answer_retains_current_nl mode check s a T n log out :
  read_answer mode check s a T n log = Some out ->
  eta (freeze (output_state out)) = eta (freeze s).
Proof.
  unfold read_answer.
  destruct (mode_read_step mode check s a T n log) as [[[s' t] log']|] eqn:Step;
    [|discriminate]. intro E; inversion E; subst; cbn.
  eapply mode_read_retains_current_nl; exact Step.
Qed.

Theorem eval_retains_current_nl e : forall mode check s n log out,
  eval_step mode check s e n log = Some out ->
  eta (freeze (output_state out)) = eta (freeze s).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb];
    intros mode check s n log out Step; cbn in Step.
  - inversion Step; reflexivity.
  - destruct (get_local x (gamma (freeze s))); [|discriminate].
    eapply read_answer_retains_current_nl; exact Step.
  - destruct (eval_step mode check s e n log) as [a|] eqn:Inner; [|discriminate].
    transitivity (eta (freeze (output_state a))).
    + eapply read_answer_retains_current_nl; exact Step.
    + eapply IH; exact Inner.
  - destruct (eval_step mode check s e n log) as [a|] eqn:Inner; [|discriminate].
    inversion Step; subst; cbn; eapply IH; exact Inner.
  - destruct (eval_step mode check s a n log) as [left|] eqn:Left; [|discriminate].
    destruct (eval_step mode check (output_state left) b (next_symbol left) (output_log left))
      as [right|] eqn:Right; [|discriminate].
    inversion Step; subst; cbn; transitivity (eta (freeze (output_state left))).
    + eapply IHb; exact Right.
    + eapply IHa; exact Left.
Qed.

Theorem read_only_eval_needs_no_nl_oracle e pred nl rho check s w n log out :
  symcheck_sound check -> models pred nl rho s w -> bounded_state n s ->
  below n (expr_vars e) -> eval_step Executing check s e n log = Some out ->
  log_valid pred nl (output_log out) ->
  exists rho', agrees_below n rho rho' /\ models pred nl rho' (output_state out) w /\
    evaluates rho w e (denote rho' (output_value out)) /\
    eta (freeze (output_state out)) = eta (freeze s).
Proof.
  intros Sound Model Bound Vars Step Valid.
  destruct (@eval_sound e pred nl rho Executing check s w n log out
    Sound Model Bound Vars ltac:(discriminate) Step Valid) as [rho' [Agree [After Value]]].
  exists rho'; split; [exact Agree|]. split; [exact After|]. split; [exact Value|].
  eapply eval_retains_current_nl; exact Step.
Qed.

Theorem readonly_keeps_every_incoming_vc e mode check s n log out vc :
  eval_step mode check s e n log = Some out -> In vc log -> In vc (output_log out).
Proof. intros Step Member; exact (@eval_log_extends e mode check s n log out Step vc Member). Qed.

Theorem readonly_cannot_hide_invalid_incoming_vc e mode check s n log out pred nl vc :
  eval_step mode check s e n log = Some out -> In vc log ->
  ~ vc_valid pred nl vc -> ~ log_valid pred nl (output_log out).
Proof.
  intros Step Member Invalid Valid; apply Invalid.
  unfold log_valid in Valid; apply Forall_forall with (x:=vc) in Valid; [exact Valid|].
  eapply readonly_keeps_every_incoming_vc; eauto.
Qed.

Theorem readonly_conditional_keeps_all_obligations e mode check s n log K vc :
  kont_keeps_log K -> In vc log -> In vc (snd (ceval mode check s e n log K)).
Proof. intros Keep Member; exact (@ceval_keeps_log e mode check s n log K Keep vc Member). Qed.

Print Assumptions mode_read_retains_current_nl.
Print Assumptions read_answer_retains_current_nl.
Print Assumptions eval_retains_current_nl.
Print Assumptions read_only_eval_needs_no_nl_oracle.
Print Assumptions readonly_keeps_every_incoming_vc.
Print Assumptions readonly_cannot_hide_invalid_incoming_vc.
Print Assumptions readonly_conditional_keeps_all_obligations.

(* A pure partial checkpoint in the SAME world adds its declared NL only
   under a VC from the original PRE. Stable NL is a conjunction/frame, not
   a second owned heap. The native guard must establish unchanged bindings
   and resources; byte/printer equality is not assumed to prove that fact. *)
Definition nl_assertion_state before added :=
  with_mode (with_eta before (eta (freeze before) ++ added)) true.
Definition nl_assertion_vc nl before loc added :=
  HVC loc (freeze before) (fun rho w => Forall (fun atom => nl_holds nl rho atom w) added).
Definition nl_assertion_step nl before loc added log (Q : continuation) :=
  let checked := State (freeze before) (nl_assertion_vc nl before loc added :: vcs before) in
  Q (nl_assertion_state checked added) (nl_assertion_vc nl before loc added :: log).

Theorem nl_assertion_keeps_symbolic_components before added :
  h (freeze (nl_assertion_state before added)) = h (freeze before) /\
  hopt (freeze (nl_assertion_state before added)) = hopt (freeze before) /\
  gamma (freeze (nl_assertion_state before added)) = gamma (freeze before) /\
  pi (freeze (nl_assertion_state before added)) = pi (freeze before) /\
  vcs (nl_assertion_state before added) = vcs before.
Proof. repeat split; reflexivity. Qed.

Theorem nl_assertion_keeps_old_clauses before added atom :
  In atom (eta (freeze before)) -> In atom (eta (freeze (nl_assertion_state before added))).
Proof. cbn; intro Member; apply in_or_app; auto. Qed.

Theorem nl_assertion_vc_has_original_pre nl before loc added :
  antecedent (nl_assertion_vc nl before loc added) = freeze before.
Proof. reflexivity. Qed.

Theorem nl_assertion_state_sound pred nl rho before added loc w :
  models pred nl rho before w -> vc_valid pred nl (nl_assertion_vc nl before loc added) ->
  models pred nl rho (nl_assertion_state before added) w.
Proof.
  intros Model Valid; unfold nl_assertion_state; apply mode_does_not_change_meaning.
  apply reattach_updated_nl.
  - unfold symbolic_models, models, snapshot_models in *; tauto.
  - apply Forall_app; split.
    + exact (proj2 (proj2 (proj2 (proj2 Model)))).
    + apply (Valid rho w Model).
Qed.

Theorem nl_assertion_step_keeps_input_vcs nl before loc added log Q :
  preserves_log Q -> forall vc, In vc log ->
  In vc (snd (nl_assertion_step nl before loc added log Q)).
Proof. intros Keep vc Member; unfold nl_assertion_step; apply Keep; cbn; auto. Qed.

Theorem nl_assertion_step_keeps_its_own_vc nl before loc added log Q :
  preserves_log Q -> In (nl_assertion_vc nl before loc added)
    (snd (nl_assertion_step nl before loc added log Q)).
Proof. intro Keep; unfold nl_assertion_step; apply Keep; cbn; auto. Qed.

Theorem nl_assertion_new_fact_needs_original_evidence pred nl rho before loc added log Q w :
  preserves_log Q -> models pred nl rho before w ->
  log_valid pred nl (snd (nl_assertion_step nl before loc added log Q)) ->
  Forall (fun atom => nl_holds nl rho atom w) added.
Proof.
  intros Keep Model Valid.
  apply Forall_forall with (x:=nl_assertion_vc nl before loc added) in Valid.
  - exact (Valid rho w Model).
  - apply nl_assertion_step_keeps_its_own_vc; exact Keep.
Qed.

Theorem nl_assertion_cannot_self_justify_false_fact pred nl rho before loc added log Q w :
  preserves_log Q -> models pred nl rho before w ->
  (exists atom, In atom added /\ ~ nl_holds nl rho atom w) ->
  ~ log_valid pred nl (snd (nl_assertion_step nl before loc added log Q)).
Proof.
  intros Keep Model [atom [Member Invalid]] Valid; apply Invalid.
  pose proof (@nl_assertion_new_fact_needs_original_evidence pred nl rho before loc added log Q w
    Keep Model Valid) as Facts.
  rewrite Forall_forall in Facts; exact (Facts atom Member).
Qed.

Print Assumptions nl_assertion_keeps_symbolic_components.
Print Assumptions nl_assertion_keeps_old_clauses.
Print Assumptions nl_assertion_vc_has_original_pre.
Print Assumptions nl_assertion_state_sound.
Print Assumptions nl_assertion_step_keeps_input_vcs.
Print Assumptions nl_assertion_step_keeps_its_own_vc.
Print Assumptions nl_assertion_new_fact_needs_original_evidence.
Print Assumptions nl_assertion_cannot_self_justify_false_fact.
