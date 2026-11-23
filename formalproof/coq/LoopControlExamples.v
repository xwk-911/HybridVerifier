From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions BranchCPS
  ConditionalEval LoopControl SourceExamples.
Import ListNotations.
Definition failed_body : log_attempt := fun log => (false,log).
Definition passed_after : log_attempt := fun log => (true,log).
Definition zero_guard := CAtom (EValue (Lit 0)).
Definition one_guard := CAtom (EValue (Lit 1)).
Definition loop_recovery guard := HVC 6 (freeze entry) (loop_exit_goal guard).
Example failed_body_may_be_recovered :
  loop_checks entry 6 zero_guard failed_body passed_after []=(true,[loop_recovery zero_guard]).
Proof. reflexivity. Qed.
Lemma skipped_loop_obligation_valid : log_valid no_pred read_nl [loop_recovery zero_guard].
Proof. constructor; [intros rho w M; constructor; constructor|constructor]. Qed.
Example true_entry_still_records_the_failed_body_check :
  loop_checks entry 6 one_guard failed_body passed_after []=(true,[loop_recovery one_guard]).
Proof. reflexivity. Qed.
Theorem cannot_validate_a_reachable_unproved_loop_body :
  ~log_valid no_pred read_nl [loop_recovery one_guard].
Proof.
  intro Valid; inversion Valid as [|? ? First Rest]; subst.
  pose proof (First rho_entry w_entry entry_models) as Zero.
  assert (cevaluates rho_entry w_entry one_guard 1) as One by (constructor; constructor).
  pose proof (@cevaluates_deterministic rho_entry w_entry one_guard 1 One 0 Zero); discriminate.
Qed.
Example precise_entry_requires_both_proofs :
  combine_loop (with_mode entry false) 6 zero_guard false true []=(false,[]).
Proof. reflexivity. Qed.
Example an_after_failure_is_never_recovered :
  combine_loop entry 6 one_guard true false []=(false,[]) /\
  combine_loop entry 6 zero_guard false false []=(false,[]).
Proof. split; reflexivity. Qed.
Example even_failed_body_vcs_are_retained oldvc :
  loop_checks entry 6 zero_guard (fun log=>(false,oldvc::log)) passed_after []=
    (true,[loop_recovery zero_guard;oldvc]).
Proof. reflexivity. Qed.
Definition invalid_guard := CRead (CAtom (EValue (Lit 0))) 0.
Theorem invalid_guard_is_not_a_false_guard :
  ~log_valid no_pred read_nl [loop_recovery invalid_guard].
Proof.
  intro Valid; inversion Valid as [|? ? First Rest]; subst.
  pose proof (First rho_entry w_entry entry_models) as Guard.
  change (cevaluates rho_entry w_entry invalid_guard 0) in Guard.
  inversion Guard; subst.
  match goal with H : cevaluates _ _ (CAtom (EValue (Lit 0))) ?p |- _ =>
    assert (p=0) by (eapply cevaluates_deterministic; [exact H|constructor; constructor])
  end; contradiction.
Qed.
