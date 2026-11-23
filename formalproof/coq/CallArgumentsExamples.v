From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume CallArguments SourceExamples.
Import ListNotations.
Definition argument_read := CRead (CAtom (EValue (Sym 0))) 0.
Definition arguments_example := [argument_read;argument_read].
Definition second_argument_vc := HVC 0 (freeze read_output) (read_access (Sym 0) 0).
Definition arguments_log := [second_argument_vc;read_generated_vc].
Definition arguments_output := add_optimistic (State (freeze read_output) arguments_log) (Sym 0) 0 (Sym 2).
Example arguments_exact_output (K : arguments_kont) :
  eval_arguments no_solver entry arguments_example 1 [] K =
    K arguments_output [Sym 1;Sym 2] 3 arguments_log.
Proof. reflexivity. Qed.
Lemma arguments_log_valid : log_valid no_pred read_nl arguments_log.
Proof.
  constructor; [|constructor; [exact read_generated_vc_valid|constructor]].
  intros rho w [_ [_ [_ [_ NL]]]]. inversion NL; subst; assumption.
Qed.
Theorem arguments_example_sound : exists rho' out ts next local_log after_log,
  agrees_below 1 rho_entry rho' /\ 1<=next /\ bounded_state next out /\ below next (terms_vars ts) /\
  models no_pred read_nl rho' out w_entry /\ heap_wf (freeze out) /\
  arguments_evaluate rho_entry w_entry arguments_example (terms_denote rho' ts) /\
  pass_arm out local_log = (true,after_log) /\ log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl after_log.
Proof.
  eapply (@eval_arguments_sound arguments_example no_pred read_nl rho_entry no_solver entry w_entry 1 []
    (fun out _ _ log => pass_arm out log) arguments_log).
  - exact no_solver_sound.
  - exact entry_models.
  - split; [constructor|discriminate].
  - intros x H; cbn in H; destruct H as [<-|[<-|[]]]; lia.
  - intros x H; cbn in H; destruct H as [<-|[<-|[]]]; lia.
  - intros s ts n log v H; exact H.
  - reflexivity.
  - exact arguments_log_valid.
Qed.
Example arguments_concrete_values : arguments_evaluate rho_entry w_entry arguments_example [7;7].
Proof.
  constructor.
  - econstructor; [constructor; constructor|reflexivity|discriminate|reflexivity].
  - constructor; [|constructor].
    econstructor; [constructor; constructor|reflexivity|discriminate|reflexivity].
Qed.
Example argument_names_are_not_reused :
  hopt (freeze arguments_output) =
    [Storage (Cell (Sym 0) 0 (Some (Sym 2)));Storage (Cell (Sym 0) 0 (Some (Sym 1)))].
Proof. reflexivity. Qed.
