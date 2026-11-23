From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions EvalTrace BranchCPS ConditionalEval.
Import ListNotations.

(* A read whose permission is described only by a bound NL atom. The concrete
   NL denotation entails the generated VC. This is not an oracle that blindly
   accepts VCs; validity is proved from the frozen source state. *)
Definition no_pred : pred_interpretation := fun _ _ => emp.
Definition read_nl : nl_interpretation := fun _ args w =>
  match args with
  | [a] => wperm w a /\ a <> 0 /\ exists v, wmem w a = Some (0,Some v)
  | _ => False
  end.
Definition entry := State
  (Snapshot true [NLAtom 0 [Sym 0]] [] [] [(3,Sym 0)] []) [].
Definition no_solver : symcheck := fun _ _ => false.
Lemma no_solver_sound : symcheck_sound no_solver.
Proof. intros ps P H; discriminate. Qed.
Definition rho_entry : valuation := fun x => if Nat.eq_dec x 0 then 1 else 0.
Definition m_entry : memory := fun a => if Nat.eq_dec a 1 then Some (0,Some 7) else None.
Definition w_entry := World m_entry (fun a => a = 1)
  (fun x => if Nat.eq_dec x 3 then Some 1 else None).
Lemma entry_models : models no_pred read_nl rho_entry entry w_entry.
Proof.
  unfold models, snapshot_models, entry; simpl.
  split.
  - exists (fun _ => False); split; [intros a H; contradiction|intros a H; contradiction].
  - split; [constructor|]. split.
    + constructor; [reflexivity|constructor].
    + split; [constructor|]. constructor; [|constructor].
      unfold nl_holds, read_nl, terms_denote, rho_entry; simpl.
      repeat split; auto. exists 7; reflexivity.
Qed.
Definition read_generated_vc := HVC 0 (freeze entry) (read_access (Sym 0) 0).
Lemma read_generated_vc_valid : vc_valid no_pred read_nl read_generated_vc.
Proof.
  intros rho w [_ [_ [_ [_ N]]]].
  inversion N as [|? ? H _]; subst.
  exact H.
Qed.
Definition read_output := add_optimistic
  (State (freeze entry) [read_generated_vc]) (Sym 0) 0 (Sym 1).
Example source_read_step : read_step no_solver entry (Sym 0) 0 1 [] =
  Some (read_output,Sym 1,[read_generated_vc]).
Proof. reflexivity. Qed.
Theorem source_read_preserves_full_state : exists rho',
  agree_on (snapshot_vars (freeze entry) ++ term_vars (Sym 0)) rho_entry rho' /\
  models no_pred read_nl rho' read_output w_entry /\
  models_cell rho' (wmem w_entry) (wperm w_entry) (Cell (Sym 0) 0 (Some (Sym 1))).
Proof.
  eapply (@read_step_sound no_pred read_nl rho_entry entry w_entry no_solver (Sym 0) 0 1 [] read_output (Sym 1) [read_generated_vc]).
  - exact no_solver_sound.
  - exact entry_models.
  - cbn. intuition discriminate.
  - exact source_read_step.
  - constructor; [exact read_generated_vc_valid|constructor].
Qed.
Example source_mode_independent_of_eta :
  isHybrid (freeze (with_eta entry [])) = true.
Proof. reflexivity. Qed.

(* In the same example, dropping the NL premise makes the read VC invalid:
   an empty memory is then a model of the frozen snapshot. *)
Definition empty_world := World (fun _ => None) (fun _ => False) (fun _ => Some 1).
Theorem deleting_nl_does_not_prove_the_old_read :
  ~ vc_valid no_pred read_nl (HVC 0 (freeze (with_eta entry [])) (read_access (Sym 0) 0)).
Proof.
  intro V.
  assert (models no_pred read_nl rho_entry (with_eta entry []) empty_world) as M.
  { unfold models, snapshot_models; simpl.
    split.
    - exists (fun _ => False); split; [intros a H; contradiction|intros a H; contradiction].
    - split; [constructor|]. split.
      + constructor; [reflexivity|constructor].
      + split; constructor. }
  specialize (V rho_entry empty_world M).
  destruct V as [H _]; exact H.
Qed.


Definition two_reads := EBinary Nat.add (ERead (EValue (Lit 1)) 0) (ERead (EValue (Lit 2)) 0).
Example consuming_reads_use_distinct_symbols : exists out,
  eval_step Consuming no_solver entry two_reads 1 [] = Some out /\
  output_value out = Binary Nat.add (Sym 1) (Sym 2) /\ next_symbol out = 3 /\
  freeze (output_state out) = freeze entry.
Proof. eexists; split; [reflexivity|]. repeat split; reflexivity. Qed.

Definition pass_arm : continuation := fun _ log => (true,log).
Definition fail_arm : continuation := fun _ log => (false,log).
Lemma pass_arm_preserves : preserves_log pass_arm.
Proof. intros s log v H; exact H. Qed.
Lemma fail_arm_preserves : preserves_log fail_arm.
Proof. intros s log v H; exact H. Qed.
Definition failed_true_branch := BranchCPS.branch no_solver entry sprop_true fail_arm pass_arm [].
Example failed_true_branch_returns_conditional_success : fst failed_true_branch = true.
Proof. reflexivity. Qed.
Theorem failed_true_branch_has_invalid_vc :
  ~ log_valid no_pred read_nl (snd failed_true_branch).
Proof.
  intro Valid.
  assert (BranchCPS.branch no_solver entry sprop_true fail_arm pass_arm [] =
    (true,snd failed_true_branch)) as E by reflexivity.
  destruct (@branch_true_sound no_pred read_nl rho_entry entry w_entry no_solver sprop_true
    fail_arm pass_arm [] (snd failed_true_branch) no_solver_sound entry_models I
    pass_arm_preserves E Valid) as [log [F _]]. discriminate F.
Qed.
Definition failed_false_branch := BranchCPS.branch no_solver entry sprop_true pass_arm fail_arm [].
Theorem failed_unreachable_branch_vc_valid :
  fst failed_false_branch = true /\ log_valid no_pred read_nl (snd failed_false_branch).
Proof. split; [reflexivity|]. constructor; [intros rho w _; exact I|constructor]. Qed.


(* Failure must not discard obligations already emitted by an earlier operand. *)
Definition fail_after_read :=
  EBinary Nat.add (ERead (EValue (Sym 0)) 0) (ELocal 99 0).
Example failed_expression_keeps_earlier_vc :
  eval_attempt Executing no_solver entry fail_after_read 1 [] =
    Failed [read_generated_vc].
Proof. reflexivity. Qed.

Definition finish_eval : kont := fun out => (true,output_log out).
Lemma finish_eval_keeps_log : kont_keeps_log finish_eval.
Proof. intros out v H; exact H. Qed.
Definition lit n := CAtom (EValue (Lit n)).
Definition conditional_42 :=
  CBinary Nat.add (lit 2) (CIf (lit 1) (lit 40) (CAtom (ELocal 99 0))).
Definition conditional_42_result :=
  ceval Executing no_solver entry conditional_42 1 [] finish_eval.
Example conditional_42_runs : fst conditional_42_result = true.
Proof. reflexivity. Qed.
Lemma conditional_42_log_valid : log_valid no_pred read_nl (snd conditional_42_result).
Proof.
  constructor; [|constructor]. intros rho w M. cbn. discriminate.
Qed.
Lemma entry_bounded : bounded_state 1 entry.
Proof. unfold bounded_state,below; cbn; intros x H; intuition subst; lia. Qed.
Theorem source_conditional_42_sound :
  source_result no_pred read_nl rho_entry w_entry 1 conditional_42 finish_eval.
Proof.
  eapply (@ceval_sound conditional_42 no_pred read_nl rho_entry Executing no_solver
    entry w_entry 1 [] finish_eval (snd conditional_42_result)).
  - exact no_solver_sound.
  - exact entry_models.
  - exact entry_bounded.
  - intros x H; contradiction.
  - discriminate.
  - exact finish_eval_keeps_log.
  - reflexivity.
  - exact conditional_42_log_valid.
Qed.
Example conditional_42_concrete : cevaluates rho_entry w_entry conditional_42 42.
Proof.
  change (cevaluates rho_entry w_entry conditional_42 (Nat.add 2 40)).
  apply CE_binary.
  - constructor; constructor.
  - eapply CE_if_true with (b:=1); [constructor; constructor|discriminate|constructor; constructor].
Qed.
Theorem source_conditional_returns_42 : exists rho out log,
  models no_pred read_nl rho (output_state out) w_entry /\
  denote rho (output_value out) = 42 /\
  finish_eval out = (true,log) /\ log_valid no_pred read_nl log.
Proof.
  destruct source_conditional_42_sound as [rho [out [log [_ [_ [_ [_ [M [E [R V]]]]]]]]]].
  exists rho,out,log; split; [exact M|]. split; [|split; assumption].
  eapply cevaluates_deterministic; [exact E|exact conditional_42_concrete].
Qed.

(* A short-circuit expression must not perform the null load on its dead arm.
   The symbolic executor does visit that arm with no_solver; its VC is vacuous
   because the frozen path condition is false. *)
Definition short_null := short_and (lit 0) (CRead (lit 0) 0).
Definition short_null_result := ceval Executing no_solver entry short_null 1 [] finish_eval.
Example short_null_runs : fst short_null_result = true.
Proof. reflexivity. Qed.
Lemma short_null_log_valid : log_valid no_pred read_nl (snd short_null_result).
Proof.
  constructor; [|constructor]. intros rho w [_ [_ [_ [P _]]]].
  inversion P as [|? ? FalseGuard _]. cbn in FalseGuard. contradiction.
Qed.
Example short_null_concrete : cevaluates rho_entry w_entry short_null 0.
Proof. eapply CE_if_false; constructor; constructor. Qed.
Theorem source_short_circuit_sound :
  source_result no_pred read_nl rho_entry w_entry 1 short_null finish_eval.
Proof.
  eapply (@ceval_sound short_null no_pred read_nl rho_entry Executing no_solver
    entry w_entry 1 [] finish_eval (snd short_null_result)).
  - exact no_solver_sound.
  - exact entry_models.
  - exact entry_bounded.
  - intros x H; contradiction.
  - discriminate.
  - exact finish_eval_keeps_log.
  - reflexivity.
  - exact short_null_log_valid.
Qed.

Definition live_null := short_and (lit 1) (CRead (lit 0) 0).
Definition live_null_result := ceval Executing no_solver entry live_null 1 [] finish_eval.
Example live_null_symbolically_continues : fst live_null_result = true.
Proof. reflexivity. Qed.
Theorem live_null_has_invalid_vc : ~ log_valid no_pred read_nl (snd live_null_result).
Proof.
  intro V.
  assert (source_result no_pred read_nl rho_entry w_entry 1 live_null finish_eval) as Result.
  { eapply (@ceval_sound live_null no_pred read_nl rho_entry Executing no_solver
      entry w_entry 1 [] finish_eval (snd live_null_result)).
    - exact no_solver_sound.
    - exact entry_models.
    - exact entry_bounded.
    - intros x H; contradiction.
    - discriminate.
    - exact finish_eval_keeps_log.
    - reflexivity.
    - exact V. }
  destruct Result as [rho [out [log [_ [_ [_ [_ [_ [E _]]]]]]]]].
  assert (cevaluates rho_entry w_entry (lit 1) 1) as One by (constructor; constructor).
  destruct (@if_true_framed rho_entry w_entry (lit 1)
    (CUnary truth_value (CRead (lit 0) 0)) (lit 0) 1 (ex_intro _ _ E) One ltac:(discriminate)) as [v Read].
  inversion Read; subst.
  match goal with H : cevaluates _ _ (CRead _ _) _ |- _ => inversion H; subst end.
  assert (cevaluates rho_entry w_entry (lit 0) 0) as Zero by (constructor; constructor).
  match goal with H : cevaluates _ _ (lit 0) ?a |- _ =>
    assert (a = 0) by (eapply cevaluates_deterministic; [exact H|exact Zero]); subst a end.
  contradiction.
Qed.
