From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume ResourceProduction ProduceCPS ProductionBinders ProductionBounds Expand ExpandProduce SourceExamples.
Import ListNotations.
Definition eq_value (a b : nat) := if Nat.eqb a b then 1 else 0.
Definition local_pointer := Storage (Cell (Lit 1) 0 (Some (Lit 2))).
Definition expand_entry := State (Snapshot false [] [local_pointer] [] [(0,Lit 1)] []) [].
Definition expand_memory : memory := fun a => if Nat.eq_dec a 1 then Some (0,Some 2)
  else if Nat.eq_dec a 2 then Some (0,Some 9) else None.
Definition expand_world := World expand_memory (fun a => a=1 \/ a=2) (fun _ => Some 1).
Definition zero_rho : valuation := fun _ => 0.
Definition shared_read := ERead (ELocal 0 0) 0.
Definition repeated_read := EBinary eq_value shared_read shared_read.
Definition expected_expansion := Expansion (Binary eq_value (Sym 0) (Sym 0)) 1
  [Storage (Cell (Lit 2) 0 (Some (Sym 0)))].
Example reused_local_and_new_value : expand_expr no_solver expand_entry repeated_read 0 = Some expected_expansion.
Proof. reflexivity. Qed.
Example only_one_implicit_resource : length (expanded_delta expected_expansion) = 1.
Proof. reflexivity. Qed.
Lemma expand_old_heap : heap_meaning no_pred zero_rho (h (freeze expand_entry))
  (wmem expand_world) (fun a => a=1).
Proof.
  exists (fun a => a=1),(fun _ => False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a F; contradiction.
Qed.
Lemma expand_entry_models : models no_pred read_nl zero_rho expand_entry expand_world.
Proof.
  split; [exists (fun a => a=1); split; [intros a H; left; exact H|exact expand_old_heap]|].
  split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Lemma expansion_has_sl_witness : expanded_pure_meaning no_pred zero_rho 0 expected_expansion
  (wmem expand_world) (fun a => a=2).
Proof.
  exists (fun _ => 9); split; [intros x H; lia|]. split; [|discriminate].
  exists (fun a => a=2),(fun _ => False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a F; contradiction.
Qed.
Example expand_pure_runs : expand_pure no_solver expand_entry repeated_read 0 []
  (fun next _ log => (Nat.eqb next 1,log)) = (true,[]).
Proof. reflexivity. Qed.
Theorem shared_implicit_read_sound : exists rho' s',
  agrees_below 0 zero_rho rho' /\ 0 <= expanded_next expected_expansion /\
  bounded_state (expanded_next expected_expansion) s' /\ models no_pred read_nl rho' s' expand_world /\
  heap_wf (freeze s') /\ evaluates zero_rho expand_world repeated_read (denote rho' (expanded_value expected_expansion)) /\
  denote rho' (expanded_value expected_expansion) <> 0 /\ hopt (freeze s') = hopt (freeze expand_entry) /\
  (Nat.eqb (expanded_next expected_expansion) 1, @nil hybrid_vc) = (true,[]) /\ log_valid no_pred read_nl [].
Proof.
  eapply (@expand_pure_sound no_pred read_nl zero_rho no_solver expand_entry expand_world repeated_read 0
    expected_expansion (fun a => a=1) (fun a => a=2) [] (fun next _ log => (Nat.eqb next 1,log)) []).
  - exact no_solver_sound.
  - exact expand_entry_models.
  - split; [constructor|auto].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact expand_old_heap.
  - intros a H; left; exact H.
  - exact reused_local_and_new_value.
  - exact expansion_has_sl_witness.
  - intros a H; right; exact H.
  - intros a H2 H1; congruence.
  - intros next s log v H; exact H.
  - exact expand_pure_runs.
  - constructor.
Qed.

(* Distinct surface addresses may denote the same location. Raw expression
   truth alone does not imply the elaborated SEPARATING resource assertion. *)
Definition alias_rho : valuation := fun _ => 1.
Definition alias_world := World (fun a => if Nat.eq_dec a 1 then Some (0,Some 7) else None)
  (fun a => a=1) (fun _ => None).
Definition empty_expand_entry := State (Snapshot false [] [] [] [] []) [].
Definition alias_expression := EBinary eq_value (ERead (EValue (Sym 0)) 0) (ERead (EValue (Sym 1)) 0).
Definition alias_expansion := Expansion (Binary eq_value (Sym 2) (Sym 3)) 4
  [Storage (Cell (Sym 1) 0 (Some (Sym 3)));Storage (Cell (Sym 0) 0 (Some (Sym 2)))].
Example alias_expands_separately : expand_expr no_solver empty_expand_entry alias_expression 2 = Some alias_expansion.
Proof. reflexivity. Qed.
Lemma aliased_raw_expression_true : evaluates alias_rho alias_world alias_expression 1.
Proof.
  change (evaluates alias_rho alias_world alias_expression (eq_value 7 7)).
  constructor; econstructor; [constructor|reflexivity|discriminate|reflexivity|constructor|reflexivity|discriminate|reflexivity].
Qed.
Theorem aliased_expansion_unsatisfiable pc : ~expanded_pure_meaning no_pred alias_rho 2 alias_expansion (wmem alias_world) pc.
Proof.
  intros [rho' [Agree [Heap Truth]]].
  destruct Heap as [p1 [prest [D [J [H1 [p0 [pe [D0 [J0 [H0 Empty]]]]]]]]]].
  assert (rho' 0 = 1) as A0 by (apply Agree; lia).
  assert (rho' 1 = 1) as A1 by (apply Agree; lia).
  destruct H1 as [_ [_ Own1]]; destruct H0 as [_ [_ Own0]].
  apply (D 1).
  - apply Own1; exact (eq_sym A1).
  - apply J0; left; apply Own0; exact (eq_sym A0).
Qed.
Theorem raw_truth_is_insufficient_for_qcp_expansion :
  evaluates alias_rho alias_world alias_expression 1 /\
  forall pc, ~expanded_pure_meaning no_pred alias_rho 2 alias_expansion (wmem alias_world) pc.
Proof. split; [exact aliased_raw_expression_true|exact aliased_expansion_unsatisfiable]. Qed.
