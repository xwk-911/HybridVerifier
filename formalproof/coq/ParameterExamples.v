From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions PredicateConsume
  ResourceProduction Expand MemoryFrame DeclarationCPS BoundExpression SourceExamples
  ParameterInitialization ParameterVerify.
Import ListNotations.
Set Implicit Arguments.

Definition example_parameters := [ParameterBinding 0 0(Lit 10); ParameterBinding 1 0(Lit 5)].
Definition parameter_caller := World(fun a=>if Nat.eq_dec a 10 then Some(0,Some 7)else None)
  (fun a=>a=10)(fun _=>None).
Definition parameter_entered := parameter_world(parameter_world parameter_caller 0 0 1 10)1 0 2 5.
Definition parameter_example_state := parameter_entry example_parameters 0.
Definition parameter_example_rho : valuation := fun n=>match n with 0=>1 | 1=>2 | 2=>7 | _=>0 end.

Example parameter_entry_shape :
  h(freeze parameter_example_state)=[Storage(Cell(Sym 1)0(Some(Lit 5)));Storage(Cell(Sym 0)0(Some(Lit 10)))] /\
  gamma(freeze parameter_example_state)=[(1,Sym 1);(0,Sym 0)] /\hopt(freeze parameter_example_state)=[].
Proof. repeat split; reflexivity. Qed.
Lemma parameter_first_fresh : stack_fresh parameter_caller 1.
Proof. split; [lia|]. split; [reflexivity|cbn; lia]. Qed.
Lemma parameter_second_fresh : stack_fresh(parameter_world parameter_caller 0 0 1 10)2.
Proof. split; [lia|]. split; [reflexivity|intros[H|H]; cbn in H; lia]. Qed.
Example parameter_example_actual : parameters_run parameter_example_rho parameter_caller example_parameters parameter_entered[1;2].
Proof. constructor; [exact parameter_first_fresh|]. constructor; [exact parameter_second_fresh|constructor]. Qed.
Lemma parameter_caller_finite : finite_world parameter_caller.
Proof. exists 11; intros a Big; split; [cbn; destruct(Nat.eq_dec a 10); [lia|reflexivity]|cbn; lia]. Qed.
Lemma parameter_example_models : models no_pred read_nl parameter_example_rho parameter_example_state parameter_entered.
Proof.
  apply(@parameter_models no_pred read_nl parameter_example_rho
    (parameter_state parameter_context(ParameterBinding 0 0(Lit 10))0)
    (parameter_world parameter_caller 0 0 1 10)(ParameterBinding 1 0(Lit 5))1 2).
  - intros id args; apply emp_local.
  - apply(@parameter_models no_pred read_nl parameter_example_rho parameter_context parameter_caller
      (ParameterBinding 0 0(Lit 10))0 1).
    + intros id args; apply emp_local.
    + apply parameter_context_models.
    + exact parameter_first_fresh.
    + reflexivity.
  - exact parameter_second_fresh.
  - reflexivity.
Qed.
Example both_parameter_reads_reuse_stores :
  expand_expr no_solver parameter_example_state(ELocal 0 0)2=Some(Expansion(Lit 10)2[]) /\
  expand_expr no_solver parameter_example_state(ELocal 1 0)2=Some(Expansion(Lit 5)2[]).
Proof. split; reflexivity. Qed.
Example dereference_adds_only_object_cell :
  expand_expr no_solver parameter_example_state(ERead(ELocal 0 0)0)2=
    Some(Expansion(Sym 2)3[Storage(Cell(Lit 10)0(Some(Sym 2)))]).
Proof. reflexivity. Qed.
Definition twice_dereference := EBinary Nat.add(ERead(ELocal 0 0)0)(ERead(ELocal 0 0)0).
Definition twice_expansion := Expansion(Binary Nat.add(Sym 2)(Sym 2))3[Storage(Cell(Lit 10)0(Some(Sym 2)))].
Example repeated_dereference_shares_resource : expand_expr no_solver parameter_example_state twice_dereference 2=Some twice_expansion.
Proof. reflexivity. Qed.
Lemma parameter_objects_separate :
  disjoint(fun a=>a=10)(fun a=>In a[1;2]).
Proof. intros a ->[H|[H|H]]; [lia|lia|contradiction]. Qed.
Lemma parameter_expanded_models :
  models no_pred read_nl parameter_example_rho(expanded_state parameter_example_state twice_expansion)parameter_entered.
Proof.
  apply produce_resources_sound; [exact parameter_example_models|].
  exists(fun a=>In a[1;2]),(fun a=>a=10); split.
  - exists(fun a=>a=2),(fun a=>a=1); split; [intros a A B; lia|]. split.
    + intro a; cbn; intuition congruence.
    + split.
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
      * exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
        split; [intro a; tauto|]. split; [|intros a F; contradiction].
        split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - split.
    + exists(fun a=>a=10),(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; tauto|]. split; [|intros a F; contradiction].
      split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + split; [exact parameter_objects_separate|]. split.
      * intros a[H|[H|H]]; [left; right; congruence|right; congruence|contradiction].
      * intros a H; left; left; exact H.
Qed.
Theorem parameter_expression_evaluates : evaluates parameter_example_rho parameter_entered twice_dereference 14.
Proof.
  exact(@expand_expr_correct twice_dereference no_pred read_nl parameter_example_rho no_solver
    parameter_example_state parameter_entered 2 twice_expansion no_solver_sound repeated_dereference_shares_resource parameter_expanded_models).
Qed.

(* Initializing two parameter stores cannot discard or overwrite the caller's
   object. This follows from the general initialization relation. *)
Example parameters_preserve_caller_object : wmem parameter_entered 10=Some(0,Some 7).
Proof. rewrite <-(@parameters_memory _ _ _ _ _ parameter_example_actual 10 eq_refl); reflexivity. Qed.
