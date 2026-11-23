From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
  PredicateConsume ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
  Expand ControlExpansion FreshReadGuards AliasLoad BoundReadExpressions ReadArguments
  InitializedLoadCoverage MixedAssertions MixedArgumentExpansion PrivateReadSeparation
  SourceExamples MixedProductionExamples MixedReadExamples AliasExpansionExamples.
Import ListNotations.
Set Implicit Arguments.
Definition private_alias_context := State(Snapshot false[]
  [Storage(Cell(Sym 0)0(Some(Lit 7)))][][][]) [].
Definition private_alias_reads := [BRead(BValue(QFree(Sym 1)))0].
Definition private_alias_formula := compile_arguments_nl no_solver private_alias_context [] private_alias_reads 2 0.
Definition unguarded_private_formula := close_argument_paths 2 0
  [ArgumentPath[Lit 7]2[][alias_guard(Sym 1)(Sym 0)];
   ArgumentPath[Sym 2]3[Storage(Cell(Sym 1)0(Some(Sym 2))) ][]].
Lemma private_alias_heap : heap_meaning no_pred alias_rho(h(freeze private_alias_context))(wmem w_entry)(fun a=>a=1).
Proof.
  exists(fun a=>a=1),(fun _=>False); split; [intros x H F; contradiction|]. split; [intro x; tauto|].
  split; [split; [discriminate|split; [reflexivity|intro x; reflexivity]]|intros x F; contradiction].
Qed.
Lemma private_alias_bounded : bounded_state 2 private_alias_context.
Proof. cbn; intros x[<-|[]]; lia. Qed.
Lemma private_alias_vars : below 2(arguments_vars private_alias_reads).
Proof. cbn; intros x[<-|[]]; lia. Qed.
Example guarded_private_expansion : expand_arguments no_solver private_alias_context [] private_alias_reads 2=
  [ArgumentPath[Lit 7]2[][alias_guard(Sym 1)(Sym 0)];
   ArgumentPath[Sym 2]3[Storage(Cell(Sym 1)0(Some(Sym 2))) ][fresh_guard(Sym 1)(Sym 0)]].
Proof. reflexivity. Qed.

(* The previous formula admitted transferring an already owned private cell.
   NL and source reading are both satisfiable; this is not a false-NL example. *)
Example unguarded_formula_can_claim_private_cell :
  mixed_meaning no_pred seven_nl alias_rho [] w_entry unguarded_private_formula(fun a=>a=1).
Proof.
  right; left; exists 7; split; [reflexivity|]. exists(fun a=>a=1),(fun _=>False).
  split; [intros x H F; contradiction|]. split; [intro x; tauto|].
  split; [split; [discriminate|split; [reflexivity|intro x; reflexivity]]|].
  split; [constructor|intros x F; contradiction].
Qed.
Example claimed_private_cell_is_not_disjoint : ~disjoint(fun a:nat=>a=1)(fun a=>a=1).
Proof. intro D; exact(D 1 eq_refl eq_refl). Qed.
Example guarded_formula_preserves_alias_read :
  mixed_meaning no_pred seven_nl alias_rho [] w_entry private_alias_formula(fun _=>False).
Proof. left; split; [reflexivity|]. split; [constructor; [discriminate|constructor]|intros x F; contradiction]. Qed.
Theorem guarded_formula_never_claims_private_cell pc :
  mixed_meaning no_pred seven_nl alias_rho [] w_entry private_alias_formula pc ->~pc 1.
Proof.
  intro Meaning.
  pose proof(@compiled_arguments_private no_pred seven_nl alias_rho no_solver private_alias_context w_entry [] private_alias_reads 2 0
    (fun a=>a=1)pc private_alias_bounded ltac:(intros x H; contradiction)private_alias_vars
    ltac:(repeat constructor)private_alias_heap Meaning)as Apart.
  intro Own; exact(Apart 1 Own eq_refl).
Qed.
Example guarded_fresh_branch_is_false :
  ~path_holds alias_rho(PathExpansion(Expansion(Sym 2)3[Storage(Cell(Sym 1)0(Some(Sym 2)))])
    [fresh_guard(Sym 1)(Sym 0)]).
Proof. intro H; inversion H; cbn in H2; contradiction. Qed.
