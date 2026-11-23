From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction ProductionBinders QuantifiedAssertions QuantifiedSupport Expand ControlExpansion AliasLoad
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningExpressions RefiningControl RefiningArguments
 RefiningLoadExamples SourceExamples.
Import ListNotations.
Definition repeated_bound_read := BRead(BValue(QBound 0))0.
Definition shared_bound_arguments := [repeated_bound_read;repeated_bound_read].
Definition shared_bound_path := RefiningArgumentPath[Sym 0;Sym 0]1(refining_state unknown_read_branch)[alias_guard(Lit 1)(Lit 1)].
Example shared_bound_path_present :
 In shared_bound_path(expand_refining_arguments no_solver unknown_read_state[Lit 1]shared_bound_arguments 0).
Proof. cbn; auto 10. Qed.
Example shared_bound_one_owner_one_witness :
 length(h(freeze(refined_context shared_bound_path)))=1 /\refined_next shared_bound_path=1 /\
 refined_arguments shared_bound_path=[Sym 0;Sym 0].
Proof. split; [reflexivity|split; reflexivity]. Qed.
Theorem shared_bound_arguments_correct : exists rho',
 refined_arguments_hold rho' shared_bound_path /\
 models no_pred read_nl rho'(refined_context shared_bound_path)initialized_unknown_world /\
 arguments_evaluate rho'[1]initialized_unknown_world shared_bound_arguments[7;7].
Proof.
 destruct unknown_read_new_branch_complete as[rho'[Agree[Tests[Model Value]]]].
 exists rho'; split; [exact Tests|]. split; [exact Model|].
 pose proof(@refining_arguments_correct shared_bound_arguments no_pred read_nl rho' no_solver unknown_read_state
  initialized_unknown_world[Lit 1]0 shared_bound_path no_solver_sound shared_bound_path_present Tests Model)as Eval.
 change(rho' 0=7)in Value; change(arguments_evaluate rho'[1]initialized_unknown_world shared_bound_arguments[rho' 0;rho' 0])in Eval.
 rewrite Value in Eval; exact Eval.
Qed.
Lemma shared_bound_arguments_scoped : arguments_scoped 1 shared_bound_arguments.
Proof. repeat constructor; cbn; lia. Qed.
Lemma shared_bound_arguments_locals : argument_locals_covered[][Lit 1]shared_bound_arguments.
Proof.
 repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I.
Qed.
Theorem shared_bound_arguments_covered : exists rho' p,
 agrees_below 0 zero_valuation rho' /\In p(expand_refining_arguments no_solver unknown_read_state[Lit 1]shared_bound_arguments 0) /\
 refined_arguments_hold rho' p /\models no_pred read_nl rho'(refined_context p)initialized_unknown_world /\
 terms_denote rho'(refined_arguments p)=[7;7].
Proof.
 apply(@refining_arguments_coverage shared_bound_arguments no_pred read_nl zero_valuation no_solver unknown_read_state
  initialized_unknown_world[Lit 1]0[7;7]).
 - exact no_solver_sound.
 - apply unknown_read_model.
 - exact unknown_read_bounded.
 - intros x F; cbn in F; contradiction.
 - intros x F; cbn in F; contradiction.
 - exact shared_bound_arguments_scoped.
 - constructor; [exact I|constructor].
 - exact shared_bound_arguments_locals.
 - destruct shared_bound_arguments_correct as[rho'[Tests[Model Eval]]].
   apply(@arguments_evaluate_below_agree shared_bound_arguments[Lit 1]0 rho' zero_valuation initialized_unknown_world[7;7]);
    try exact shared_bound_arguments_scoped; try exact Eval.
   + intros x F; cbn in F; contradiction.
   + intros x F; cbn in F; contradiction.
   + intros x Lt; lia.
Qed.
Example unresolved_bound_argument_has_no_path :
 expand_refining_arguments no_solver unknown_read_state[Lit 1][BValue(QBound 1)]0=[].
Proof. reflexivity. Qed.
Definition outer_bound_path := RefiningArgumentPath[Sym 1;Sym 1]2
 (with_heaps unknown_read_state[Storage(Cell(Lit 1)0(Some(Sym 1)))][])
 [alias_guard(Sym 0)(Lit 1);alias_guard(Sym 0)(Lit 1)].
Example outer_symbol_is_not_reused_as_read_witness :
 In outer_bound_path(expand_refining_arguments no_solver unknown_read_state[Sym 0]shared_bound_arguments 1) /\
 refined_arguments outer_bound_path=[Sym 1;Sym 1] /\refined_next outer_bound_path=2.
Proof. split; [cbn; auto 20|split; reflexivity]. Qed.
