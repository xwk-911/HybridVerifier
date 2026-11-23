From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasExprCoverage AliasControlCoverage
 RefiningLoad RefiningExpressions RefiningControl RefiningLoadExamples SourceExamples.
Import ListNotations.

Definition repeated_unknown_read := EBinary Nat.add(ERead(EValue(Lit 1))0)(ERead(EValue(Lit 1))0).
Definition repeated_unknown_path := RefiningLoadPath(refining_state unknown_read_branch)
 (Binary Nat.add(Sym 0)(Sym 0))1[alias_guard(Lit 1)(Lit 1)].
Example repeated_unknown_path_present :
 In repeated_unknown_path(expand_refining_expr no_solver unknown_read_state repeated_unknown_read 0).
Proof. cbn; auto 10. Qed.
Example repeated_unknown_read_shares_one_cell :
 length(h(freeze(refining_state repeated_unknown_path)))=1 /\refining_next repeated_unknown_path=1.
Proof. split; reflexivity. Qed.
Theorem repeated_unknown_read_correct : exists rho',
 refining_holds rho' repeated_unknown_path /\
 models no_pred read_nl rho'(refining_state repeated_unknown_path)initialized_unknown_world /\
 denote rho'(refining_value repeated_unknown_path)=14 /\
 evaluates rho' initialized_unknown_world repeated_unknown_read 14.
Proof.
 destruct unknown_read_new_branch_complete as[rho'[Agree[Tests[Model Value]]]].
 assert(denote rho'(refining_value repeated_unknown_path)=14)as Result.
 { change(rho' 0+rho' 0=14); change(rho' 0=7)in Value; lia. }
 exists rho'; split; [exact Tests|]. split; [exact Model|]. split; [exact Result|].
 rewrite <-Result; eapply refining_expr_correct; [exact no_solver_sound|exact repeated_unknown_path_present|exact Tests|exact Model].
Qed.
Definition refining_selected_conditional := CIf(CAtom(ERead(EValue(Lit 1))0))
 (CAtom repeated_unknown_read)(CRead(CAtom(EValue(Lit 0)))0).
Definition refining_selected_path := refining_guard true unknown_read_branch
 (RefiningLoadPath(refining_state unknown_read_branch)(Binary Nat.add(Sym 0)(Sym 0))1[]).
Example refining_selected_path_present :
 In refining_selected_path(expand_refining_control no_solver unknown_read_state refining_selected_conditional 0).
Proof. cbn; auto 20. Qed.
Theorem refining_selected_conditional_correct : exists rho',
 refining_holds rho' refining_selected_path /\
 models no_pred read_nl rho'(refining_state refining_selected_path)initialized_unknown_world /\
 cevaluates rho' initialized_unknown_world refining_selected_conditional 14.
Proof.
 destruct unknown_read_new_branch_complete as[rho'[Agree[Tests[Model Value]]]].
 assert(refining_holds rho' refining_selected_path)as Holds.
 { apply refining_guard_holds; split; [exact Tests|]. split; [change(rho' 0<>0); change(rho' 0=7)in Value; lia|constructor]. }
 assert(denote rho'(refining_value refining_selected_path)=14)as Result.
 { change(rho' 0+rho' 0=14); change(rho' 0=7)in Value; lia. }
 exists rho'; split; [exact Holds|]. split; [exact Model|]. rewrite <-Result.
 eapply refining_control_correct; [exact no_solver_sound|exact refining_selected_path_present|exact Holds|exact Model].
Qed.
Theorem refining_conditional_coverage_instance : exists rho' p,
 agrees_below 0 zero_valuation rho' /\In p(expand_refining_control no_solver unknown_read_state refining_selected_conditional 0) /\
 refining_holds rho' p /\models no_pred read_nl rho'(refining_state p)initialized_unknown_world /\denote rho'(refining_value p)=14.
Proof.
 apply(@refining_control_coverage refining_selected_conditional no_pred read_nl zero_valuation no_solver
  unknown_read_state initialized_unknown_world 0 14).
 - exact no_solver_sound.
 - apply unknown_read_model.
 - exact unknown_read_bounded.
 - intros x F; cbn in F; contradiction.
 - constructor; [exact I|constructor].
 - cbn; auto.
 - destruct refining_selected_conditional_correct as[rho'[Tests[Model Eval]]].
   eapply cevaluates_agree; [|exact Eval]. intros x F; cbn in F; contradiction.
Qed.
