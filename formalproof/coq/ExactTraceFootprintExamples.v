From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 QuantifiedAssertions BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningExpressions RefiningControl RefiningArguments
 GuardedResourceViews ExpressionReadFootprint ExactExpressionFootprint ControlReadFootprint ExactControlFootprint
 ArgumentReadFootprint ExactArgumentFootprint SourceExamples RefiningLoadExamples ExactLoadFootprintExamples.
Import ListNotations.
Definition repeated_trace_expr := EBinary Nat.add (ERead(EValue(Lit 1))0)(ERead(EValue(Lit 1))0).
Example repeated_trace_reads rho :expression_reads rho initialized_unknown_world repeated_trace_expr 14 [1;1].
Proof.
 assert(expression_reads rho initialized_unknown_world(ERead(EValue(Lit 1))0)7[1])as Read.
 { change(expression_reads rho initialized_unknown_world(ERead(EValue(Lit 1))0)7([]++[1])).
   eapply XR_read; [constructor|reflexivity|discriminate|reflexivity]. }
 exact (@XR_binary rho initialized_unknown_world Nat.add (ERead(EValue(Lit 1))0)
   (ERead(EValue(Lit 1))0) 7 7 [1] [1] Read Read).
Qed.
Example repeated_trace_reuses_one_owner :
 map (fun p=>length(h(freeze(refining_state p))))
 (expand_refining_expr no_solver exact_empty_state repeated_trace_expr 0)=[1].
Proof. reflexivity. Qed.
Definition selected_trace_control := CIf(CAtom(EValue(Lit 0)))
 (CRead(CAtom(EValue(Lit 0)))0)(CRead(CAtom(EValue(Lit 1)))0).
Example selected_trace_ignores_bad_branch rho :control_reads rho initialized_unknown_world selected_trace_control 7 [1].
Proof.
 change(control_reads rho initialized_unknown_world selected_trace_control 7([]++[1])).
 apply CR_false; [constructor; constructor|].
 change(control_reads rho initialized_unknown_world(CRead(CAtom(EValue(Lit 1)))0)7([]++[1])).
 eapply CR_read; [constructor; constructor|reflexivity|discriminate|reflexivity].
Qed.
Example short_circuit_reads_nothing rho :control_reads rho initialized_unknown_world
 (short_and(CAtom(EValue(Lit 0)))(CRead(CAtom(EValue(Lit 0)))0))0 [].
Proof. change(control_reads rho initialized_unknown_world (short_and(CAtom(EValue(Lit 0)))(CRead(CAtom(EValue(Lit 0)))0)) 0([]++[])); apply CR_false; constructor; constructor. Qed.
Lemma exact_empty_trace_model rho :models no_pred read_nl rho exact_empty_state initialized_unknown_world.
Proof.
 split; [exists(fun _=>False); split; intros x F; contradiction|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem repeated_trace_actual_footprint :exists rho' path,
 In path(expand_refining_expr no_solver exact_empty_state repeated_trace_expr 0) /\
 refining_holds rho' path /\denote rho'(refining_value path)=14 /\
 heap_meaning no_pred rho'(h(freeze(refining_state path)))(wmem initialized_unknown_world)(fun x=>x=1).
Proof.
 destruct(@refining_expr_exact_footprint repeated_trace_expr no_pred read_nl zero_valuation no_solver exact_empty_state
 initialized_unknown_world 0 14 [1;1](fun _=>False) no_solver_sound(exact_empty_trace_model _)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(constructor)ltac:(cbn; auto)
 (repeated_trace_reads _)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction))
 as[rho'[path[Agree[Member[Tests[Model[Value Heap]]]]]]].
 exists rho',path; split; [exact Member|]. split; [exact Tests|]. split; [exact Value|].
 eapply heap_footprint_equivalent; [|exact Heap]. intro x; unfold trace_footprint; cbn; intuition congruence.
Qed.
Theorem selected_trace_actual_footprint :exists rho' path,
 In path(expand_refining_control no_solver exact_empty_state selected_trace_control 0) /\
 refining_holds rho' path /\denote rho'(refining_value path)=7 /\
 heap_meaning no_pred rho'(h(freeze(refining_state path)))(wmem initialized_unknown_world)(fun x=>x=1).
Proof.
 destruct(@refining_control_exact_footprint selected_trace_control no_pred read_nl zero_valuation no_solver exact_empty_state
 initialized_unknown_world 0 7 [1](fun _=>False) no_solver_sound(exact_empty_trace_model _)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(constructor)ltac:(cbn; auto)
 (selected_trace_ignores_bad_branch _)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction))
 as[rho'[path[Agree[Member[Tests[Model[Value Heap]]]]]]].
 exists rho',path; split; [exact Member|]. split; [exact Tests|]. split; [exact Value|].
 eapply heap_footprint_equivalent; [|exact Heap]. intro x; unfold trace_footprint; cbn; intuition congruence.
Qed.
Definition repeated_trace_arguments :=[BRead(BValue(QFree(Lit 1)))0;BRead(BValue(QFree(Lit 1)))0].
Lemma single_bound_trace rho :bound_reads rho [] initialized_unknown_world(BRead(BValue(QFree(Lit 1)))0)7[1].
Proof.
 eexists; split; [reflexivity|].
 change(control_reads rho initialized_unknown_world(CRead(CAtom(EValue(Lit 1)))0)7([]++[1])).
 eapply CR_read; [constructor; constructor|reflexivity|discriminate|reflexivity].
Qed.
Example repeated_arguments_trace rho :argument_reads rho [] initialized_unknown_world repeated_trace_arguments [7;7][1;1].
Proof.
 change(argument_reads rho [] initialized_unknown_world repeated_trace_arguments [7;7]([1]++([1]++[]))).
 constructor; [apply single_bound_trace|constructor; [apply single_bound_trace|constructor]].
Qed.
Theorem repeated_arguments_actual_footprint :exists rho' path,
 In path(expand_refining_arguments no_solver exact_empty_state [] repeated_trace_arguments 0) /\
 refined_arguments_hold rho' path /\terms_denote rho'(refined_arguments path)=[7;7] /\
 heap_meaning no_pred rho'(h(freeze(refined_context path)))(wmem initialized_unknown_world)(fun x=>x=1).
Proof.
 assert(argument_locals_covered [] [] repeated_trace_arguments)as Locals.
 { repeat constructor; intros resolved Run; inversion Run; cbn; exact I. }
 destruct(@refining_arguments_exact_footprint repeated_trace_arguments no_pred read_nl zero_valuation no_solver exact_empty_state
 initialized_unknown_world [] 0 [7;7][1;1](fun _=>False) no_solver_sound(exact_empty_trace_model _)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(constructor)Locals
 (repeated_arguments_trace _)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction))
 as[rho'[path[Agree[Member[Tests[Model[Value Heap]]]]]]].
 exists rho',path; split; [exact Member|]. split; [exact Tests|]. split; [exact Value|].
 eapply heap_footprint_equivalent; [|exact Heap]. intro x; unfold trace_footprint; cbn; intuition congruence.
Qed.
