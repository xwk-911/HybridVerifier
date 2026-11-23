From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume ResourceProduction ProductionBinders QuantifiedAssertions QuantifiedSupport Expand ControlExpansion AliasLoad
 BoundReadExpressions ReadArguments ArgumentCoverage SourceArgumentCompilation MixedAssertions MixedProduction
 RefiningLoad RefiningExpressions RefiningArguments RefiningHeapOrigin RefiningContextNL
 RefiningLoadExamples RefiningArgumentExamples SourceExamples.
Import ListNotations.

Example shared_refinement_adds_no_permission :
 refinement_delta(h(freeze unknown_read_state))(h(freeze(refined_context shared_bound_path)))=[] /\
 refinement_base(h(freeze unknown_read_state))(h(freeze(refined_context shared_bound_path)))=
 [Storage(Cell(Lit 1)0(Some(Sym 0)))].
Proof. split; reflexivity. Qed.
Definition fresh_context := with_heaps unknown_read_state[][] .
Definition fresh_path := old_load_path fresh_context
 (PathExpansion(Expansion(Sym 0)1[Storage(Cell(Lit 1)0(Some(Sym 0)))])[]).
Example genuinely_fresh_read_is_added :
 In fresh_path(expand_refining_load no_solver fresh_context(Lit 1)0 0) /\
 refinement_delta(h(freeze fresh_context))(h(freeze(refining_state fresh_path)))=[Storage(Cell(Lit 1)0(Some(Sym 0)))] /\
 refinement_base(h(freeze fresh_context))(h(freeze(refining_state fresh_path)))=[].
Proof. split; [left; reflexivity|split; reflexivity]. Qed.
Definition same_pair_nl : nl_interpretation := fun _ values _=>values=[7;7].
Lemma pair_context_model rho : models no_pred same_pair_nl rho unknown_read_state initialized_unknown_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; exact H|apply unknown_read_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma repeated_bound_actual rho : bound_evaluates rho[1]initialized_unknown_world repeated_bound_read 7.
Proof. eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity]. Qed.
Lemma pair_source_meaning : source_argument_nl same_pair_nl zero_valuation[Lit 1]initialized_unknown_world shared_bound_arguments 0.
Proof.
 exists[7;7]; split; [constructor; [apply repeated_bound_actual|constructor; [apply repeated_bound_actual|constructor]]|reflexivity].
Qed.
Theorem closed_refining_pair_exists : exists owned,
 mixed_meaning no_pred same_pair_nl zero_valuation[]initialized_unknown_world
 (compile_refining_context no_solver unknown_read_state[Lit 1]shared_bound_arguments 0 0)owned /\
 subperm owned(wperm initialized_unknown_world).
Proof.
 eapply source_refining_context_compile; [exact no_solver_sound|apply pair_context_model|exact unknown_read_bounded| | |
 exact shared_bound_arguments_scoped| |exact shared_bound_arguments_locals|exact pair_source_meaning].
 - intros x F; cbn in F; contradiction.
 - intros x F; cbn in F; contradiction.
 - constructor; [exact I|constructor].
Qed.
Definition pair_produce := produce_refining_context no_solver unknown_read_state[Lit 1]shared_bound_arguments 0 0[]
 (fun _ _ log=>(true,log)).
Example pair_produce_run : pair_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem pair_produce_has_concrete_model : exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models no_pred same_pair_nl rho' out initialized_unknown_world.
Proof.
 destruct(@produce_refining_context_sound no_pred same_pair_nl zero_valuation no_solver unknown_read_state initialized_unknown_world
 [Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log))[]
 no_solver_sound(pair_context_model _)ltac:(split; [constructor|reflexivity])unknown_read_bounded
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 shared_bound_arguments_scoped ltac:(constructor; [exact I|constructor])shared_bound_arguments_locals pair_source_meaning
 ltac:(intros next s log vc Member; exact Member)pair_produce_run ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
