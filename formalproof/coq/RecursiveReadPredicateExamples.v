From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval MemoryFrame
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions BoundReadExpressions ReadArguments RefiningLoad RefiningArguments
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion SeededReadCompilation
 AutomaticSeededSource ReadPredicateDeclarations ReadPredicateExamples PredicateFormulaContinuity PredicateFormulaLocality RecursiveReadPredicates
 SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition recursive_empty_body :=ReadOr(ReadAtom ReadEmp[])(ReadAtom(ReadPredicate 0)[]).
Definition example_recursive_table id :=if Nat.eqb id 0 then ReadPredicateDeclaration 0 0 recursive_empty_body else borrowed_read_declaration.
Definition no_description :nl_interpretation :=fun _ _ _=>False.
Definition example_recursive_pred :=recursive_read_predicates no_solver example_recursive_table no_description.
Definition recursion_case :=ReadSourceCase(ReadLeaf(ReadPredicate 0)[])[] .
Definition recursion_path :=Eval cbv in snd(nth 0(expand_seeded_read_case no_solver owned_predicate_context recursion_case 0)
 ([],RefiningArgumentPath[]0 owned_predicate_context[])).
Lemma recursive_branch_step pred m :pred 0[]m(fun _=>False) ->recursive_predicate_step no_solver example_recursive_table no_description pred 0[]m(fun _=>False).
Proof.
 intro Lower; change(mixed_meaning pred no_description predicate_zero_valuation[](World m(fun _=>False)(fun _=>None))
 (compile_seeded_source no_solver owned_predicate_context[]recursive_empty_body 0)(fun _=>False)).
 apply(@compiled_seeded_source_cases pred no_description predicate_zero_valuation(World m(fun _=>False)(fun _=>None))no_solver owned_predicate_context[]recursive_empty_body 0
 [ReadSourceCase(ReadLeaf ReadEmp[])[];recursion_case]0(fun _=>False)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)eq_refl).
 exists predicate_zero_valuation; split; [intros x H; reflexivity|]. exists recursion_case; split; [right; left; reflexivity|].
 apply close_seeded_paths_member; exists[Predicate 0[]],recursion_path; split; [left; reflexivity|].
 apply(@closed_seeded_path_meaning pred no_description predicate_zero_valuation(World m(fun _=>False)(fun _=>None))no_solver owned_predicate_context recursion_case 0
 [Predicate 0[]]recursion_path(fun _=>False)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(left; reflexivity)).
 exists predicate_zero_valuation; split; [intros x H; reflexivity|]. split.
 - exists(fun _=>False),(fun _=>False); split; [intros a F; contradiction|]. split; [intro a; tauto|]. split; [exact Lower|intros a F; contradiction].
 - split; [repeat split; reflexivity|]. split; [reflexivity|constructor].
Qed.
Lemma recursive_base_step pred m :recursive_predicate_step no_solver example_recursive_table no_description pred 0[]m(fun _=>False).
Proof.
 change(mixed_meaning pred no_description predicate_zero_valuation[](World m(fun _=>False)(fun _=>None))
 (compile_seeded_source no_solver owned_predicate_context[]recursive_empty_body 0)(fun _=>False)).
 apply(@compiled_seeded_source_cases pred no_description predicate_zero_valuation(World m(fun _=>False)(fun _=>None))no_solver owned_predicate_context[]recursive_empty_body 0
 [ReadSourceCase(ReadLeaf ReadEmp[])[];recursion_case]0(fun _=>False)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)eq_refl).
 exists predicate_zero_valuation; split; [intros x H; reflexivity|]. exists(ReadSourceCase(ReadLeaf ReadEmp[])[]); split; [left; reflexivity|].
 apply close_seeded_paths_member; exists[],(RefiningArgumentPath[]0 owned_predicate_context[]); split; [left; reflexivity|].
 apply(@closed_seeded_path_meaning pred no_description predicate_zero_valuation(World m(fun _=>False)(fun _=>None))no_solver owned_predicate_context
 (ReadSourceCase(ReadLeaf ReadEmp[])[])0[](RefiningArgumentPath[]0 owned_predicate_context[])(fun _=>False)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(left; reflexivity)).
 exists predicate_zero_valuation; split; [intros x H; reflexivity|]. split; [intros a F; contradiction|].
 split; [repeat split; reflexivity|]. split; [reflexivity|constructor].
Qed.
Theorem recursive_branch_has_finite_witness m :recursive_predicate_approx no_solver example_recursive_table no_description 2 0[]m(fun _=>False).
Proof. apply recursive_branch_step,recursive_base_step. Qed.
Theorem recursive_example_is_local :predicates_local example_recursive_pred.
Proof. apply recursive_read_predicates_local,empty_nl_footprint_local. Qed.
Lemma borrowed_owned_formula pred :mixed_meaning pred no_description predicate_zero_valuation[]initialized_unknown_world
 (compile_seeded_source no_solver owned_predicate_context[]borrowed_read_body 0)(fun a=>a=1).
Proof.
 apply(@compiled_seeded_source_cases pred no_description predicate_zero_valuation initialized_unknown_world no_solver owned_predicate_context[]borrowed_read_body 0[borrowed_case]0(fun a=>a=1)
 ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)eq_refl).
 exists predicate_zero_valuation; split; [intros x H; reflexivity|]. exists borrowed_case; split; [left; reflexivity|].
 apply close_seeded_paths_member; exists[],borrowed_path; split; [exact borrowed_path_member|].
 apply(@closed_seeded_path_meaning pred no_description predicate_zero_valuation initialized_unknown_world no_solver owned_predicate_context borrowed_case 0[]borrowed_path(fun a=>a=1)
 ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)borrowed_path_member).
 exists(fun _=>7); split; [intros x H; lia|]. split.
 - exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
   split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
 - split; [repeat split; reflexivity|]. split; [reflexivity|repeat constructor; discriminate].
Qed.
Theorem implicit_read_predicate_owns_cell :example_recursive_pred 1[]m_entry(fun a=>a=1).
Proof. apply recursive_read_predicate_unfold; apply borrowed_owned_formula. Qed.
Theorem implicit_read_predicate_survives_outside_write :example_recursive_pred 1[](write m_entry 2 0 99)(fun a=>a=1).
Proof.
 eapply(recursive_example_is_local 1[]m_entry); [apply write_away; intros a H; congruence|exact implicit_read_predicate_owns_cell].
Qed.
Theorem implicit_read_predicate_cannot_own_empty :~example_recursive_pred 1[]m_entry(fun _=>False).
Proof.
 intro Model; destruct(@recursive_read_predicate_source no_solver example_recursive_table no_description 1[]m_entry(fun _=>False)
 no_solver_sound ltac:(intros x F; cbn in F; contradiction)Model)as[Arity[logical_owned[Sub Source]]].
 apply(@borrowed_read_denied example_recursive_pred no_description predicate_zero_valuation logical_owned); exact Source.
Qed.
Definition unsupported_cycle_table id :=ReadPredicateDeclaration id 0(ReadAtom(ReadPredicate id)[]).
Theorem unsupported_cycle_has_no_finite_model n :forall id m p,~recursive_predicate_approx no_solver unsupported_cycle_table no_description n id[]m p.
Proof.
 induction n; intros id m p Model; [exact Model|].
 change(mixed_meaning(recursive_predicate_approx no_solver unsupported_cycle_table no_description n)no_description predicate_zero_valuation[](World m p(fun _=>None))
 (compile_seeded_source no_solver owned_predicate_context[](ReadAtom(ReadPredicate id)[])0)p)in Model.
 destruct(@compiled_seeded_source_reflection(recursive_predicate_approx no_solver unsupported_cycle_table no_description n)no_description predicate_zero_valuation no_solver
 owned_predicate_context(World m p(fun _=>None))[](ReadAtom(ReadPredicate id)[])0 p no_solver_sound(owned_predicate_context_model _ _ _ _)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)Model ltac:(intros a H; exact H))
 as(logical_owned & transferred & retained & Source & Rest).
 destruct Source as[values[Eval Atom]]; inversion Eval; subst; exact(IHn id m logical_owned Atom).
Qed.
Theorem unsupported_cycle_not_assumed id m p :~recursive_read_predicates no_solver unsupported_cycle_table no_description id[]m p.
Proof. intros[n H]; exact(unsupported_cycle_has_no_finite_model n id m p H). Qed.
