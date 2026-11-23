From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 MixedAssertions SeededReadCompilation AutomaticSeededSource RecursiveReadPredicates ExpressionReadFootprint ControlReadFootprint
 ArgumentReadFootprint ReadAddressExposure ExposedSeededFootprint ExactSeededFootprint
 SourceExamples RefiningExplicitExamples RefiningPredicateExamples.
Import ListNotations.
Definition opaque_outside_read :=BRead(BValue(QFree(Lit 2)))1.
Definition opaque_outside_source :=ReadNL 0[opaque_outside_read](ReadAtom(ReadPredicate 0)[]).
Definition opaque_outside_case :=ReadSourceCase(ReadLeaf(ReadPredicate 0)[])[ReadNLCondition 0[opaque_outside_read]].
Lemma opaque_outside_case_trace rho :argument_reads rho[]explicit_world(read_case_arguments opaque_outside_case)[9][2].
Proof.
 change(argument_reads rho[]explicit_world[opaque_outside_read][9]([2]++[])); constructor; [|constructor].
 eexists; split; [reflexivity|].
 change(control_reads rho explicit_world(CRead(CAtom(EValue(Lit 2)))1)9([]++[2])).
 eapply CR_read; [constructor; constructor|right; reflexivity|discriminate|reflexivity].
Qed.
Lemma opaque_outside_case_values :read_case_values opaque_pred nine_nl explicit_world opaque_outside_case[9](fun x=>x=1).
Proof.
 split.
 - left; split; [discriminate|]. split; [reflexivity|intro x; reflexivity].
 - split; reflexivity.
Qed.
Lemma opaque_outside_seed_exposed rho start :seeded_case_trace_exposed rho owned_predicate_context opaque_outside_case start
 (fun x=>x=1)(fun _=>False)[9][2].
Proof. intros a[Eq|[]][Own|F]; [subst a; discriminate Own|contradiction]. Qed.
Theorem opaque_predicate_source_compiles_exactly rho check start :symcheck_sound check ->
 mixed_meaning opaque_pred nine_nl rho[]explicit_world
 (compile_seeded_source check owned_predicate_context[]opaque_outside_source start)(fun x=>x=1 \/x=2) /\
 subperm(fun x=>x=1 \/x=2)(wperm explicit_world).
Proof.
 intro Sound.
 destruct(@seeded_case_exposed_exact_footprint opaque_pred nine_nl rho check owned_predicate_context explicit_world
 opaque_outside_case start(fun x=>x=1)(fun _=>False)[9][2]Sound(owned_predicate_context_model _ _ _ _)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)(opaque_outside_seed_exposed rho start)
 ltac:(repeat constructor; intros resolved Run; inversion Run; cbn; exact I)(opaque_outside_case_trace rho)
 opaque_outside_case_values ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(intros x H; left; exact H)ltac:(intros x H F; contradiction))as[Case Sub].
 split; [|intros x H; exact H].
 apply(@compiled_seeded_source_cases opaque_pred nine_nl rho explicit_world check owned_predicate_context[]opaque_outside_source start
 [opaque_outside_case]start(fun x=>x=1 \/x=2)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)eq_refl).
 exists rho; split; [intros x H; reflexivity|]. exists opaque_outside_case; split; [left; reflexivity|].
 eapply compiled_seeded_case_permission_equivalent; [intros x F; contradiction|intros x F; contradiction| |exact Case].
 intro x; unfold trace_footprint; cbn; intuition congruence.
Qed.
Example opaque_outside_source_fails_old_storage_coverage start :~seeded_source_coverage owned_predicate_context[]opaque_outside_source start.
Proof. intro Coverage; inversion Coverage as[|c cs[Shape Locals]Tail]; contradiction. Qed.
