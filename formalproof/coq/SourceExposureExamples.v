From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes GroundChecker QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ArgumentCoverage ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 ReadSeedParameters MixedAssertions AutomaticSeededSource RecursiveReadPredicates ArgumentReadFootprint BoundValueReadTrace ResolvedReadTrace
 ExposedSeededFootprint ExposedSeededExamples SourceExposureCoverage ExposedSourceCharacterization ExposedSourceExchange
 SourceExamples RefiningExplicitExamples RefiningPredicateExamples.
Import ListNotations.
Lemma opaque_outside_trace_addresses rho w values reads :argument_reads rho[]w(read_case_arguments opaque_outside_case)values reads ->reads=[2].
Proof.
 intro Trace; apply(@argument_reads_value_environment (read_case_arguments opaque_outside_case)rho[]w values reads ltac:(repeat constructor))in Trace.
 change(argument_value_reads rho[]w[BRead(BValue(QFree(Lit 2)))1]values reads)in Trace.
 repeat match goal with
 |H:argument_value_reads _ _ _ _ _ _ |- _=>inversion H; clear H; subst
 |H:bound_value_reads _ _ _ _ _ _ |- _=>inversion H; clear H; subst
 end; cbn in *; congruence.
Qed.
Theorem opaque_case_exposure_all_models start :case_exposure_coverage opaque_pred nine_nl owned_predicate_context opaque_outside_case start.
Proof.
 intros rho w logical private values reads State Trace Meaning Private.
 apply opaque_outside_trace_addresses in Trace; subst reads.
 destruct Meaning as[Pred Conditions]; change(opaque_pred 0[](wmem w)logical)in Pred.
 change(empty private)in Private.
 intros a[Eq|[]][L|P]; subst a.
 - destruct Pred as[[_[_ Foot]]|[_[_ Foot]]]; apply Foot in L; discriminate L.
 - exfalso; exact(Private 2 P).
Qed.
Theorem opaque_source_exposure_all_models start :source_exposure_coverage opaque_pred nine_nl owned_predicate_context[]opaque_outside_source start.
Proof.
 constructor; [|constructor]. split; [apply opaque_case_exposure_all_models|].
 repeat constructor; intros resolved Run; inversion Run; cbn; exact I.
Qed.
Theorem opaque_source_checker_origin_exchange rho check1 check2 w start1 start2 owned :
 symcheck_sound check1 ->symcheck_sound check2 ->
 ((mixed_meaning opaque_pred nine_nl rho[]w(compile_seeded_source check1 owned_predicate_context[]opaque_outside_source start1)owned /\subperm owned(wperm w)) <->
 (mixed_meaning opaque_pred nine_nl rho[]w(compile_seeded_source check2 owned_predicate_context[]opaque_outside_source start2)owned /\subperm owned(wperm w))).
Proof.
 intros Sound1 Sound2; apply exposed_source_checker_origin_independent.
 - exact Sound1.
 - exact Sound2.
 - apply owned_predicate_context_model.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - repeat constructor.
 - apply opaque_source_exposure_all_models.
 - apply opaque_source_exposure_all_models.
Qed.
Example opaque_source_actual_solver_exchange rho :
 mixed_meaning opaque_pred nine_nl rho[]explicit_world
 (compile_seeded_source ground_checker owned_predicate_context[]opaque_outside_source 19)(fun x=>x=1 \/x=2).
Proof.
 pose proof(@opaque_predicate_source_compiles_exactly rho no_solver 0 no_solver_sound)as Model.
 apply(@opaque_source_checker_origin_exchange rho no_solver ground_checker explicit_world 0 19(fun x=>x=1 \/x=2)
 no_solver_sound ground_checker_sound)in Model; exact(proj1 Model).
Qed.
Example source_exposure_strictly_extends_old_coverage start :
 source_exposure_coverage opaque_pred nine_nl owned_predicate_context[]opaque_outside_source start /\
 ~seeded_source_coverage owned_predicate_context[]opaque_outside_source start.
Proof. split; [apply opaque_source_exposure_all_models|apply opaque_outside_source_fails_old_storage_coverage]. Qed.
