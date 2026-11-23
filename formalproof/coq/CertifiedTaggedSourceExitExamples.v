From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions PredicateConsume
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 MixedAssertions MixedMatching AutomaticSeededSource SourceExposureCoverage ExposedSourceFootprint SourceValueReadTrace
 CertifiedTaggedSourceConsume TaggedSourceConsume TaggedSourceConsumeExamples
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples.
Import ListNotations.
From HybridQCP Require Import RefiningContextNL CertifiedTaggedSourceExit AutomaticSeededProduction CheckedArgumentExposure ResourceProduction RefiningExplicitExamples CertifiedTaggedSourceExamples.
Definition exit_context :=with_heaps recursive_source_context [Storage(Cell(Lit 1)0(Some(Lit 7)))] [].
Definition exit_data_attempt :=consume_tagged_source_exit 0 no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)exit_context[]source_consume_data 17 85[](fun _ ll=>(true,ll)).
Definition exit_data_log :=Eval cbv in snd exit_data_attempt.
Example exit_data_runs :exit_data_attempt=(true,exit_data_log).
Proof. reflexivity. Qed.
Lemma exit_data_certificate :vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (HVC 85(freeze exit_context)(mixed_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (compile_seeded_source no_solver(clear_ordinary_context exit_context)[]source_consume_data 17))).
Proof.
 intros rho w Model.
 destruct(proj1 Model)as[total[Sub[logical[empty[D[J[Cell Empty]]]]]]].
 assert(subperm logical(wperm w))as SubLogical by(intros x Own; apply Sub,J; left; exact Own).
 assert(read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho[]w source_consume_data logical)as Source.
 { exists[1;7]; split; [repeat constructor|exact Cell]. }
 destruct(@source_exposed_compilation(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho no_solver(clear_ordinary_context exit_context)w[]source_consume_data 17 logical(fun _=>False)no_solver_sound
 (clear_ordinary_context_model Model)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(repeat constructor)
 ltac:(apply storage_source_exposure_coverage; [constructor|]; repeat constructor; intros resolved E; inversion E; cbn; exact I)
 Source ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)SubLogical ltac:(intros x H F; contradiction))
 as[owned[Formula Included]].
 exists owned; auto.
Qed.
Theorem exit_data_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl exit_data_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other]; exists pc; split; [intros x Own; apply Sub,J; left; exact Own|exact Cell]|].
 constructor.
 - intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other].
   exists pc; split; [intros x Own; apply Sub,J; left; exact Own|].
   exists pc,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
   split; [exact Cell|]; split; [constructor|intros x F; contradiction].
 - constructor.
   + intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other].
     exists pc; split; [intros x Own; apply Sub,J; left; exact Own|].
     exists pc,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
     split; [exact Cell|]; split; [constructor|intros x F; contradiction].
   + constructor; [intros rho w Model|constructor; [exact exit_data_certificate|constructor]].
     change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
       (add_resources (clear_ordinary_context exit_context)[Storage(Cell(Sym 17)0(Some(Sym 18)))])[]
       [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
     apply storage_arguments_exposure.
     * repeat constructor.
     * repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Definition exit_null_attempt :=consume_tagged_source_exit 0 no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[]null_source 17 86[](fun _ ll=>(true,ll)).
Example exit_null_emits_checks :fst exit_null_attempt=true.
Proof. reflexivity. Qed.
Theorem exit_null_log_invalid :~log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd exit_null_attempt).
Proof.
 intro Valid.
 destruct(@consume_tagged_source_exit_reflects 0 no_solver nested_exposure_table recursive_source_nl(fun _ _=>false)(fun _=>true)
 recursive_source_context[]null_source 17 86[](fun _ ll=>(true,ll))(snd exit_null_attempt)(fun _=>0)explicit_world
 no_solver_sound(original_context_model _ _ _)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(intros out ll v H; exact H)eq_refl Valid)as[logical[Sub Source]].
 exact(@null_source_false _ _ _ _ _ _ Source).
Qed.
