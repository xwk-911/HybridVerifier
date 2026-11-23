From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions PredicateConsume
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 MixedAssertions MixedMatching AutomaticSeededSource SourceExposureCoverage ExposedSourceFootprint SourceValueReadTrace
 CertifiedTaggedSourceConsume TaggedSourceConsume TaggedSourceConsumeExamples
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples.
Import ListNotations.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall RefiningContextNL AutomaticSeededProduction CheckedArgumentExposure ResourceProduction RefiningExplicitExamples SourceFootprintReflection CertifiedTaggedSourceExamples ProductionBounds.
Definition caller_cells :=with_heaps recursive_source_context
 [Storage(Cell(Lit 1)0(Some(Lit 7)));Storage(Cell(Lit 2)1(Some(Lit 9)))] [].
Definition select_private (r:resource) :=match r with Storage c=>Nat.eqb(ctype c)1 |Predicate _ _=>true end.
Definition partitioned_data_attempt :=consume_partitioned_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)select_private caller_cells[]source_consume_data 17 88[]
 (fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Definition partitioned_data_log :=Eval cbv in snd partitioned_data_attempt.
Example partitioned_data_runs :partitioned_data_attempt=(true,partitioned_data_log).
Proof. reflexivity. Qed.
Lemma partitioned_data_certificate :vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (partitioned_source_certificate(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 no_solver select_private caller_cells[]source_consume_data 17 88).
Proof.
 intros rho w Model.
 destruct(proj1 Model)as[total[Sub[logical[private[D[J[Cell Private]]]]]]].
 assert(subperm logical(wperm w))as SubLogical by(intros x Own; apply Sub,J; left; exact Own).
 assert(subperm private(wperm w))as SubPrivate by(intros x Own; apply Sub,J; right; exact Own).
 assert(read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho[]w source_consume_data logical)as Source.
 { exists[1;7]; split; [repeat constructor|exact Cell]. }
 destruct(@source_exposed_compilation(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho no_solver(selected_private_context select_private caller_cells)w[]source_consume_data 17 logical private no_solver_sound
 (selected_private_context_model select_private Model)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(repeat constructor)
 ltac:(apply storage_source_exposure_coverage; [repeat constructor|]; repeat constructor; intros resolved E; inversion E; cbn; exact I)
 Source Private SubPrivate SubLogical D)as[owned[Formula Included]].
 exists owned; auto.
Qed.
Theorem partitioned_data_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl partitioned_data_log.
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
   + constructor; [intros rho w Model|constructor; [exact partitioned_data_certificate|constructor]].
     change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
       (add_resources (selected_private_context select_private caller_cells)[Storage(Cell(Sym 17)0(Some(Sym 18)))])[]
       [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
     apply storage_arguments_exposure.
     * repeat constructor.
     * repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Lemma caller_cells_model pred nl rho :models pred nl rho caller_cells explicit_world.
Proof.
 split.
 - exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
   exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|]; split; [intro a; reflexivity|].
   split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|].
   exists(fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|]; split; [intro a; tauto|].
   split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
 - split; [constructor|]; split; [constructor|]; split; constructor.
Qed.
Definition partitioned_call_attempt :=consume_partitioned_call_pre 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)select_private caller_cells[]source_consume_data 17 88[]
 (fun next out ll=>(state_boundb next out && Nat.ltb 17 next && Nat.eqb(length(eta(freeze out)))0 &&
 Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example partitioned_call_exact_log :partitioned_call_attempt=partitioned_data_attempt.
Proof. reflexivity. Qed.
Theorem partitioned_call_valid :fst partitioned_call_attempt=true /\
 log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd partitioned_call_attempt).
Proof. rewrite partitioned_call_exact_log,partitioned_data_runs; split; [reflexivity|exact partitioned_data_log_valid]. Qed.
Lemma source_data_owns_one pred nl rho env w logical :
 read_source_meaning pred nl rho env w source_consume_data logical ->logical 1.
Proof.
 intros[values[Eval Atom]]; unfold arguments_evaluate in Eval.
 repeat match goal with
 |H:Forall2 _ (_::_) _ |- _=>inversion H; subst; clear H
 |H:Forall2 _ [] _ |- _=>inversion H; subst; clear H
 |H:bound_evaluates _ _ _ (BValue _) _ |- _=>inversion H; subst; clear H
 end; cbn in *.
 repeat match goal with H:Some _=Some _ |- _=>inversion H; subst; clear H end.
 apply(proj2(proj2 Atom)); reflexivity.
Qed.
Definition retain_target_attempt :=consume_partitioned_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)(fun _=>true)caller_cells[]source_consume_data 17 89[](fun _ ll=>(true,ll)).
Example retain_target_emits_checks :fst retain_target_attempt=true.
Proof. reflexivity. Qed.
Theorem retain_target_log_invalid :~log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd retain_target_attempt).
Proof.
 intro Valid.
 destruct(@partitioned_tagged_source_evidence 0 no_solver no_solver nested_exposure_table recursive_source_nl(fun _ _=>false)(fun _=>true)(fun _=>true)
 caller_cells[]source_consume_data 17 89[](fun _ ll=>(true,ll))(snd retain_target_attempt)(fun _=>0)explicit_world
 (caller_cells_model _ _ _)ltac:(intros out ll v H; exact H)eq_refl Valid)as[owned[Sub Formula]].
 destruct(@compiled_seeded_source_exact_footprint(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (fun _=>0)no_solver(selected_private_context(fun _=>true)caller_cells)explicit_world[]source_consume_data 17 owned
 no_solver_sound(selected_private_context_model(fun _=>true)(caller_cells_model _ _ _))
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)Formula Sub)
 as(logical & private & reads & Trace & Private & Apart & Foot).
 assert(logical 1)as Own by(eapply source_data_owns_one; eapply source_value_trace_erases; exact Trace).
 apply(Apart 1 Own).
 destruct Private as[pc[rest[D[J[Cell Tail]]]]].
 apply J; left; apply(proj2(proj2 Cell)); reflexivity.
Qed.
