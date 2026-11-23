From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedClosure MixedTemplateScope ReadArguments ArgumentCoverage SourceArgumentCompilation GroundChecker
 RefiningLoad RefiningArguments RefiningContextNL RefiningPathConsume RefiningExplicitResources RefiningExplicitConsume
 QuantifiedResourceExposure GuardedResourceViews GuardedExposureProduction GuardedExposureConsume
 ResourceCaseAlgebra AutomaticResourceCases AutomaticGuardedViews AutomaticExposureCPS
 RefiningArgumentExamples RefiningLoadExamples RefiningContextExamples RefiningExplicitExamples
 QuantifiedExposureExamples GuardedExposureExamples SourceExamples.
Import ListNotations.
Definition automatic_example_body :=QOr
 (QExists(QSep(QAtom(QRelation(fun values=>values=[7])[QBound 0]))
   (QIf(QBound 0)(QAtom(QData(QFree(Lit 1))0(Some(QBound 0))))QEmp)))
 (QAtom(QRelation(fun _=>False)[])).
Definition automatic_example_views :=Eval cbv in match automatic_resource_views[]automatic_example_body 0 with Some views=>views|None=>[]end.
Example automatic_example_generated :automatic_resource_views[]automatic_example_body 0=Some automatic_example_views.
Proof. reflexivity. Qed.
Example automatic_example_three_branches :length automatic_example_views=3.
Proof. reflexivity. Qed.
Example automatic_example_scoped :formula_scoped 0 automatic_example_body.
Proof. repeat constructor; cbn; lia. Qed.
Lemma automatic_body_meaning pred rho m p :
 formula_meaning pred rho[]automatic_example_body m p <->data_at 1 0 7 m p.
Proof.
 change(((exists v,sep(pure([v]=[7]))(if Nat.eqb v 0 then emp else data_at 1 0 v)m p) \/pure False m p)<->data_at 1 0 7 m p).
 split.
 - intros[[v[pe[pc[D[J[[Value Empty]Cell]]]]]]|[F Empty]]; [|contradiction].
   injection Value as ->; destruct Cell as[NZ[Mem Foot]]; split; [exact NZ|]. split; [exact Mem|].
   intro a; rewrite(J a); split; [intros[F|H]; [exfalso; exact(Empty a F)|apply Foot,H]|].
   intro H; right; apply Foot,H.
 - intro Cell; left; exists 7,(fun _=>False),p; split; [intros a F H; contradiction|].
   split; [intro a; tauto|]. split; [split; [reflexivity|intros a F; contradiction]|exact Cell].
Qed.
Lemma automatic_example_declaration :formal_resource_declaration(exact_value_pred 7)existential_original[]automatic_example_body.
Proof.
 intros rho m p; unfold existential_original; rewrite resource_singleton_closure.
 unfold permission_closure; split; intros[q[Equal Meaning]]; exists q; split; [exact Equal| |exact Equal|].
 - apply automatic_body_meaning; destruct Meaning as[v[-> Cell]]; exact Cell.
 - exists 7; split; [reflexivity|apply automatic_body_meaning in Meaning; exact Meaning].
Qed.
Lemma automatic_example_shapes :Forall(fun v=>Forall storage_resource(view_resources(guarded_resources v)))automatic_example_views.
Proof. repeat constructor. Qed.
Example opaque_predicate_atom_is_not_excluded :
 automatic_resource_views[](QAtom(QPredicate 42[]))0=
 Some[GuardedView(ResourceView 0[Predicate 42[]])(fun _=>True)[]].
Proof. reflexivity. Qed.
Definition automatic_example_produce :=produce_automatic_exposure ground_checker explicit_private_context[]automatic_example_body
 [Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log)).
Example automatic_example_produce_success :automatic_example_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem automatic_example_produce_has_model :exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models(exact_value_pred 7)same_pair_nl rho' out explicit_world.
Proof.
 destruct(@produce_automatic_exposure_sound(exact_value_pred 7)same_pair_nl zero_valuation ground_checker explicit_private_context explicit_world
 existential_original[]automatic_example_body automatic_example_views[Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log))[]
 ground_checker_sound(guarded_private_model _ _)ltac:(split; [constructor|reflexivity])
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 automatic_example_generated automatic_example_declaration automatic_example_shapes
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 shared_bound_arguments_scoped ltac:(repeat constructor)shared_bound_arguments_locals
 (exact_seven_frame _)existential_source_meaning
 ltac:(intros next s log vc Member; exact Member)automatic_example_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
Definition automatic_example_consume :=consume_automatic_exposure(exact_value_pred 7)same_pair_nl conservative_policy ground_checker 0
 explicit_private_context[]automatic_example_body[Lit 1]shared_bound_arguments 0 0 0[Lit 7]0[]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log)).
Definition automatic_example_log :=Eval cbv in snd automatic_example_consume.
Example automatic_example_consume_success :automatic_example_consume=(true,automatic_example_log).
Proof. reflexivity. Qed.
Lemma automatic_example_log_valid :log_valid(exact_value_pred 7)same_pair_nl automatic_example_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [exact(guarded_example_transfer_certificate _)|].
 constructor; [exact(guarded_example_transfer_certificate _)|].
 constructor; [exact(guarded_example_read_certificate _)|].
 constructor; [intros rho w Model; cbn; repeat split; try reflexivity; discriminate|constructor].
Qed.
Local Opaque consume_automatic_exposure automatic_example_log.
Theorem automatic_example_consumption_transfers_original :exists pc out,
 source_argument_nl same_pair_nl zero_valuation[Lit 1]explicit_world shared_bound_arguments 0 /\
 symbolic_models(exact_value_pred 7)zero_valuation(freeze out)(transfer explicit_world pc) /\
 ~wperm(transfer explicit_world pc)1.
Proof.
 destruct(@consume_automatic_exposure_sound(exact_value_pred 7)same_pair_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context existential_original[]automatic_example_body[Lit 1]shared_bound_arguments 0 0 0[Lit 7]0[]explicit_runtime explicit_world
 (PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log))automatic_example_log
 ground_checker_sound(conservative_policy_sound _)(guarded_runtime_model _ _)
 ltac:(split; [constructor|discriminate])(guarded_private_model _ _)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 automatic_example_declaration ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 shared_bound_arguments_scoped ltac:(intros s log vc Member; exact Member)automatic_example_consume_success automatic_example_log_valid)
 as[pc[pe[out[ll[lf[Frame[Source[Sub[Explicit[Sube[After Rest]]]]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|].
 intros[Own NotTaken]; apply NotTaken,Sube.
 destruct Explicit as[pr[pt[D[J[[v[Value[NZ[Mem Foot]]]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
Qed.

Example ill_scoped_body_is_rejected :automatic_resource_views[]
 (QExists(QAtom(QData(QBound 1)0(Some(QBound 0)))))0=None.
Proof. reflexivity. Qed.
Example existing_free_symbol_is_preserved :automatic_resource_views[]
 (QExists(QAtom(QData(QFree(Sym 0))0(Some(QBound 0)))))1=
 Some[GuardedView(ResourceView 1[Storage(Cell(Sym 0)0(Some(Sym 1)))])(fun _=>True)[]].
Proof. reflexivity. Qed.
Definition automatic_false_view :=Eval cbv in nth 1 automatic_example_views(exact_value_view 0).
Theorem automatic_inconsistent_branch_has_no_model pred rho m p :
 ~guarded_view_meaning pred rho 0 automatic_false_view m p.
Proof.
 intros[rho'[Agree[Guard Heap]]]; cbn in Guard.
 destruct Guard as[Value[Zero Trivial]]; injection Value; lia.
Qed.
