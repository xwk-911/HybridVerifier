From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure
 MixedAssertions MixedMatching MixedClosure ReadArguments ArgumentCoverage BoundReadExpressions SourceArgumentCompilation GroundChecker
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningPathConsume RefiningWitnesses
 RefiningExplicitResources RefiningExplicitConsume QuantifiedResourceExposure QuantifiedExposureConsume
 GuardedResourceViews GuardedExposureProduction GuardedExposureConsume
 RefiningArgumentExamples RefiningLoadExamples RefiningContextExamples RefiningExplicitExamples RefiningPredicateExamples
 QuantifiedExposureExamples SourceExamples.
Import ListNotations.
Definition exact_value_pred expected : pred_interpretation :=fun _ _ m p=>exists v,v=expected /\data_at 1 0 v m p.
Definition exact_value_view expected :=GuardedView existential_view(fun vs=>vs=[expected])[Sym 0].
Definition exact_value_views expected :=[exact_value_view expected].
Lemma exact_value_views_sound expected : guarded_exposure_sound(exact_value_pred expected)existential_original 0(exact_value_views expected).
Proof.
 intros rho view[<-|[]]m p[rho'[Agree[Guard Heap]]]; apply singleton_storage_heap in Heap.
 exists p,(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split.
 - exists(rho' 0); split; [injection Guard; auto|exact Heap].
 - intros a F; contradiction.
Qed.
Lemma exact_value_views_complete expected : guarded_exposure_complete(exact_value_pred expected)existential_original 0(exact_value_views expected).
Proof.
 intros rho m p[pr[pt[D[J[[v[Value[NZ[Mem Foot]]]]Tail]]]]].
 exists(exact_value_view expected); split; [left; reflexivity|]. exists(fun _=>v); split; [intros x H; lia|].
 split; [cbn; now rewrite Value|]. apply singleton_storage_heap; split; [exact NZ|]. split; [exact Mem|].
 intro a; rewrite(J a); split.
 - intros[H|F]; [apply Foot; exact H|exfalso; exact(Tail a F)].
 - intro H; left; apply Foot; exact H.
Qed.
Lemma exact_value_bounds expected : Forall(guarded_view_bounded 0)(exact_value_views expected).
Proof.
 constructor; [split; intros x H; cbn in *; destruct H as[<-|[]]; lia|constructor].
Qed.
Lemma exact_value_shapes expected : Forall(fun v=>Forall storage_resource(view_resources(guarded_resources v)))(exact_value_views expected).
Proof. repeat constructor. Qed.
Lemma guarded_private_model pred rho : models pred same_pair_nl rho explicit_private_context explicit_world.
Proof.
 split; [exists(fun a=>a=2); split; [intros a H; right; exact H|exact(explicit_private_heap rho)]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma guarded_runtime_model pred rho : models pred same_pair_nl rho explicit_runtime explicit_world.
Proof.
 split; [exact(proj1(explicit_runtime_model rho))|]. split; [constructor|]. split; [constructor|].
 split; [constructor|]. constructor; [reflexivity|constructor].
Qed.
Lemma exact_seven_frame rho : production_frame(exact_value_pred 7)rho explicit_private_context explicit_world existential_original.
Proof.
 exists(fun a=>a=2),(fun a=>a=1); split; [exact(explicit_private_heap rho)|]. split.
 - exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split.
   + exists 7; split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [intros a A B; congruence|]. split; [intros a H; right; exact H|intros a H; left; exact H].
Qed.
Definition guarded_produce :=produce_guarded_exposure ground_checker explicit_private_context(exact_value_views 7)
 [Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log)).
Example guarded_produce_success : guarded_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem guarded_produce_has_model : exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models(exact_value_pred 7)same_pair_nl rho' out explicit_world.
Proof.
 destruct(@produce_guarded_exposure_sound(exact_value_pred 7)same_pair_nl zero_valuation ground_checker explicit_private_context explicit_world
 existential_original(exact_value_views 7)[Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log))[]
 ground_checker_sound(guarded_private_model _ _)ltac:(split; [constructor|reflexivity])
 ltac:(intros x F; cbn in F; contradiction)(exact_value_bounds 7)(exact_value_shapes 7)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 shared_bound_arguments_scoped ltac:(repeat constructor)shared_bound_arguments_locals
 (exact_value_views_complete 7)(exact_seven_frame _)existential_source_meaning
 ltac:(intros next s log vc Member; exact Member)guarded_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
Lemma guarded_example_read_certificate pred : vc_valid pred same_pair_nl
 (refining_path_vc pred same_pair_nl 0 explicit_runtime 0 existential_literal_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split; [reflexivity|].
 split; [exact Heap|constructor].
Qed.
Lemma guarded_example_transfer_certificate pred : vc_valid pred same_pair_nl
 (HVC 0(freeze explicit_runtime)(mixed_goal pred same_pair_nl(open_refining_transfer explicit_private_context 0 existential_literal_path))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Cell Tail]]]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply open_refining_transfer_meaning; split; [reflexivity|]. split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - constructor.
Qed.
Definition guarded_consume expected :=consume_guarded_exposure(exact_value_pred expected)same_pair_nl conservative_policy ground_checker 0
 explicit_private_context(exact_value_views expected)[Lit 1]shared_bound_arguments 0 0 0[Lit 7]0[]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log)).
Definition guarded_log expected :=Eval cbv in snd(guarded_consume expected).
Example guarded_consume_success expected : guarded_consume expected=(true,guarded_log expected).
Proof. reflexivity. Qed.
Theorem guarded_log_valid_iff expected : log_valid(exact_value_pred expected)same_pair_nl(guarded_log expected)<->7=expected.
Proof.
 split.
 - intro Valid; do 4 apply Forall_inv_tail in Valid.
   pose proof(Forall_inv Valid zero_valuation explicit_world(guarded_runtime_model _ _))as Guard.
   injection Guard; auto.
 - intro Value; constructor; [intros rho w Model; constructor|].
   constructor; [exact(guarded_example_transfer_certificate _)|].
   constructor; [exact(guarded_example_transfer_certificate _)|].
   constructor; [exact(guarded_example_read_certificate _)|].
   constructor; [intros rho w Model; cbn; now rewrite Value|constructor].
Qed.
Example incompatible_guard_rejected_by_log : ~log_valid(exact_value_pred 8)same_pair_nl(guarded_log 8).
Proof. rewrite guarded_log_valid_iff; discriminate. Qed.
Theorem incompatible_original_has_no_footprint rho p :
 ~heap_meaning(exact_value_pred 8)rho existential_original(wmem explicit_world)p.
Proof.
 intros[pr[pt[D[J[[v[Value[NZ[Mem Foot]]]]Tail]]]]]; subst v; discriminate Mem.
Qed.
Local Opaque consume_guarded_exposure guarded_log.
Theorem guarded_consumption_transfers_original : exists pc out,
 source_argument_nl same_pair_nl zero_valuation[Lit 1]explicit_world shared_bound_arguments 0 /\
 symbolic_models(exact_value_pred 7)zero_valuation(freeze out)(transfer explicit_world pc) /\
 ~wperm(transfer explicit_world pc)1.
Proof.
 destruct(@consume_guarded_exposure_sound(exact_value_pred 7)same_pair_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context existential_original(exact_value_views 7)[Lit 1]shared_bound_arguments 0 0 0[Lit 7]0[]explicit_runtime explicit_world
 (PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log))(guarded_log 7)
 ground_checker_sound(conservative_policy_sound _)(guarded_runtime_model _ _)
 ltac:(split; [constructor|discriminate])(guarded_private_model _ _)
 ltac:(intros x F; cbn in F; contradiction)(exact_value_bounds 7)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)shared_bound_arguments_scoped
 (exact_value_views_sound 7)ltac:(intros s log vc Member; exact Member)(guarded_consume_success 7)
 ltac:(apply guarded_log_valid_iff; reflexivity))
 as[pc[pe[out[ll[lf[Frame[Source[Sub[Explicit[Sube[After Rest]]]]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|].
 intros[Own NotTaken]; apply NotTaken,Sube.
 destruct Explicit as[pr[pt[D[J[[v[Value[NZ[Mem Foot]]]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
Qed.

Definition conditional_example_views :=conditional_resource_views(Lit 0)(exact_value_views 8)(exact_value_views 7).
Lemma conditional_false_views_sound : guarded_exposure_sound(exact_value_pred 7)existential_original 0 conditional_example_views.
Proof.
 intros rho v Member m p Meaning.
 assert(exists v,In v(exact_value_views 7) /\guarded_view_meaning(exact_value_pred 7)rho 0 v m p)as Selected.
 { apply(@conditional_resource_views_meaning(exact_value_pred 7)rho 0(Lit 0)(exact_value_views 8)(exact_value_views 7)m p
   ltac:(intros x F; contradiction)); exists v; auto. }
 destruct Selected as[chosen[Member' Meaning']]; exact(exact_value_views_sound 7 rho chosen Member' m p Meaning').
Qed.
Lemma conditional_false_views_complete : guarded_exposure_complete(exact_value_pred 7)existential_original 0 conditional_example_views.
Proof.
 intros rho m p Original.
 apply(@conditional_resource_views_meaning(exact_value_pred 7)rho 0(Lit 0)(exact_value_views 8)(exact_value_views 7)m p
 ltac:(intros x F; contradiction)).
 exact(exact_value_views_complete 7 rho m p Original).
Qed.
Definition conditional_attempt choice :=consume_guarded_exposure(exact_value_pred 7)same_pair_nl conservative_policy ground_checker 0
 explicit_private_context conditional_example_views[Lit 1]shared_bound_arguments 0 0 choice[Lit 7]0[]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log)).
Definition conditional_true_log :=Eval cbv in snd(conditional_attempt 0).
Definition conditional_false_log :=Eval cbv in snd(conditional_attempt 1).
Example conditional_true_side_runs : conditional_attempt 0=(true,conditional_true_log).
Proof. reflexivity. Qed.
Example conditional_false_side_runs : conditional_attempt 1=(true,conditional_false_log).
Proof. reflexivity. Qed.
Theorem conditional_true_side_log_invalid : ~log_valid(exact_value_pred 7)same_pair_nl(conditional_true_log).
Proof.
 intro Valid; do 4 apply Forall_inv_tail in Valid.
 pose proof(Forall_inv Valid zero_valuation explicit_world(guarded_runtime_model _ _))as Guard.
 exact(proj1 Guard eq_refl).
Qed.
Theorem conditional_false_side_log_valid : log_valid(exact_value_pred 7)same_pair_nl(conditional_false_log).
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [exact(guarded_example_transfer_certificate _)|].
 constructor; [exact(guarded_example_transfer_certificate _)|].
 constructor; [exact(guarded_example_read_certificate _)|].
 constructor; [intros rho w Model; split; reflexivity|constructor].
Qed.
