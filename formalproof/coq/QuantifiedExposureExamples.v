From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure
 MixedAssertions MixedMatching MixedClosure ReadArguments ArgumentCoverage BoundReadExpressions SourceArgumentCompilation GroundChecker
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningPathConsume RefiningWitnesses
 RefiningExplicitResources RefiningExplicitConsume QuantifiedResourceExposure QuantifiedExposureConsume
 RefiningArgumentExamples RefiningLoadExamples RefiningContextExamples RefiningExplicitExamples RefiningPredicateExamples SourceExamples.
Import ListNotations.
Definition existential_pred : pred_interpretation :=fun _ _ m p=>exists v,data_at 1 0 v m p.
Definition existential_original := [Predicate 0 []].
Definition existential_view := ResourceView 1[Storage(Cell(Lit 1)0(Some(Sym 0)))].
Definition existential_views := [existential_view].
Lemma existential_views_sound : quantified_exposure_sound existential_pred existential_original 0 existential_views.
Proof.
 intros rho view[<-|[]]m p[rho'[Agree Heap]]; apply singleton_storage_heap in Heap.
 exists p,(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split; [exists(rho' 0); exact Heap|intros a F; contradiction].
Qed.
Lemma existential_views_complete : quantified_exposure_complete existential_pred existential_original 0 existential_views.
Proof.
 intros rho m p[pr[pt[D[J[[v[NZ[Mem Foot]]]Tail]]]]].
 exists existential_view; split; [left; reflexivity|]. exists(fun _=>v); split; [intros x H; lia|].
 apply singleton_storage_heap; split; [exact NZ|]. split; [exact Mem|].
 intro a; rewrite(J a); split.
 - intros[H|F]; [apply Foot; exact H|exfalso; exact(Tail a F)].
 - intro H; left; apply Foot; exact H.
Qed.
Lemma existential_view_bounds : Forall(view_bounded 0)existential_views.
Proof. constructor; [intros x H; cbn in *; destruct H as[<-|[]]; lia|constructor]. Qed.
Lemma existential_view_shapes : Forall(fun v=>Forall storage_resource(view_resources v))existential_views.
Proof. repeat constructor. Qed.
Lemma existential_private_model rho : models existential_pred same_pair_nl rho explicit_private_context explicit_world.
Proof.
 split; [exists(fun a=>a=2); split; [intros a H; right; exact H|exact(explicit_private_heap rho)]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma existential_original_frame rho : production_frame existential_pred rho explicit_private_context explicit_world existential_original.
Proof.
 exists(fun a=>a=2),(fun a=>a=1); split; [exact(explicit_private_heap rho)|]. split.
 - exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split.
   + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [intros a A B; congruence|]. split; [intros a H; right; exact H|intros a H; left; exact H].
Qed.
Lemma existential_source_meaning : source_argument_nl same_pair_nl zero_valuation[Lit 1]explicit_world shared_bound_arguments 0.
Proof.
 assert(bound_evaluates zero_valuation[1]explicit_world repeated_bound_read 7)as Read.
 { eapply BE_read with(p:=1); [apply BE_value; reflexivity|left; reflexivity|discriminate|reflexivity]. }
 exists[7;7]; split; [constructor; [exact Read|constructor; [exact Read|constructor]]|reflexivity].
Qed.
Definition existential_produce := produce_quantified_exposure ground_checker explicit_private_context existential_views
 [Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log)).
Example existential_produce_success : existential_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem existential_produce_has_model : exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models existential_pred same_pair_nl rho' out explicit_world.
Proof.
 destruct(@produce_quantified_exposure_sound existential_pred same_pair_nl zero_valuation ground_checker explicit_private_context explicit_world
 existential_original existential_views[Lit 1]shared_bound_arguments 0 0[](fun _ _ log=>(true,log))[]
 ground_checker_sound(existential_private_model _)ltac:(split; [constructor|reflexivity])
 ltac:(intros x F; cbn in F; contradiction)existential_view_bounds existential_view_shapes
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 shared_bound_arguments_scoped ltac:(repeat constructor)shared_bound_arguments_locals
 existential_views_complete(existential_original_frame _)existential_source_meaning
 ltac:(intros next s log vc Member; exact Member)existential_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
Definition existential_literal_path :=RefiningArgumentPath[Lit 7;Lit 7]0
 (add_resources explicit_private_context[Storage(Cell(Lit 1)0(Some(Lit 7)))])[] .
Definition existential_consume :=consume_quantified_exposure existential_pred same_pair_nl conservative_policy ground_checker 0
 explicit_private_context existential_views[Lit 1]shared_bound_arguments 0 0 0[Lit 7]0[]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log)).
Definition existential_log :=Eval cbv in snd existential_consume.
Example existential_consume_success : existential_consume=(true,existential_log).
Proof. reflexivity. Qed.
Lemma existential_read_certificate : vc_valid existential_pred same_pair_nl
 (refining_path_vc existential_pred same_pair_nl 0 explicit_runtime 0 existential_literal_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split; [reflexivity|].
 split; [exact Heap|constructor].
Qed.
Lemma existential_transfer_certificate : vc_valid existential_pred same_pair_nl
 (HVC 0(freeze explicit_runtime)(mixed_goal existential_pred same_pair_nl(open_refining_transfer explicit_private_context 0 existential_literal_path))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Cell Tail]]]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply open_refining_transfer_meaning; split; [reflexivity|]. split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - constructor.
Qed.
Lemma existential_log_valid : log_valid existential_pred same_pair_nl existential_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [exact existential_transfer_certificate|].
 constructor; [exact existential_transfer_certificate|].
 constructor; [exact existential_read_certificate|constructor].
Qed.
Lemma existential_runtime_model rho : models existential_pred same_pair_nl rho explicit_runtime explicit_world.
Proof.
 split; [exact(proj1(explicit_runtime_model rho))|].
 split; [constructor|]. split; [constructor|]. split; [constructor|].
 constructor; [reflexivity|constructor].
Qed.
Example missing_predicate_witness_rejected :
 consume_quantified_exposure existential_pred same_pair_nl conservative_policy ground_checker 0
 explicit_private_context existential_views[Lit 1]shared_bound_arguments 0 0 0[]0[]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Example extra_predicate_witness_rejected :
 consume_quantified_exposure existential_pred same_pair_nl conservative_policy ground_checker 0
 explicit_private_context existential_views[Lit 1]shared_bound_arguments 0 0 0[Lit 7;Lit 8]0[]explicit_runtime(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Definition incorrect_existential_path :=RefiningArgumentPath[Lit 8;Lit 8]0
 (add_resources explicit_private_context[Storage(Cell(Lit 1)0(Some(Lit 8)))])[] .
Theorem incorrect_predicate_witness_certificate_invalid : ~vc_valid existential_pred same_pair_nl
 (refining_path_vc existential_pred same_pair_nl 0 explicit_runtime 0 incorrect_existential_path).
Proof.
 intro Valid; destruct(Valid zero_valuation explicit_world(existential_runtime_model _))as[owned[Sub Full]].
 apply open_refining_context_meaning in Full as[NL Rest]; discriminate NL.
Qed.
Example symbolic_witness_stays_free :
 instantiate_resource_view 0[Sym 5]existential_view=[Storage(Cell(Lit 1)0(Some(Sym 5)))] /\
 witness_fresh 0[Sym 5]=6.
Proof. split; reflexivity. Qed.
Example witness_does_not_capture_older_symbol :
 instantiate_resource_view 1[Sym 5](ResourceView 1[Storage(Cell(Sym 0)0(Some(Sym 1)))])=
 [Storage(Cell(Sym 0)0(Some(Sym 5)))].
Proof. reflexivity. Qed.
Example subsequent_read_uses_distinct_symbol :
 nth_error(map(fun p=>(refined_arguments p,refined_next p))
 (expand_refining_arguments ground_checker
 (add_resources explicit_private_context(instantiate_resource_view 0[Sym 5]existential_view))
 [Lit 3][repeated_bound_read](witness_fresh 0[Sym 5])))1=Some([Sym 6],7).
Proof. reflexivity. Qed.
Local Opaque consume_quantified_exposure existential_log.
Theorem existential_consumption_transfers_original : exists pc out,
 source_argument_nl same_pair_nl zero_valuation[Lit 1]explicit_world shared_bound_arguments 0 /\
 symbolic_models existential_pred zero_valuation(freeze out)(transfer explicit_world pc) /\
 ~wperm(transfer explicit_world pc)1.
Proof.
 destruct(@consume_quantified_exposure_sound existential_pred same_pair_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context existential_original existential_views[Lit 1]shared_bound_arguments 0 0 0[Lit 7]0[]explicit_runtime explicit_world
 (PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log))existential_log
 ground_checker_sound(conservative_policy_sound _)(existential_runtime_model _)
 ltac:(split; [constructor|discriminate])(existential_private_model _)
 ltac:(intros x F; cbn in F; contradiction)existential_view_bounds
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)shared_bound_arguments_scoped
 existential_views_sound ltac:(intros s log vc Member; exact Member)existential_consume_success existential_log_valid)
 as[pc[pe[out[ll[lf[Frame[Source[Sub[Explicit[Sube[After Rest]]]]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|].
 intros[Own NotTaken]; apply NotTaken,Sube.
 destruct Explicit as[pr[pt[D[J[[v[NZ[Mem Foot]]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
Qed.

Definition nested_exposure_world :=World
 (fun a=>if Nat.eq_dec a 3 then Some(0,Some 8)else wmem explicit_world a)
 (fun a=>a=1 \/a=2 \/a=3)(fun _=>None).
Definition nested_exposure_nl : nl_interpretation :=fun _ values _=>values=[7;8].
Definition nested_exposure_arguments :=[BRead(BValue(QBound 0))0;BRead(BValue(QBound 1))0].
Example predicate_and_read_ranges_are_distinct :
 nth_error(map(fun p=>(refined_arguments p,refined_next p))
 (expand_refining_arguments ground_checker(add_resources explicit_private_context(view_resources existential_view))
 [Lit 1;Lit 3]nested_exposure_arguments 1))1=Some([Sym 0;Sym 1],2).
Proof. reflexivity. Qed.
Lemma nested_exposure_source : source_argument_nl nested_exposure_nl zero_valuation[Lit 1;Lit 3]
 nested_exposure_world nested_exposure_arguments 0.
Proof.
 exists[7;8]; split; [|reflexivity]. constructor.
 - eapply BE_read with(p:=1); [apply BE_value; reflexivity|left; reflexivity|discriminate|reflexivity].
 - constructor; [|constructor].
   eapply BE_read with(p:=3); [apply BE_value; reflexivity|right; right; reflexivity|discriminate|reflexivity].
Qed.
Theorem nested_existential_read_closure_has_model : exists owned,
 mixed_meaning existential_pred nested_exposure_nl zero_valuation[]nested_exposure_world
 (compile_quantified_exposure ground_checker explicit_private_context existential_views[Lit 1;Lit 3]nested_exposure_arguments 0 0)owned /\
 subperm owned(wperm nested_exposure_world).
Proof.
 eapply source_quantified_exposure_compile with(original:=existential_original).
 - exact ground_checker_sound.
 - split; [exists(fun a=>a=2); split; [intros a H; right; left; exact H|exact(explicit_private_heap zero_valuation)]|].
   split; [constructor|]. split; [constructor|]. split; constructor.
 - intros x F; cbn in F; contradiction.
 - exact existential_view_bounds.
 - exact existential_view_shapes.
 - intros x F; cbn in F; contradiction.
 - intros x F; cbn in F; contradiction.
 - repeat constructor; cbn; lia.
 - repeat constructor.
 - repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I.
 - exact existential_views_complete.
 - exists(fun a=>a=2),(fun a=>a=1); split; [exact(explicit_private_heap zero_valuation)|]. split.
   + exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
     split; [intro a; tauto|]. split.
     * exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
     * intros a F; contradiction.
   + split; [intros a A B; congruence|]. split; [intros a H; right; left; exact H|intros a H; left; exact H].
 - exact nested_exposure_source.
Qed.
