From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions PredicateConsume
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 MixedAssertions MixedMatching AutomaticSeededSource SourceExposureCoverage ExposedSourceFootprint SourceValueReadTrace
 CertifiedTaggedSourceConsume TaggedSourceConsume TaggedSourceConsumeExamples
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples.
Import ListNotations.
Lemma data_original_source_certificate :vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (tagged_source_certificate(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 no_solver recursive_source_context[]source_consume_data 17 82).
Proof.
 intros rho w Model.
 destruct(proj1 Model)as[private[SubPrivate Private]].
 pose proof(proj1(proj2 Model))as Cache; inversion Cache as[|r rs First Rest]; subst.
 destruct First as[logical[SubLogical Cell]].
 assert(read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho[]w source_consume_data logical)as Source.
 { exists[1;7]; split; [repeat constructor|exact Cell]. }
 assert(disjoint logical private)as Apart.
 { pose proof Private as[pc[pe[D[J[Stored Empty]]]]].
   destruct Cell as[N[Read Foot]]; destruct Stored as[N2[Read2 Foot2]].
   intros x Own1 Own2; apply Foot in Own1; subst x; apply J in Own2 as[Own2|Own2]; [apply Foot2 in Own2; discriminate|exact(Empty 1 Own2)]. }
 destruct(@source_exposed_compilation(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho no_solver recursive_source_context w[]source_consume_data 17 logical private no_solver_sound Model
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(repeat constructor)
 ltac:(apply storage_source_exposure_coverage; [repeat constructor|]; repeat constructor; intros resolved E; inversion E; cbn; exact I)
 Source Private SubPrivate SubLogical Apart)as[owned[Formula Sub]].
 exists owned; auto.
Qed.
Definition certified_data_attempt :=consume_certified_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[]source_consume_data 17 82[]
 (fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example certified_data_runs :fst certified_data_attempt=true.
Proof. reflexivity. Qed.
Example certified_data_log_shape :snd certified_data_attempt=source_consume_data_log++
 [tagged_source_certificate(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 no_solver recursive_source_context[]source_consume_data 17 82].
Proof. reflexivity. Qed.
Theorem certified_data_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd certified_data_attempt).
Proof. rewrite certified_data_log_shape; apply Forall_app; split; [exact source_consume_data_log_valid|constructor; [exact data_original_source_certificate|constructor]]. Qed.
From HybridQCP Require Import RefiningExplicitExamples SourceFootprintReflection.
Definition null_source :=ReadAtom(ReadData 0)[BValue(QFree(Lit 0));BValue(QFree(Lit 7))].
Lemma null_source_false pred nl rho env w logical :~read_source_meaning pred nl rho env w null_source logical.
Proof.
 intros[values[Eval Atom]]; unfold arguments_evaluate in Eval.
 repeat match goal with
 |H:Forall2 _ (_::_) _ |- _=>inversion H; subst; clear H
 |H:Forall2 _ [] _ |- _=>inversion H; subst; clear H
 |H:bound_evaluates _ _ _ (BValue _) _ |- _=>inversion H; subst; clear H
 end; cbn in *.
 repeat match goal with H:Some _=Some _ |- _=>inversion H; subst; clear H end.
 exact((proj1 Atom)eq_refl).
Qed.
Lemma original_context_model pred nl rho :models pred nl rho recursive_source_context explicit_world.
Proof.
 split.
 - exists(fun a=>a=2); split; [intros a H; right; exact H|].
   exists(fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|]; split; [intro a; tauto|].
   split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
 - split.
   + constructor; [|constructor]. exists(fun a=>a=1); split; [intros a H; left; exact H|].
     split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
   + split; [constructor|]; split; constructor.
Qed.
Definition certified_null_attempt :=consume_certified_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[]null_source 17 84[](fun _ ll=>(true,ll)).
Example certified_null_emits_checks :fst certified_null_attempt=true.
Proof. reflexivity. Qed.
Theorem certified_null_log_invalid :~log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd certified_null_attempt).
Proof.
 intro Valid.
 destruct(@certified_tagged_source_evidence 0 no_solver no_solver nested_exposure_table recursive_source_nl(fun _ _=>false)(fun _=>true)
 recursive_source_context[]null_source 17 84[](fun _ ll=>(true,ll))(snd certified_null_attempt)(fun _=>0)explicit_world
 (original_context_model _ _ _)ltac:(intros out ll v H; exact H)eq_refl Valid)as[owned[Sub Formula]].
 destruct(@compiled_seeded_source_exact_footprint(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (fun _=>0)no_solver recursive_source_context explicit_world[]null_source 17 owned no_solver_sound(original_context_model _ _ _)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)Formula Sub)
 as(logical & private & reads & Trace & Rest).
 apply(@null_source_false(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(fun _=>0)[]explicit_world logical).
 eapply source_value_trace_erases; exact Trace.
Qed.
