From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 QuantifiedAssertions BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningExpressions RefiningControl RefiningArguments
 RefiningHeapOrigin PredicatePrecision GuardedResourceViews ExpressionReadFootprint ControlReadFootprint ArgumentReadFootprint
 ReadAddressExposure ExposedArgumentFootprint SourceExamples RefiningLoadExamples RefiningExplicitExamples RefiningPredicateExamples.
Import ListNotations.
Definition opaque_only_state :=State(Snapshot true[][Predicate 0 []][][][])[] .
Definition exposed_repeated_argument :=BRead(BValue(QBound 0))1.
Definition exposed_repeated_arguments :=[exposed_repeated_argument;exposed_repeated_argument].
Lemma opaque_only_heap rho :heap_meaning opaque_pred rho(h(freeze opaque_only_state))(wmem explicit_world)(fun x=>x=1).
Proof.
 exists(fun x=>x=1),(fun _=>False); split; [intros x H F; contradiction|].
 split; [intro x; tauto|]. split.
 - left; split; [discriminate|]. split; [reflexivity|intro x; reflexivity].
 - intros x F; contradiction.
Qed.
Lemma opaque_only_model rho :models opaque_pred nine_nl rho opaque_only_state explicit_world.
Proof.
 split; [exists(fun x=>x=1); split; [intros x H; left; exact H|apply opaque_only_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Example opaque_only_not_storage :~Forall storage_resource(h(freeze opaque_only_state)).
Proof. intro Shape; inversion Shape; contradiction. Qed.
Lemma outside_predicate_trace_exposed rho :trace_addresses_exposed rho(h(freeze opaque_only_state))(fun x=>x=1)[2;2].
Proof. intros a[Eq|[Eq|[]]]Own; subst a; discriminate Own. Qed.
Example hidden_predicate_read_not_exposed rho :~trace_addresses_exposed rho(h(freeze opaque_only_state))(fun x=>x=1)[1].
Proof.
 intro Exposure; destruct(Exposure 1 ltac:(left; reflexivity)eq_refl)as[b[T[c[Member Eq]]]].
 destruct Member as[Impossible|[]]; discriminate Impossible.
Qed.
Lemma outside_predicate_bound_trace rho :bound_reads rho[Lit 2]explicit_world exposed_repeated_argument 9[2].
Proof.
 eexists; split; [reflexivity|].
 change(control_reads rho explicit_world(CRead(CAtom(EValue(Lit 2)))1)9([]++[2])).
 eapply CR_read; [constructor; constructor|right; reflexivity|discriminate|reflexivity].
Qed.
Lemma outside_predicate_repeated_trace rho :argument_reads rho[Lit 2]explicit_world exposed_repeated_arguments[9;9][2;2].
Proof.
 change(argument_reads rho[Lit 2]explicit_world exposed_repeated_arguments[9;9]([2]++([2]++[]))).
 constructor; [apply outside_predicate_bound_trace|constructor; [apply outside_predicate_bound_trace|constructor]].
Qed.
Theorem repeated_reads_beside_opaque_predicate rho check n :symcheck_sound check ->exists rho' path,
 agrees_below n rho rho' /\In path(expand_refining_arguments check opaque_only_state[Lit 2]exposed_repeated_arguments n) /\
 refined_arguments_hold rho' path /\models opaque_pred nine_nl rho'(refined_context path)explicit_world /\
 terms_denote rho'(refined_arguments path)=[9;9] /\
 heap_meaning opaque_pred rho'(h(freeze(refined_context path)))(wmem explicit_world)(fun x=>x=1 \/x=2) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))[2;2] /\In(Predicate 0 [])(h(freeze(refined_context path))).
Proof.
 intro Sound.
 destruct(@refining_arguments_exposed_footprint exposed_repeated_arguments opaque_pred nine_nl rho check opaque_only_state explicit_world
 [Lit 2]n[9;9][2;2](fun x=>x=1)Sound(opaque_only_model rho)ltac:(intros x F; contradiction)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)(outside_predicate_trace_exposed rho)
 ltac:(repeat constructor; intros resolved Run; inversion Run; cbn; exact I)(outside_predicate_repeated_trace rho)
 (opaque_only_heap rho)ltac:(intros x H; left; exact H))as[rho'[path[Agree[Member[Tests[Model[Values[Heap Seen]]]]]]]].
 exists rho',path; split; [exact Agree|]. split; [exact Member|]. split; [exact Tests|]. split; [exact Model|]. split; [exact Values|]. split.
 - eapply heap_footprint_equivalent; [|exact Heap]. intro x; unfold trace_footprint; cbn; intuition congruence.
 - split; [exact Seen|]. eapply refined_heap_keeps_predicate; [eapply refining_arguments_origin; exact Member|left; reflexivity].
Qed.
Example no_precision_required :~precise(opaque_pred 0 []).
Proof. exact opaque_pred_is_not_precise. Qed.
