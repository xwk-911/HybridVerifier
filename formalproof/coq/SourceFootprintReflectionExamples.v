From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions MixedAssertions AutomaticSeededSource
 BoundValueReadTrace SourceValueReadTrace ReadCaseValueTrace SourceFootprintReflection SourceExamples
 ExactLoadFootprintExamples SourceTraceNormalizationExamples.
Import ListNotations.
Lemma reorder_argument_trace_unique rho a values reads :argument_value_reads rho[]reorder_world[reorder_read a]values reads ->reads=[a].
Proof.
 intro Trace; unfold reorder_read in Trace.
 repeat match goal with
 | H:argument_value_reads _ _ _ _ _ _ |- _=>inversion H; clear H; subst
 | H:bound_value_reads _ _ _ _ _ _ |- _=>inversion H; clear H; subst
 end; cbn in *; congruence.
Qed.
Lemma reorder_source_trace_unique rho p reads :source_value_trace no_pred reorder_nl rho[]reorder_world reorder_formula p reads ->
 empty p /\reads=[2;1].
Proof.
 intros[values[head[tail[Head[NL[[bodyvalues[Tail Meaning]]Eq]]]]]].
 apply reorder_argument_trace_unique in Head; apply reorder_argument_trace_unique in Tail.
 split; [exact(proj2 Meaning)|rewrite Eq,Head,Tail; reflexivity].
Qed.
Lemma reorder_empty_context_model rho :models no_pred reorder_nl rho exact_empty_state reorder_world.
Proof.
 split; [exists(fun _=>False); split; intros x F; contradiction|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem every_reordered_source_compilation_has_exact_permissions rho check start owned :
 symcheck_sound check ->mixed_meaning no_pred reorder_nl rho[]reorder_world
 (compile_seeded_source check exact_empty_state []reorder_formula start)owned ->subperm owned(wperm reorder_world) ->
 forall x,owned x <->x=1 \/x=2.
Proof.
 intros Sound Formula Sub.
 destruct(@compiled_seeded_source_exact_footprint no_pred reorder_nl rho check exact_empty_state reorder_world []reorder_formula start owned
 Sound(reorder_empty_context_model rho)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(intros x F; contradiction)Formula Sub)as[logical[private[reads[Trace[Private[Apart Exact]]]]]].
 destruct(reorder_source_trace_unique rho logical reads Trace)as[Empty Reads]; subst reads.
 change(empty private)in Private.
 intro x; rewrite(Exact x); specialize(Empty x); specialize(Private x); cbn; intuition congruence.
Qed.
Theorem reordered_source_compilation_cannot_add_address rho check start owned x :
 symcheck_sound check ->mixed_meaning no_pred reorder_nl rho[]reorder_world
 (compile_seeded_source check exact_empty_state []reorder_formula start)owned ->subperm owned(wperm reorder_world) ->
 x<>1 ->x<>2 ->~owned x.
Proof.
 intros Sound Formula Sub A B Own.
 apply(@every_reordered_source_compilation_has_exact_permissions rho check start owned Sound Formula Sub x)in Own; tauto.
Qed.
