From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 QuantifiedAssertions BoundReadExpressions ReadArguments MixedAssertions ReadSourceAssertions ReadSourceCases
 ReadCaseArguments RefiningLoad RefiningExpressions RefiningArguments SeededReadCompilation
 ExpressionReadFootprint ControlReadFootprint ArgumentReadFootprint ExpressionFootprintReflection SeededFootprintReflection
 SourceExamples RefiningLoadExamples ExactLoadFootprintExamples ExactTraceFootprintExamples ReadPredicateExamples RecursiveReadPredicates.
Import ListNotations.
Lemma repeated_trace_addresses rho value reads :expression_reads rho initialized_unknown_world repeated_trace_expr value reads ->reads=[1;1].
Proof.
 unfold repeated_trace_expr; intro Trace.
 repeat match goal with
 |H:expression_reads _ _ (EBinary _ _ _) _ _ |- _=>inversion H; clear H; subst
 |H:expression_reads _ _ (ERead _ _) _ _ |- _=>inversion H; clear H; subst
 |H:expression_reads _ _ (EValue _) _ _ |- _=>inversion H; clear H; subst
 end; reflexivity.
Qed.
Theorem every_repeated_path_has_exact_footprint check rho path owned :
 symcheck_sound check ->In path(expand_refining_expr check exact_empty_state repeated_trace_expr 0) ->
 refining_holds rho path ->models no_pred read_nl rho(refining_state path)initialized_unknown_world ->
 heap_meaning no_pred rho(h(freeze(refining_state path)))(wmem initialized_unknown_world)owned ->
 forall x,owned x <->x=1.
Proof.
 intros Sound Member Tests Model Heap.
 destruct(@refining_expr_footprint_reflect repeated_trace_expr no_pred read_nl rho check exact_empty_state
 initialized_unknown_world 0 path owned Sound Member Tests Model Heap)as[old[reads[Old[Trace Equal]]]].
 apply repeated_trace_addresses in Trace; subst reads.
 intro x; rewrite(Equal x); unfold trace_footprint; cbn.
 assert(~old x)as Empty by exact(Old x); intuition congruence.
Qed.
Lemma borrowed_case_trace_address rho w values reads :
 argument_reads rho [] w(read_case_arguments borrowed_case)values reads ->reads=[1].
Proof.
 intro Trace; change(argument_reads rho [] w[BRead(BValue(QFree(Lit 1)))0]values reads)in Trace.
 inversion Trace as[|e es v vs head tail Bound Rest]; subst.
 inversion Rest; subst; destruct Bound as[resolved[Run Read]].
 inversion Run; subst resolved.
 repeat match goal with
 |H:control_reads _ _ (CRead _ _) _ _ |- _=>inversion H; clear H; subst
 |H:control_reads _ _ (CAtom _) _ _ |- _=>inversion H; clear H; subst
 |H:expression_reads _ _ (EValue _) _ _ |- _=>inversion H; clear H; subst
 end; reflexivity.
Qed.
Theorem every_borrowed_compilation_has_exact_footprint pred nl rho check w start owned :
 symcheck_sound check ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check borrowed_check_context borrowed_case start)owned ->
 subperm owned(wperm w) ->forall x,owned x <->x=1.
Proof.
 intros Sound Formula Sub.
 destruct(@compiled_seeded_case_exact_footprint pred nl rho check borrowed_check_context w borrowed_case start owned
 Sound (owned_predicate_context_model pred nl rho w)
 ltac:(intros x Member; cbn in Member; contradiction)ltac:(intros x Member; cbn in Member; contradiction)
 ltac:(split; [repeat constructor|constructor]) Formula Sub)
 as[rho'[logical[private[reads[Agree[Source[Private[Apart[Trace Equal]]]]]]]]].
 apply borrowed_case_trace_address in Trace; subst reads.
 destruct Source as[[values[Eval[Pure Empty]]]Conditions].
 intro x; rewrite(Equal x); cbn.
 assert(~logical x)as NotLogical by exact(Empty x).
 assert(~private x)as NotPrivate by exact(Private x).
 intuition congruence.
Qed.
Theorem borrowed_compilation_cannot_add_unread_address pred nl rho check w start owned address :
 symcheck_sound check ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check borrowed_check_context borrowed_case start)owned ->
 subperm owned(wperm w) ->address<>1 ->~owned address.
Proof.
 intros Sound Formula Sub Different Owned.
 apply Different; apply (@every_borrowed_compilation_has_exact_footprint pred nl rho check w start owned Sound Formula Sub),Owned.
Qed.
