From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasControl
 InitializedLoadCoverage AliasExprCoverage AliasControlCoverage RefiningLoad RefiningExpressions RefiningControl
 GuardedResourceViews ExactLoadFootprint ExpressionReadFootprint ExactExpressionFootprint ControlReadFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem refining_control_exact_footprint e : forall pred nl rho check s w n value reads old,
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(cexpr_vars e) ->
  Forall storage_resource(h(freeze s)) ->control_locals_covered(gamma(freeze s))e ->control_reads rho w e value reads ->
  heap_meaning pred rho(h(freeze s))(wmem w)old ->subperm old(wperm w) ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_refining_control check s e n) /\refining_holds rho' p /\
    models pred nl rho'(refining_state p)w /\denote rho'(refining_value p)=value /\
    heap_meaning pred rho'(h(freeze(refining_state p)))(wmem w)(trace_footprint old reads).
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T];
    intros pred nl rho check s w n value reads old Sound Model State Vars Shape Locals Eval Heap Sub; cbn in Vars,Locals.
  - inversion Eval; subst; eapply refining_expr_exact_footprint; eassumption.
  - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb]; destruct Locals as[Lg[La Lb]].
    inversion Eval; subst.
    + match goal with E:control_reads rho w g ?v ?rg |- _=>
        destruct(IHg pred nl rho check s w n v rg old Sound Model State Vg Shape Lg E Heap Sub)
          as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
        assert(subperm(trace_footprint old rg)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
      destruct(@refining_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      destruct(@refining_control_structure g check s n head Head)as[Gamma KeepShape].
      pose proof(KeepShape Shape)as Shape1.
      assert(control_locals_covered(gamma(freeze(refining_state head)))a)as La1 by(rewrite Gamma; exact La).
      assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
      match goal with E:control_reads rho w a value ?rs |- _=>
        assert(control_reads rho1 w a value rs)as Eval1 by(eapply control_reads_agree; [exact E|exact(bounded_agreement Va A1)]);
        destruct(IHa pred nl rho1 check(refining_state head)w(refining_next head)value rs _ Sound Model1 Sh
          (@below_mono n _ _ Leh Va)Shape1 La1 Eval1 Heap1 Sub1)
          as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]] end.
      exists rho2,(refining_guard true head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; left; apply in_map; exact Tail]|].
      split.
      * apply refining_guard_holds; split; [eapply refining_holds_shift; eassumption|]. split; [|exact Tt].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; assumption.
      * split; [exact Model2|]. split; [exact Value2|].
        eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2].
    + match goal with E:control_reads rho w g 0 ?rg |- _=>
        destruct(IHg pred nl rho check s w n 0 rg old Sound Model State Vg Shape Lg E Heap Sub)
          as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
        assert(subperm(trace_footprint old rg)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
      destruct(@refining_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      destruct(@refining_control_structure g check s n head Head)as[Gamma KeepShape].
      pose proof(KeepShape Shape)as Shape1.
      assert(control_locals_covered(gamma(freeze(refining_state head)))a)as La1 by(rewrite Gamma; exact La).
      assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
      match goal with E:control_reads rho w b value ?rs |- _=>
        assert(control_reads rho1 w b value rs)as Eval1 by(eapply control_reads_agree; [exact E|exact(bounded_agreement Vb A1)]);
        destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)value rs _ Sound Model1 Sh
          (@below_mono n _ _ Leh Vb)Shape1 Lb1 Eval1 Heap1 Sub1)
          as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]] end.
      exists rho2,(refining_guard false head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; right; apply in_map; exact Tail]|].
      split.
      * apply refining_guard_holds; split; [eapply refining_holds_shift; eassumption|]. split; [|exact Tt].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; reflexivity.
      * split; [exact Model2|]. split; [exact Value2|].
        eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2].
  - inversion Eval; subst.
    match goal with E:control_reads rho w e ?v ?rs |- _=>
      destruct(IH pred nl rho check s w n v rs old Sound Model State Vars Shape Locals E Heap Sub)
        as[rho'[p[A[Member[Tests[Out[Value Result]]]]]]] end.
    exists rho',(refining_unary op p); split; [exact A|]. split; [apply in_map; exact Member|].
    split; [exact Tests|]. split; [exact Out|]. split; [cbn; rewrite Value; reflexivity|exact Result].
  - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Eval; subst.
    match goal with E:control_reads rho w a ?v ?ra |- _=>
      destruct(IHa pred nl rho check s w n v ra old Sound Model State Va Shape La E Heap Sub)
        as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
      assert(subperm(trace_footprint old ra)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
    destruct(@refining_control_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
    destruct(@refining_control_structure a check s n head Head)as[Gamma KeepShape].
    pose proof(KeepShape Shape)as Shape1.
    assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
    match goal with E:control_reads rho w b ?u ?rb |- _=>
      assert(control_reads rho1 w b u rb)as Eval1 by(eapply control_reads_agree; [exact E|exact(bounded_agreement Vb A1)]);
      destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)u rb _ Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Shape1 Lb1 Eval1 Heap1 Sub1)as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]] end.
    exists rho2,(refining_join(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
    split; [exact Model2|]. split.
    + cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
    + eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2].
  - inversion Eval; subst.
    match goal with E:control_reads rho w e ?pointer ?rs |- _=>
      destruct(IH pred nl rho check s w n pointer rs old Sound Model State Vars Shape Locals E Heap Sub)
        as[rho1[head[A1[Head[Th[Model1[Value1 Heap1]]]]]]];
      assert(subperm(trace_footprint old rs)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
    destruct(@refining_control_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
    pose proof(proj2(@refining_control_structure e check s n head Head)Shape)as Shape1.
    destruct(@storage_load_exact pred nl rho1 check(refining_state head)w
      (refining_value head)T(refining_next head)value _ Sound Model1 Sh Vh Shape1 Heap1 Sub1
      ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption))
      as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]].
    exists rho2,(refining_join(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
    split; [exact Model2|]. split; [exact Value2|].
    eapply heap_footprint_equivalent; [|exact Heap2].
    intro z; rewrite Value1; apply trace_footprint_read.
Qed.
