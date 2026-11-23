From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasControl
 InitializedLoadCoverage AliasExprCoverage AliasControlCoverage RefiningLoad RefiningExpressions RefiningControl
 GuardedResourceViews ExactLoadFootprint ExpressionReadFootprint ExposedExpressionFootprint ControlReadFootprint
 RefiningHeapOrigin ReadAddressExposure.
Import ListNotations.
Set Implicit Arguments.
Theorem refining_control_exposed_footprint e : forall pred nl rho check s w n value reads old,
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(cexpr_vars e) ->
  trace_addresses_exposed rho(h(freeze s))old reads ->control_locals_covered(gamma(freeze s))e ->control_reads rho w e value reads ->
  heap_meaning pred rho(h(freeze s))(wmem w)old ->subperm old(wperm w) ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_refining_control check s e n) /\refining_holds rho' p /\
    models pred nl rho'(refining_state p)w /\denote rho'(refining_value p)=value /\
    heap_meaning pred rho'(h(freeze(refining_state p)))(wmem w)(trace_footprint old reads) /\trace_addresses_visible rho'(h(freeze(refining_state p)))reads.
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T];
    intros pred nl rho check s w n value reads old Sound Model State Vars Exposed Locals Eval Heap Sub; cbn in Vars,Locals.
  - inversion Eval; subst; eapply refining_expr_exposed_footprint; eassumption.
  - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb]; destruct Locals as[Lg[La Lb]].
    inversion Eval; subst; apply trace_exposure_app in Exposed as[HeadExposure TailExposure].
    + match goal with E:control_reads rho w g ?v ?rg |- _=>
        destruct(IHg pred nl rho check s w n v rg old Sound Model State Vg HeadExposure Lg E Heap Sub)
          as[rho1[head[A1[Head[Th[Model1[Value1[Heap1 Seen1]]]]]]]];
        assert(subperm(trace_footprint old rg)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
      destruct(@refining_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      destruct(@refining_control_structure g check s n head Head)as[Gamma KeepShape].
      assert(control_locals_covered(gamma(freeze(refining_state head)))a)as La1 by(rewrite Gamma; exact La).
      assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
      match goal with SeenHead:trace_addresses_visible _ _ ?consumed, E:control_reads rho w a value ?rs |- _=>
        assert(control_reads rho1 w a value rs)as Eval1 by(eapply control_reads_agree; [exact E|exact(bounded_agreement Va A1)]);
        assert(trace_addresses_exposed rho1(h(freeze(refining_state head)))(trace_footprint old consumed)rs)as Exposure1 by
          (eapply trace_exposure_after_reads; [apply bound_h,State|exact A1|eapply refining_control_origin; exact Head|exact TailExposure|exact Seen1]);
        destruct(IHa pred nl rho1 check(refining_state head)w(refining_next head)value rs _ Sound Model1 Sh
          (@below_mono n _ _ Leh Va)Exposure1 La1 Eval1 Heap1 Sub1)
          as[rho2[tail[A2[Tail[Tt[Model2[Value2[Heap2 Seen2]]]]]]]] end.
      exists rho2,(refining_guard true head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; left; apply in_map; exact Tail]|].
      split.
      * apply refining_guard_holds; split; [eapply refining_holds_shift; eassumption|]. split; [|exact Tt].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; assumption.
      * split; [exact Model2|]. split; [exact Value2|].
        split; [eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2]|].
        cbn[refining_guard refining_join refining_state]; apply Forall_app; split; [|exact Seen2].
        eapply trace_visibility_preserved; [apply bound_h,Sh|exact A2|eapply refining_control_origin; exact Tail|exact Seen1].
    + match goal with E:control_reads rho w g 0 ?rg |- _=>
        destruct(IHg pred nl rho check s w n 0 rg old Sound Model State Vg HeadExposure Lg E Heap Sub)
          as[rho1[head[A1[Head[Th[Model1[Value1[Heap1 Seen1]]]]]]]];
        assert(subperm(trace_footprint old rg)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
      destruct(@refining_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      destruct(@refining_control_structure g check s n head Head)as[Gamma KeepShape].
      assert(control_locals_covered(gamma(freeze(refining_state head)))a)as La1 by(rewrite Gamma; exact La).
      assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
      match goal with SeenHead:trace_addresses_visible _ _ ?consumed, E:control_reads rho w b value ?rs |- _=>
        assert(control_reads rho1 w b value rs)as Eval1 by(eapply control_reads_agree; [exact E|exact(bounded_agreement Vb A1)]);
        assert(trace_addresses_exposed rho1(h(freeze(refining_state head)))(trace_footprint old consumed)rs)as Exposure1 by
          (eapply trace_exposure_after_reads; [apply bound_h,State|exact A1|eapply refining_control_origin; exact Head|exact TailExposure|exact Seen1]);
        destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)value rs _ Sound Model1 Sh
          (@below_mono n _ _ Leh Vb)Exposure1 Lb1 Eval1 Heap1 Sub1)
          as[rho2[tail[A2[Tail[Tt[Model2[Value2[Heap2 Seen2]]]]]]]] end.
      exists rho2,(refining_guard false head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; right; apply in_map; exact Tail]|].
      split.
      * apply refining_guard_holds; split; [eapply refining_holds_shift; eassumption|]. split; [|exact Tt].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; reflexivity.
      * split; [exact Model2|]. split; [exact Value2|].
        split; [eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2]|].
        cbn[refining_guard refining_join refining_state]; apply Forall_app; split; [|exact Seen2].
        eapply trace_visibility_preserved; [apply bound_h,Sh|exact A2|eapply refining_control_origin; exact Tail|exact Seen1].
  - inversion Eval; subst.
    match goal with E:control_reads rho w e ?v ?rs |- _=>
      destruct(IH pred nl rho check s w n v rs old Sound Model State Vars Exposed Locals E Heap Sub)
        as[rho'[p[A[Member[Tests[Out[Value[Result Seen]]]]]]]] end.
    exists rho',(refining_unary op p); split; [exact A|]. split; [apply in_map; exact Member|].
    split; [exact Tests|]. split; [exact Out|]. split; [cbn; rewrite Value; reflexivity|auto].
  - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Eval; subst; apply trace_exposure_app in Exposed as[HeadExposure TailExposure].
    match goal with E:control_reads rho w a ?v ?ra |- _=>
      destruct(IHa pred nl rho check s w n v ra old Sound Model State Va HeadExposure La E Heap Sub)
        as[rho1[head[A1[Head[Th[Model1[Value1[Heap1 Seen1]]]]]]]];
      assert(subperm(trace_footprint old ra)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
    destruct(@refining_control_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
    destruct(@refining_control_structure a check s n head Head)as[Gamma KeepShape].
    assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
    match goal with SeenHead:trace_addresses_visible _ _ ?consumed, E:control_reads rho w b ?u ?rb |- _=>
      assert(control_reads rho1 w b u rb)as Eval1 by(eapply control_reads_agree; [exact E|exact(bounded_agreement Vb A1)]);
        assert(trace_addresses_exposed rho1(h(freeze(refining_state head)))(trace_footprint old consumed)rb)as Exposure1 by
          (eapply trace_exposure_after_reads; [apply bound_h,State|exact A1|eapply refining_control_origin; exact Head|exact TailExposure|exact Seen1]);
      destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)u rb _ Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Exposure1 Lb1 Eval1 Heap1 Sub1)as[rho2[tail[A2[Tail[Tt[Model2[Value2[Heap2 Seen2]]]]]]]] end.
    exists rho2,(refining_join(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
    split; [exact Model2|]. split.
    + cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
    + split; [eapply heap_footprint_equivalent; [intro z; apply trace_footprint_append|exact Heap2]|].
        cbn[refining_guard refining_join refining_state]; apply Forall_app; split; [|exact Seen2].
        eapply trace_visibility_preserved; [apply bound_h,Sh|exact A2|eapply refining_control_origin; exact Tail|exact Seen1].
  - inversion Eval; subst; apply trace_exposure_app in Exposed as[HeadExposure TailExposure].
    match goal with E:control_reads rho w e ?pointer ?rs |- _=>
      destruct(IH pred nl rho check s w n pointer rs old Sound Model State Vars HeadExposure Locals E Heap Sub)
        as[rho1[head[A1[Head[Th[Model1[Value1[Heap1 Seen1]]]]]]]];
      assert(subperm(trace_footprint old rs)(wperm w))as Sub1 by(eapply control_trace_footprint_owned; eassumption) end.
    destruct(@refining_control_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
    assert(trace_addresses_exposed rho1(h(freeze(refining_state head)))(trace_footprint old reads0)[denote rho1(refining_value head)])as LoadExposure.
    { rewrite Value1; eapply trace_exposure_after_reads; [apply bound_h,State|exact A1|eapply refining_control_origin; exact Head|exact TailExposure|exact Seen1]. }
    destruct(@exposed_load_exact pred nl rho1 check(refining_state head)w
      (refining_value head)T(refining_next head)value _ Sound Model1 Sh Vh Heap1 Sub1
      ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)(trace_exposure_load (refining_value head) LoadExposure))
      as[rho2[tail[A2[Tail[Tt[Model2[Value2 Heap2]]]]]]].
    exists rho2,(refining_join(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
    split; [exact Model2|]. split; [exact Value2|].
    split.
    + eapply heap_footprint_equivalent; [|exact Heap2]. intro z; rewrite Value1; apply trace_footprint_read.
    + cbn[refining_join refining_state]; apply Forall_app; split.
      * eapply trace_visibility_preserved; [apply bound_h,Sh|exact A2|eapply refining_load_origin; exact Tail|exact Seen1].
      * rewrite <-Value1; eapply refining_load_trace_visible; eassumption.
Qed.
