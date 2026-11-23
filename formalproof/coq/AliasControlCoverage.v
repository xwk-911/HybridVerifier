From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasControl
  InitializedLoadCoverage AliasExprCoverage.
Import ListNotations.
Set Implicit Arguments.
Fixpoint control_locals_covered gs e := match e with
  | CAtom e=>expr_locals_covered gs e
  | CIf g a b=>control_locals_covered gs g /\control_locals_covered gs a /\control_locals_covered gs b
  | CUnary _ e|CRead e _=>control_locals_covered gs e
  | CBinary _ a b=>control_locals_covered gs a /\control_locals_covered gs b end.
Lemma guard_holds_intro rho (yes:bool) head tail : path_holds rho head ->path_holds rho tail ->
  (if yes then denote rho(expanded_value(path_out head))<>0 else denote rho(expanded_value(path_out head))=0) ->
  path_holds rho(guard_path yes head tail).
Proof.
  intros Head Tail Guard; unfold path_holds,guard_path; cbn; apply Forall_app; split; [exact Head|].
  constructor; [|exact Tail]. destruct yes; cbn; [apply truth_value_nonzero|apply false_value_nonzero]; exact Guard.
Qed.
Theorem alias_control_delta_initialized e : forall check s n p,
  In p(expand_alias_control check s e n) ->initialized_heap(expanded_delta(path_out p)).
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p Member; cbn in Member.
  - eapply alias_expr_delta_initialized; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
    + apply in_map_iff in A as[tail[<- Tail]]; apply Forall_app; split; [eapply IHa|eapply IHg]; eassumption.
    + apply in_map_iff in B as[tail[<- Tail]]; apply Forall_app; split; [eapply IHb|eapply IHg]; eassumption.
  - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply Forall_app; split; [eapply IHb|eapply IHa]; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply Forall_app; split; [eapply alias_load_delta_initialized|eapply IH]; eassumption.
Qed.
Theorem alias_control_coverage e : forall pred nl rho check s w n value,
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(cexpr_vars e) ->
  initialized_heap(h(freeze s)) ->control_locals_covered(gamma(freeze s))e ->cevaluates rho w e value ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_alias_control check s e n) /\path_holds rho' p /\
    models pred nl rho'(expanded_state s(path_out p))w /\denote rho'(expanded_value(path_out p))=value.
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T];
    intros pred nl rho check s w n value Sound Model State Vars Shape Locals Eval; cbn in Vars,Locals.
  - inversion Eval; subst; eapply alias_expr_coverage; eassumption.
  - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb]; destruct Locals as[Lg[La Lb]].
    inversion Eval; subst.
    + match goal with E:cevaluates rho w g ?v |- _=>
        destruct(IHg pred nl rho check s w n v Sound Model State Vg Shape Lg E)
          as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
      destruct(@expand_alias_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
      { apply initialized_expanded; [exact Shape|eapply alias_control_delta_initialized; exact Head]. }
      match goal with E:cevaluates rho w a value |- _=>
        assert(cevaluates rho1 w a value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Va A1)|exact E]) end.
      destruct(IHa pred nl rho1 check(expanded_state s(path_out head))w(expanded_next(path_out head))value Sound Model1 Sh
        (@below_mono n _ _ Leh Va)Shape1 La Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]].
      exists rho2,(guard_path true head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; left; apply in_map; exact Tail]|].
      split.
      * apply guard_holds_intro; [eapply path_holds_shift; eassumption|exact Tt|].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; assumption.
      * split; [change(models pred nl rho2(expanded_state s(path_out(join_path(fun _ v=>v)head tail)))w);
          rewrite expanded_join_state; exact Model2|exact Value2].
    + destruct(IHg pred nl rho check s w n 0 Sound Model State Vg Shape Lg ltac:(assumption))
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]].
      destruct(@expand_alias_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
      { apply initialized_expanded; [exact Shape|eapply alias_control_delta_initialized; exact Head]. }
      match goal with E:cevaluates rho w b value |- _=>
        assert(cevaluates rho1 w b value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Vb A1)|exact E]) end.
      destruct(IHb pred nl rho1 check(expanded_state s(path_out head))w(expanded_next(path_out head))value Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Shape1 Lb Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]].
      exists rho2,(guard_path false head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; right; apply in_map; exact Tail]|].
      split.
      * apply guard_holds_intro; [eapply path_holds_shift; eassumption|exact Tt|].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; reflexivity.
      * split; [change(models pred nl rho2(expanded_state s(path_out(join_path(fun _ v=>v)head tail)))w);
          rewrite expanded_join_state; exact Model2|exact Value2].
  - inversion Eval; subst.
    match goal with E:cevaluates rho w e ?v |- _=>
      destruct(IH pred nl rho check s w n v Sound Model State Vars Shape Locals E)
        as[rho'[p[A[Member[Tests[Out Value]]]]]] end.
    exists rho',(unary_path op p); split; [exact A|]. split; [apply in_map; exact Member|].
    split; [exact Tests|]. split; [exact Out|cbn; rewrite Value; reflexivity].
  - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Eval; subst.
    match goal with E:cevaluates rho w a ?v |- _=>
      destruct(IHa pred nl rho check s w n v Sound Model State Va Shape La E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@expand_alias_control_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
    assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
    { apply initialized_expanded; [exact Shape|eapply alias_control_delta_initialized; exact Head]. }
    match goal with E:cevaluates rho w b ?u |- _=>
      assert(cevaluates rho1 w b u)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Vb A1)|exact E]);
      destruct(IHb pred nl rho1 check(expanded_state s(path_out head))w(expanded_next(path_out head))u Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Shape1 Lb Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]] end.
    exists rho2,(join_path(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply join_tests; split; [eapply path_holds_shift; eassumption|exact Tt]|].
    split; [rewrite expanded_join_state; exact Model2|].
    cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
  - inversion Eval; subst.
    match goal with E:cevaluates rho w e ?pointer |- _=>
      destruct(IH pred nl rho check s w n pointer Sound Model State Vars Shape Locals E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@expand_alias_control_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
    assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
    { apply initialized_expanded; [exact Shape|eapply alias_control_delta_initialized; exact Head]. }
    destruct(proj1 Model1)as[po[Sub Heap]].
    destruct(@initialized_load_coverage pred nl rho1 check(expanded_state s(path_out head))w
      (expanded_value(path_out head))T(expanded_next(path_out head))value po Sound Model1 Sh Vh Shape1 Heap Sub
      ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption))
      as[rho2[tail[pc[A2[Tail[Tt[Delta[Subc[Separate[Model2 Value2]]]]]]]]]].
    exists rho2,(join_path(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply join_tests; split; [eapply path_holds_shift; eassumption|exact Tt]|].
    split; [rewrite expanded_join_state; exact Model2|exact Value2].
Qed.
