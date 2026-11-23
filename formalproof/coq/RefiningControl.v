From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasControl
 InitializedLoadCoverage AliasExprCoverage AliasControlCoverage RefiningLoad RefiningExpressions.
Import ListNotations.
Set Implicit Arguments.
Definition refining_guard (yes:bool) head tail := RefiningLoadPath(refining_state tail)(refining_value tail)(refining_next tail)
 (refining_tests head++Unary(if yes then truth_value else fun v=>if Nat.eqb v 0 then 1 else 0)(refining_value head)::refining_tests tail).
Fixpoint expand_refining_control check s e n := match e with
 |CAtom e=>expand_refining_expr check s e n
 |CIf g a b=>flat_map(fun head=>
   map(refining_guard true head)(expand_refining_control check(refining_state head)a(refining_next head))++
   map(refining_guard false head)(expand_refining_control check(refining_state head)b(refining_next head)))
   (expand_refining_control check s g n)
 |CUnary op e=>map(refining_unary op)(expand_refining_control check s e n)
 |CBinary op a b=>flat_map(fun head=>map(refining_join(Binary op)head)
   (expand_refining_control check(refining_state head)b(refining_next head)))(expand_refining_control check s a n)
 |CRead e T=>flat_map(fun head=>map(refining_join(fun _ v=>v)head)
   (expand_refining_load check(refining_state head)(refining_value head)T(refining_next head)))
   (expand_refining_control check s e n) end.
Lemma refining_guard_holds rho yes head tail : refining_holds rho(refining_guard yes head tail) <->
 refining_holds rho head /\(if yes then denote rho(refining_value head)<>0 else denote rho(refining_value head)=0) /\refining_holds rho tail.
Proof.
 unfold refining_holds; cbn; rewrite Forall_app,Forall_cons_iff.
 destruct yes; cbn; [rewrite truth_value_nonzero|rewrite false_value_nonzero]; reflexivity.
Qed.
Theorem refining_control_forget e : forall pred nl rho check s w n p,
 In p(expand_refining_control check s e n) ->models pred nl rho(refining_state p)w ->models pred nl rho s w.
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros pred nl rho check s w n p Member Model; cbn in Member.
 - eapply refining_expr_forget; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; eapply IHg; [exact Head|]. eapply IHa; [exact Tail|exact Model].
   + apply in_map_iff in B as[tail[<- Tail]]; eapply IHg; [exact Head|]. eapply IHb; [exact Tail|exact Model].
 - apply in_map_iff in Member as[head[<- Head]]; eapply IH; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply IHa; [exact Head|]. eapply IHb; [exact Tail|exact Model].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply IH; [exact Head|]. eapply refining_load_forget; [exact Tail|exact Model].
Qed.
Theorem refining_control_correct e : forall pred nl rho check s w n p,
 symcheck_sound check ->In p(expand_refining_control check s e n) ->refining_holds rho p ->
 models pred nl rho(refining_state p)w ->cevaluates rho w e(denote rho(refining_value p)).
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros pred nl rho check s w n p Sound Member Tests Model; cbn in Member.
 - constructor; eapply refining_expr_correct; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; apply refining_guard_holds in Tests as[Th[Guard Tt]].
     cbn; eapply CE_if_true.
     * eapply IHg; [exact Sound|exact Head|exact Th|]; eapply refining_control_forget; [exact Tail|exact Model].
     * exact Guard.
     * eapply IHa; eassumption.
   + apply in_map_iff in B as[tail[<- Tail]]; apply refining_guard_holds in Tests as[Th[Guard Tt]].
     cbn; eapply CE_if_false.
     * rewrite <-Guard; eapply IHg; [exact Sound|exact Head|exact Th|]; eapply refining_control_forget; [exact Tail|exact Model].
     * eapply IHb; eassumption.
 - apply in_map_iff in Member as[head[<- Head]]; cbn; constructor; eapply IH; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt]; cbn; constructor.
   + eapply IHa; [exact Sound|exact Head|exact Th|]; eapply refining_control_forget; [exact Tail|exact Model].
   + eapply IHb; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(@refining_load_correct pred nl rho check(refining_state head)w
    (refining_value head)T(refining_next head)tail Sound Tail Tt Model)as[Own[NZ Value]].
   cbn; econstructor; [|exact Own|exact NZ|exact Value]. eapply IH; [exact Sound|exact Head|exact Th|].
   eapply refining_load_forget; eassumption.
Qed.
Lemma refining_guard_scoped n yes head tail :
 refining_scoped n head ->refining_scoped(refining_next head)tail ->refining_scoped n(refining_guard yes head tail).
Proof.
 intros[Leh[Sh[Vh Th]]][Let[St[Vt Tt]]]; split; [cbn; lia|]. split; [exact St|]. split; [exact Vt|].
 unfold terms_vars; cbn; rewrite flat_map_app; cbn; apply below_app; split.
 - eapply below_mono; [exact Let|exact Th].
 - apply below_app; split; [eapply below_mono; [exact Let|exact Vh]|exact Tt].
Qed.
Theorem refining_control_bounded e : forall check s n p,
 bounded_state n s ->below n(cexpr_vars e) ->In p(expand_refining_control check s e n) ->refining_scoped n p.
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p State Vars Member; cbn in Vars,Member.
 - eapply refining_expr_bounded; eassumption.
 - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb].
   apply in_flat_map in Member as[head[Head Tail]]; pose proof(IHg check s n head State Vg Head)as H.
   destruct H as[Le[St[Vt Tests]]]; apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; eapply refining_guard_scoped; [exact(conj Le(conj St(conj Vt Tests)))|].
     eapply IHa; [exact St|eapply below_mono; [exact Le|exact Va]|exact Tail].
   + apply in_map_iff in B as[tail[<- Tail]]; eapply refining_guard_scoped; [exact(conj Le(conj St(conj Vt Tests)))|].
     eapply IHb; [exact St|eapply below_mono; [exact Le|exact Vb]|exact Tail].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head State Vars Head).
 - apply below_app in Vars as[Va Vb]; apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   pose proof(IHa check s n head State Va Head)as H; destruct H as[Le[St[Vt Tests]]].
   eapply refining_join_scoped.
   + intros k t u Bt Bu; apply below_app; auto.
   + exact(conj Le(conj St(conj Vt Tests))).
   + eapply IHb; [exact St|eapply below_mono; [exact Le|exact Vb]|exact Tail].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   pose proof(IH check s n head State Vars Head)as H; destruct H as[Le[St[Vt Tests]]].
   eapply refining_join_scoped; [intros; assumption|exact(conj Le(conj St(conj Vt Tests)))|].
   eapply refining_load_bounded; eassumption.
Qed.
Theorem refining_control_structure e : forall check s n p,
 In p(expand_refining_control check s e n) ->
 gamma(freeze(refining_state p))=gamma(freeze s) /\
 (Forall storage_resource(h(freeze s))->Forall storage_resource(h(freeze(refining_state p)))).
Proof.
 induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p Member; cbn in Member.
 - eapply refining_expr_structure; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; destruct(IHg check s n head Head)as[Gg Sg].
   apply in_app_iff in Tail as[A|B].
   + apply in_map_iff in A as[tail[<- Tail]]; destruct(IHa check(refining_state head)(refining_next head)tail Tail)as[Ga Sa]; split; [cbn; congruence|auto].
   + apply in_map_iff in B as[tail[<- Tail]]; destruct(IHb check(refining_state head)(refining_next head)tail Tail)as[Gb Sb]; split; [cbn; congruence|auto].
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   destruct(IHa check s n head Head)as[Ga Sa]; destruct(IHb check(refining_state head)(refining_next head)tail Tail)as[Gb Sb].
   split; [cbn; congruence|auto].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   destruct(IH check s n head Head)as[Gamma Shape]; split.
   + cbn; rewrite(@refining_load_gamma check(refining_state head)(refining_value head)T(refining_next head)tail Tail); exact Gamma.
   + intro Storage; apply Shape in Storage; cbn; eapply refining_load_storage; eassumption.
Qed.

Theorem refining_control_coverage e : forall pred nl rho check s w n value,
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(cexpr_vars e) ->
  Forall storage_resource(h(freeze s)) ->control_locals_covered(gamma(freeze s))e ->cevaluates rho w e value ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_refining_control check s e n) /\refining_holds rho' p /\
    models pred nl rho'(refining_state p)w /\denote rho'(refining_value p)=value.
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T];
    intros pred nl rho check s w n value Sound Model State Vars Shape Locals Eval; cbn in Vars,Locals.
  - inversion Eval; subst; eapply refining_expr_coverage; eassumption.
  - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb]; destruct Locals as[Lg[La Lb]].
    inversion Eval; subst.
    + match goal with E:cevaluates rho w g ?v |- _=>
        destruct(IHg pred nl rho check s w n v Sound Model State Vg Shape Lg E)
          as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
      destruct(@refining_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      destruct(@refining_control_structure g check s n head Head)as[Gamma KeepShape].
      pose proof(KeepShape Shape)as Shape1.
      assert(control_locals_covered(gamma(freeze(refining_state head)))a)as La1 by(rewrite Gamma; exact La).
      assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
      match goal with E:cevaluates rho w a value |- _=>
        assert(cevaluates rho1 w a value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Va A1)|exact E]) end.
      destruct(IHa pred nl rho1 check(refining_state head)w(refining_next head)value Sound Model1 Sh
        (@below_mono n _ _ Leh Va)Shape1 La1 Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]].
      exists rho2,(refining_guard true head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; left; apply in_map; exact Tail]|].
      split.
      * apply refining_guard_holds; split; [eapply refining_holds_shift; eassumption|]. split; [|exact Tt].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; assumption.
      * split; [exact Model2|exact Value2].
    + destruct(IHg pred nl rho check s w n 0 Sound Model State Vg Shape Lg ltac:(assumption))
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]].
      destruct(@refining_control_bounded g check s n head State Vg Head)as[Leh[Sh[Vh Bh]]].
      destruct(@refining_control_structure g check s n head Head)as[Gamma KeepShape].
      pose proof(KeepShape Shape)as Shape1.
      assert(control_locals_covered(gamma(freeze(refining_state head)))a)as La1 by(rewrite Gamma; exact La).
      assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
      match goal with E:cevaluates rho w b value |- _=>
        assert(cevaluates rho1 w b value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Vb A1)|exact E]) end.
      destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)value Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Shape1 Lb1 Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]].
      exists rho2,(refining_guard false head tail); split; [eapply agrees_compose; eassumption|].
      split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_or_app; right; apply in_map; exact Tail]|].
      split.
      * apply refining_guard_holds; split; [eapply refining_holds_shift; eassumption|]. split; [|exact Tt].
        cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1; reflexivity.
      * split; [exact Model2|exact Value2].
  - inversion Eval; subst.
    match goal with E:cevaluates rho w e ?v |- _=>
      destruct(IH pred nl rho check s w n v Sound Model State Vars Shape Locals E)
        as[rho'[p[A[Member[Tests[Out Value]]]]]] end.
    exists rho',(refining_unary op p); split; [exact A|]. split; [apply in_map; exact Member|].
    split; [exact Tests|]. split; [exact Out|cbn; rewrite Value; reflexivity].
  - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Eval; subst.
    match goal with E:cevaluates rho w a ?v |- _=>
      destruct(IHa pred nl rho check s w n v Sound Model State Va Shape La E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@refining_control_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
    destruct(@refining_control_structure a check s n head Head)as[Gamma KeepShape].
    pose proof(KeepShape Shape)as Shape1.
    assert(control_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
    match goal with E:cevaluates rho w b ?u |- _=>
      assert(cevaluates rho1 w b u)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Vb A1)|exact E]);
      destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)u Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Shape1 Lb1 Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]] end.
    exists rho2,(refining_join(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
    split; [exact Model2|].
    cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
  - inversion Eval; subst.
    match goal with E:cevaluates rho w e ?pointer |- _=>
      destruct(IH pred nl rho check s w n pointer Sound Model State Vars Shape Locals E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@refining_control_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
    pose proof(proj2(@refining_control_structure e check s n head Head)Shape)as Shape1.
    destruct(proj1 Model1)as[po[Sub Heap]].
    destruct(@storage_load_coverage pred nl rho1 check(refining_state head)w
      (refining_value head)T(refining_next head)value po Sound Model1 Sh Vh Shape1 Heap Sub
      ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption))
      as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]].
    exists rho2,(refining_join(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
    split; [exact Model2|exact Value2].
Qed.
