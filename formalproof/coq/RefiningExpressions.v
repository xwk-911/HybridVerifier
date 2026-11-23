From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasControl
 InitializedLoadCoverage AliasExprCoverage RefiningLoad.
Import ListNotations.
Set Implicit Arguments.

Definition refining_holds rho p := Forall(fun t=>denote rho t<>0)(refining_tests p).
Definition refining_join op head tail := RefiningLoadPath(refining_state tail)
 (op(refining_value head)(refining_value tail))(refining_next tail)(refining_tests head++refining_tests tail).
Definition refining_unary op p := RefiningLoadPath(refining_state p)(Unary op(refining_value p))
 (refining_next p)(refining_tests p).
Fixpoint expand_refining_expr check s e n := match e with
 |EValue t=>[RefiningLoadPath s t n []]
 |ELocal x T=>match get_local x(gamma(freeze s))with Some a=>expand_refining_load check s a T n|None=>[]end
 |ERead e T=>flat_map(fun head=>map(refining_join(fun _ v=>v)head)
   (expand_refining_load check(refining_state head)(refining_value head)T(refining_next head)))
   (expand_refining_expr check s e n)
 |EUnary op e=>map(refining_unary op)(expand_refining_expr check s e n)
 |EBinary op a b=>flat_map(fun head=>map(refining_join(Binary op)head)
   (expand_refining_expr check(refining_state head)b(refining_next head)))(expand_refining_expr check s a n) end.
Lemma refining_join_holds rho op head tail :
 refining_holds rho(refining_join op head tail) <->refining_holds rho head /\refining_holds rho tail.
Proof. unfold refining_holds; cbn; apply Forall_app. Qed.
Lemma refining_load_forget pred nl rho check s w a T n p :
 In p(expand_refining_load check s a T n) ->models pred nl rho(refining_state p)w ->models pred nl rho s w.
Proof.
 intros Member Model; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]]; eapply models_added_inv; exact Model.
 - apply in_map_iff in New as[[b hs][<- Member]]; destruct Model as[[po[Sub Heap]]Rest].
   split; [|exact Rest]. exists po; split; [exact Sub|]. eapply unknown_candidate_forget; eassumption.
Qed.
Theorem refining_expr_forget e : forall pred nl rho check s w n p,
 In p(expand_refining_expr check s e n) ->models pred nl rho(refining_state p)w ->models pred nl rho s w.
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros pred nl rho check s w n p Member Model; cbn in Member.
 - destruct Member as[<-|[]]; exact Model.
 - destruct(get_local x(gamma(freeze s))); [eapply refining_load_forget; eassumption|contradiction].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply IH; [exact Head|]. eapply refining_load_forget; [exact Tail|exact Model].
 - apply in_map_iff in Member as[head[<- Head]]; eapply IH; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   eapply IHa; [exact Head|]. eapply IHb; [exact Tail|exact Model].
Qed.
Theorem refining_expr_correct e : forall pred nl rho check s w n p,
 symcheck_sound check ->In p(expand_refining_expr check s e n) ->refining_holds rho p ->
 models pred nl rho(refining_state p)w ->evaluates rho w e(denote rho(refining_value p)).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros pred nl rho check s w n p Sound Member Tests Model; cbn in Member.
 - destruct Member as[<-|[]]; constructor.
 - destruct(get_local x(gamma(freeze s)))as[a|]eqn:Get; [|contradiction].
   destruct(@refining_load_correct pred nl rho check s w a T n p Sound Member Tests Model)as[Own[NZ Value]].
   econstructor; [|exact Own|exact NZ|exact Value].
   eapply get_local_sound; [|exact Get].
   pose proof(@refining_load_forget pred nl rho check s w a T n p Member Model)as Old.
   exact(proj1(proj2(proj2 Old))).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt].
   destruct(@refining_load_correct pred nl rho check(refining_state head)w
    (refining_value head)T(refining_next head)tail Sound Tail Tt Model)as[Own[NZ Value]].
   cbn; econstructor; [|exact Own|exact NZ|exact Value]. eapply IH; [exact Sound|exact Head|exact Th|].
   eapply refining_load_forget; eassumption.
 - apply in_map_iff in Member as[head[<- Head]]; cbn; constructor; eapply IH; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   apply refining_join_holds in Tests as[Th Tt]; cbn; constructor.
   + eapply IHa; [exact Sound|exact Head|exact Th|]; eapply refining_expr_forget; eassumption.
   + eapply IHb; eassumption.
Qed.
Definition refining_scoped n p := n<=refining_next p /\bounded_state(refining_next p)(refining_state p) /\
 below(refining_next p)(term_vars(refining_value p)) /\below(refining_next p)(terms_vars(refining_tests p)).
Lemma refining_join_scoped n op head tail :
 (forall k t u,below k(term_vars t)->below k(term_vars u)->below k(term_vars(op t u))) ->
 refining_scoped n head ->refining_scoped(refining_next head)tail ->refining_scoped n(refining_join op head tail).
Proof.
 intros Op[Leh[Sh[Vh Th]]][Let[St[Vt Tt]]]; split; [cbn; lia|]. split; [exact St|]. split.
 - apply Op; [eapply below_mono; [exact Let|exact Vh]|exact Vt].
 - unfold terms_vars; cbn; rewrite flat_map_app; apply below_app; split.
   + eapply below_mono; [exact Let|exact Th].
   + exact Tt.
Qed.
Theorem refining_expr_bounded e : forall check s n p,
 bounded_state n s ->below n(expr_vars e) ->In p(expand_refining_expr check s e n) ->refining_scoped n p.
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p State Vars Member; cbn in Vars,Member.
 - destruct Member as[<-|[]]; split; [cbn; lia|]. split; [exact State|]. split; [exact Vars|intros x F; contradiction].
 - destruct(get_local x(gamma(freeze s)))as[a|]eqn:Get; [|contradiction].
   eapply refining_load_bounded; [exact State|eapply get_local_bounded; eassumption|exact Member].
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   pose proof(IH check s n head State Vars Head)as H; destruct H as[Le[St[Vt Tests]]].
   eapply refining_join_scoped; [intros; assumption|exact(conj Le(conj St(conj Vt Tests)))|].
   eapply refining_load_bounded; eassumption.
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head State Vars Head).
 - apply below_app in Vars as[Va Vb]; apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   pose proof(IHa check s n head State Va Head)as H; destruct H as[Le[St[Vt Tests]]].
   eapply refining_join_scoped.
   + intros k t u Bt Bu; apply below_app; auto.
   + exact(conj Le(conj St(conj Vt Tests))).
   + eapply IHb; [exact St|eapply below_mono; [exact Le|exact Vb]|exact Tail].
Qed.

Lemma refining_load_gamma check s a T n p :
 In p(expand_refining_load check s a T n) ->gamma(freeze(refining_state p))=gamma(freeze s).
Proof.
 intro Member; apply in_app_iff in Member as[Old|New];
 [apply in_map_iff in Old as[q[<- Member]]|apply in_map_iff in New as[[b hs][<- Member]]]; reflexivity.
Qed.
Lemma refining_load_storage check s a T n p :
 Forall storage_resource(h(freeze s)) ->In p(expand_refining_load check s a T n) ->
 Forall storage_resource(h(freeze(refining_state p))).
Proof.
 intros Shape Member; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]]; apply Forall_app; split; [|exact Shape].
   pose proof(@alias_load_delta_initialized check s a T n q Member)as Initialized.
   eapply Forall_impl; [|exact Initialized]. intros r Init; destruct r as[[b U[v|]]|id args]; cbn in *; tauto.
 - apply in_map_iff in New as[[b hs][<- Member]]; cbn.
   destruct(@unknown_candidate_witness _ T(Sym n)b hs Member)as[pre[post[Old ->]]].
   rewrite Old in Shape; apply Forall_app in Shape as[Pre Rest]; inversion Rest; subst.
   apply Forall_app; split; [exact Pre|constructor; assumption].
Qed.
Theorem refining_expr_structure e : forall check s n p,
 In p(expand_refining_expr check s e n) ->
 gamma(freeze(refining_state p))=gamma(freeze s) /\
 (Forall storage_resource(h(freeze s))->Forall storage_resource(h(freeze(refining_state p)))).
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p Member; cbn in Member.
 - destruct Member as[<-|[]]; split; [reflexivity|auto].
 - destruct(get_local x(gamma(freeze s))); [|contradiction]; split.
   + eapply refining_load_gamma; eassumption.
   + intro Shape; eapply refining_load_storage; eassumption.
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   destruct(IH check s n head Head)as[Gamma Shape]; split.
   + cbn; rewrite(@refining_load_gamma check(refining_state head)(refining_value head)T(refining_next head)tail Tail); exact Gamma.
   + intro Storage; apply Shape in Storage; cbn; eapply refining_load_storage; eassumption.
 - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
 - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
   destruct(IHa check s n head Head)as[Ga Sa]; destruct(IHb check(refining_state head)(refining_next head)tail Tail)as[Gb Sb].
   split; [cbn; congruence|auto].
Qed.
Lemma refining_holds_shift n rho rho' p :
 below n(terms_vars(refining_tests p)) ->agrees_below n rho rho' ->refining_holds rho p ->refining_holds rho' p.
Proof.
 intros Bound Agree Tests; apply Forall_forall; intros t Member.
 rewrite(@term_below_agree n rho rho' t(@below_flat_member term term_vars n(refining_tests p)t Bound Member)Agree).
 apply Forall_forall with(x:=t)in Tests; assumption.
Qed.
Theorem refining_expr_coverage e : forall pred nl rho check s w n value,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(expr_vars e) ->
 Forall storage_resource(h(freeze s)) ->expr_locals_covered(gamma(freeze s))e ->evaluates rho w e value ->
 exists rho' p,agrees_below n rho rho' /\In p(expand_refining_expr check s e n) /\refining_holds rho' p /\
 models pred nl rho'(refining_state p)w /\denote rho'(refining_value p)=value.
Proof.
 induction e as[t|x T|e IH T|op e IH|op a IHa b IHb];
 intros pred nl rho check s w n value Sound Model State Vars Shape Locals Eval; cbn in Vars,Locals.
 - inversion Eval; subst; exists rho,(RefiningLoadPath s t n []); split; [intros x Lt; reflexivity|].
   split; [left; reflexivity|]. split; [constructor|]. split; [exact Model|reflexivity].
 - destruct Locals as[address Get]; inversion Eval; subst.
   pose proof(@get_local_sound rho(gamma(freeze s))(wenv w)x address(proj1(proj2(proj2 Model)))Get)as Addr.
   match goal with H:wenv w x=Some ?ptr |- _=>assert(ptr=denote rho address)by congruence; subst ptr end.
   destruct(proj1 Model)as[po[Sub Heap]].
   destruct(@storage_load_coverage pred nl rho check s w address T n value po Sound Model State
    (@get_local_bounded n s x address State Get)Shape Heap Sub ltac:(assumption)ltac:(assumption)ltac:(assumption))
    as[rho'[p[Agree[Member[Tests[Out Val]]]]]].
   exists rho',p; split; [exact Agree|]. split; [cbn; rewrite Get; exact Member|auto].
 - inversion Eval; subst.
   match goal with E:evaluates rho w e ?pointer |- _=>
    destruct(IH pred nl rho check s w n pointer Sound Model State Vars Shape Locals E)
     as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
   destruct(@refining_expr_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
   pose proof(proj2(@refining_expr_structure e check s n head Head)Shape)as Shape1.
   destruct(proj1 Model1)as[po[Sub Heap]].
   destruct(@storage_load_coverage pred nl rho1 check(refining_state head)w
    (refining_value head)T(refining_next head)value po Sound Model1 Sh Vh Shape1 Heap Sub
    ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption))
    as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]].
   exists rho2,(refining_join(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
   split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
   split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
   split; [exact Model2|exact Value2].
 - inversion Eval; subst.
   match goal with E:evaluates rho w e ?v |- _=>
    destruct(IH pred nl rho check s w n v Sound Model State Vars Shape Locals E)
     as[rho'[p[A[Member[Tests[Out Value]]]]]] end.
   exists rho',(refining_unary op p); split; [exact A|]. split; [apply in_map; exact Member|].
   split; [exact Tests|]. split; [exact Out|cbn; rewrite Value; reflexivity].
 - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Eval; subst.
   match goal with E:evaluates rho w a ?v |- _=>
    destruct(IHa pred nl rho check s w n v Sound Model State Va Shape La E)
     as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
   destruct(@refining_expr_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
   destruct(@refining_expr_structure a check s n head Head)as[Gamma KeepShape].
   assert(expr_locals_covered(gamma(freeze(refining_state head)))b)as Lb1 by(rewrite Gamma; exact Lb).
   match goal with E:evaluates rho w b ?u |- _=>
    assert(evaluates rho1 w b u)as Eval1 by(eapply evaluates_agree; [exact(bounded_agreement Vb A1)|exact E]);
    destruct(IHb pred nl rho1 check(refining_state head)w(refining_next head)u Sound Model1 Sh
     (@below_mono n _ _ Leh Vb)(KeepShape Shape)Lb1 Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]] end.
   exists rho2,(refining_join(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
   split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
   split; [apply refining_join_holds; split; [eapply refining_holds_shift; eassumption|exact Tt]|].
   split; [exact Model2|].
   cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
Qed.
