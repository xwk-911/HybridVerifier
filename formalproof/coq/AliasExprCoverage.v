From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad AliasControl InitializedLoadCoverage.
Import ListNotations.
Set Implicit Arguments.

Fixpoint expr_locals_covered gs e := match e with
  | EValue _=>True|ELocal x _=>exists a,get_local x gs=Some a
  | ERead e _|EUnary _ e=>expr_locals_covered gs e
  | EBinary _ a b=>expr_locals_covered gs a /\expr_locals_covered gs b end.
Lemma path_holds_shift n rho rho' p : below n(terms_vars(path_tests p)) ->agrees_below n rho rho' ->
  path_holds rho p ->path_holds rho' p.
Proof.
  intros Bound Agree Tests; apply Forall_forall; intros t Member.
  rewrite(@term_below_agree n rho rho' t(@below_flat_member term term_vars n(path_tests p)t Bound Member)Agree).
  apply Forall_forall with(x:=t)in Tests; assumption.
Qed.
Lemma expanded_join_state s op head tail :
  expanded_state s(path_out(join_path op head tail))=expanded_state(expanded_state s(path_out head))(path_out tail).
Proof. unfold expanded_state; cbn; rewrite add_resources_compose; reflexivity. Qed.
Lemma agrees_compose n m rho rho1 rho2 : n<=m ->agrees_below n rho rho1 ->agrees_below m rho1 rho2 ->agrees_below n rho rho2.
Proof. intros Le A B x Lt; rewrite B by lia; apply A,Lt. Qed.
Lemma initialized_expanded s p : initialized_heap(h(freeze s)) ->initialized_heap(expanded_delta(path_out p)) ->
  initialized_heap(h(freeze(expanded_state s(path_out p)))).
Proof. intros Old New; apply Forall_app; auto. Qed.
Theorem alias_expr_delta_initialized e : forall check s n p,
  In p(expand_alias_expr check s e n) ->initialized_heap(expanded_delta(path_out p)).
Proof.
  induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p Member; cbn in Member.
  - destruct Member as[<-|[]]; constructor.
  - destruct(get_local x(gamma(freeze s))); [eapply alias_load_delta_initialized; eassumption|contradiction].
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply Forall_app; split; [eapply alias_load_delta_initialized|eapply IH]; eassumption.
  - apply in_map_iff in Member as[head[<- Head]]; exact(IH check s n head Head).
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply Forall_app; split; [eapply IHb|eapply IHa]; eassumption.
Qed.

Theorem alias_expr_coverage e : forall pred nl rho check s w n value,
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(expr_vars e) ->
  initialized_heap(h(freeze s)) ->expr_locals_covered(gamma(freeze s))e ->evaluates rho w e value ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_alias_expr check s e n) /\path_holds rho' p /\
    models pred nl rho'(expanded_state s(path_out p))w /\denote rho'(expanded_value(path_out p))=value.
Proof.
  induction e as[t|x T|e IH T|op e IH|op a IHa b IHb];
    intros pred nl rho check s w n value Sound Model State Vars Shape Locals Eval; cbn in Vars,Locals.
  - inversion Eval; subst; exists rho,(PathExpansion(Expansion t n[])[]).
    split; [intros x Lt; reflexivity|]. split; [left; reflexivity|]. split; [constructor|].
    split; [unfold expanded_state; cbn; rewrite add_resources_nil; exact Model|reflexivity].
  - destruct Locals as[address Get]; inversion Eval; subst.
    pose proof(@get_local_sound rho(gamma(freeze s))(wenv w)x address(proj1(proj2(proj2 Model)))Get)as Addr.
    match goal with H:wenv w x=Some ?ptr |- _=>assert(ptr=denote rho address)by congruence; subst ptr end.
    destruct(proj1 Model)as[po[Sub Heap]].
    destruct(@initialized_load_coverage pred nl rho check s w address T n value po Sound Model State
      (@get_local_bounded n s x address State Get)Shape Heap Sub ltac:(assumption)ltac:(assumption)ltac:(assumption))
      as[rho'[p[pc[Agree[Member[Tests[Delta[Subc[Separate[Out Val]]]]]]]]]].
    exists rho',p; split; [exact Agree|]. split; [cbn; rewrite Get; exact Member|]. auto.
  - inversion Eval; subst.
    match goal with E:evaluates rho w e ?pointer |- _=>
      destruct(IH pred nl rho check s w n pointer Sound Model State Vars Shape Locals E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@expand_alias_expr_bounded e check s n head State Vars Head)as[Leh[Sh[Vh Bh]]].
    assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
    { apply initialized_expanded; [exact Shape|eapply alias_expr_delta_initialized; exact Head]. }
    destruct(proj1 Model1)as[po[Sub Heap]].
    destruct(@initialized_load_coverage pred nl rho1 check(expanded_state s(path_out head))w
      (expanded_value(path_out head))T(expanded_next(path_out head))value po Sound Model1 Sh Vh Shape1 Heap Sub
      ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption)ltac:(rewrite Value1; assumption))
      as[rho2[tail[pc[A2[Tail[Tt[Delta[Subc[Separate[Model2 Value2]]]]]]]]]].
    exists rho2,(join_path(fun _ v=>v)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply join_tests; split; [eapply path_holds_shift; eassumption|exact Tt]|].
    split; [rewrite expanded_join_state; exact Model2|exact Value2].
  - inversion Eval; subst.
    match goal with E:evaluates rho w e ?v |- _=>
      destruct(IH pred nl rho check s w n v Sound Model State Vars Shape Locals E)
        as[rho'[p[A[Member[Tests[Out Value]]]]]] end.
    exists rho',(unary_path op p); split; [exact A|]. split; [apply in_map; exact Member|].
    split; [exact Tests|]. split; [exact Out|cbn; rewrite Value; reflexivity].
  - apply below_app in Vars as[Va Vb]; destruct Locals as[La Lb]; inversion Eval; subst.
    match goal with E:evaluates rho w a ?v |- _=>
      destruct(IHa pred nl rho check s w n v Sound Model State Va Shape La E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@expand_alias_expr_bounded a check s n head State Va Head)as[Leh[Sh[Vh Bh]]].
    assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
    { apply initialized_expanded; [exact Shape|eapply alias_expr_delta_initialized; exact Head]. }
    match goal with E:evaluates rho w b ?u |- _=>
      assert(evaluates rho1 w b u)as Eval1 by(eapply evaluates_agree; [exact(bounded_agreement Vb A1)|exact E]);
      destruct(IHb pred nl rho1 check(expanded_state s(path_out head))w(expanded_next(path_out head))u Sound Model1 Sh
        (@below_mono n _ _ Leh Vb)Shape1 Lb Eval1)as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]] end.
    exists rho2,(join_path(Binary op)head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply join_tests; split; [eapply path_holds_shift; eassumption|exact Tt]|].
    split; [rewrite expanded_join_state; exact Model2|].
    cbn; rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
Qed.
