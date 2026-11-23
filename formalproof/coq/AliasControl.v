From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  QuantifiedSupport ProductionBinders ResourceProduction Expand ControlExpansion AliasLoad ElaborationClosure ElaborationInterface ControlElaboration.
Import ListNotations.
Set Implicit Arguments.

Fixpoint expand_alias_expr check s e n := match e with
  | EValue t=>[PathExpansion(Expansion t n[])[]]
  | ELocal x T=>match get_local x(gamma(freeze s))with Some a=>expand_alias_load check s a T n|None=>[]end
  | ERead e T=>flat_map(fun head=>map(join_path(fun _ v=>v)head)
      (expand_alias_load check(expanded_state s(path_out head))(expanded_value(path_out head))T(expanded_next(path_out head))))
      (expand_alias_expr check s e n)
  | EUnary op e=>map(unary_path op)(expand_alias_expr check s e n)
  | EBinary op a b=>flat_map(fun head=>map(join_path(Binary op)head)
      (expand_alias_expr check(expanded_state s(path_out head))b(expanded_next(path_out head))))(expand_alias_expr check s a n) end.
Fixpoint expand_alias_control check s e n := match e with
  | CAtom e=>expand_alias_expr check s e n
  | CIf g a b=>flat_map(fun head=>
      map(guard_path true head)(expand_alias_control check(expanded_state s(path_out head))a(expanded_next(path_out head)))++
      map(guard_path false head)(expand_alias_control check(expanded_state s(path_out head))b(expanded_next(path_out head))))
      (expand_alias_control check s g n)
  | CUnary op e=>map(unary_path op)(expand_alias_control check s e n)
  | CBinary op a b=>flat_map(fun head=>map(join_path(Binary op)head)
      (expand_alias_control check(expanded_state s(path_out head))b(expanded_next(path_out head))))(expand_alias_control check s a n)
  | CRead e T=>flat_map(fun head=>map(join_path(fun _ v=>v)head)
      (expand_alias_load check(expanded_state s(path_out head))(expanded_value(path_out head))T(expanded_next(path_out head))))
      (expand_alias_control check s e n) end.

Theorem expand_alias_expr_correct e : forall pred nl rho check s w n p,
  symcheck_sound check ->In p(expand_alias_expr check s e n) ->path_holds rho p ->
  models pred nl rho(expanded_state s(path_out p))w ->evaluates rho w e(denote rho(expanded_value(path_out p))).
Proof.
  induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros pred nl rho check s w n p Sound Member Tests Model; cbn in Member.
  - destruct Member as[<-|[]]; constructor.
  - destruct(get_local x(gamma(freeze s)))as[a|]eqn:Get; [|contradiction].
    destruct(@expand_alias_load_correct pred nl rho check s w a T n p Sound Member Tests Model)as[Own[NZ Value]].
    econstructor; [|exact Own|exact NZ|exact Value].
    apply(@get_local_sound rho(gamma(freeze s))(wenv w)x a); [|exact Get].
    exact(proj1(proj2(proj2 Model))).
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_model in Model.
    destruct(@expand_alias_load_correct pred nl rho check(expanded_state s(path_out head))w
      (expanded_value(path_out head))T(expanded_next(path_out head))tail Sound Tail Tt Model)as[Own[NZ Value]].
    cbn; econstructor; [|exact Own|exact NZ|exact Value]. eapply IH; [exact Sound|exact Head|exact Th|].
    eapply models_added_inv; exact Model.
  - apply in_map_iff in Member as[head[<- Head]]; cbn; constructor; eapply IH; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_model in Model; cbn; constructor.
    + eapply IHa; [exact Sound|exact Head|exact Th|]; eapply models_added_inv; exact Model.
    + eapply IHb; eassumption.
Qed.
Theorem expand_alias_control_correct e : forall pred nl rho check s w n p,
  symcheck_sound check ->In p(expand_alias_control check s e n) ->path_holds rho p ->
  models pred nl rho(expanded_state s(path_out p))w ->cevaluates rho w e(denote rho(expanded_value(path_out p))).
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros pred nl rho check s w n p Sound Member Tests Model; cbn in Member.
  - constructor; eapply expand_alias_expr_correct; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_app_iff in Tail as[A|B].
    + apply in_map_iff in A as[tail[<- Tail]]. destruct(@guard_tests rho true head tail Tests)as[Th[Guard Tt]].
      change(models pred nl rho(expanded_state s(path_out(join_path(fun _ v=>v)head tail)))w)in Model.
      apply joined_model in Model; cbn; eapply CE_if_true.
      * eapply IHg; [exact Sound|exact Head|exact Th|]; eapply models_added_inv; exact Model.
      * exact Guard.
      * eapply IHa; eassumption.
    + apply in_map_iff in B as[tail[<- Tail]]. destruct(@guard_tests rho false head tail Tests)as[Th[Guard Tt]].
      change(models pred nl rho(expanded_state s(path_out(join_path(fun _ v=>v)head tail)))w)in Model.
      apply joined_model in Model; cbn; eapply CE_if_false.
      * rewrite <-Guard; eapply IHg; [exact Sound|exact Head|exact Th|]; eapply models_added_inv; exact Model.
      * eapply IHb; eassumption.
  - apply in_map_iff in Member as[head[<- Head]]; cbn; constructor; eapply IH; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_model in Model; cbn; constructor.
    + eapply IHa; [exact Sound|exact Head|exact Th|]; eapply models_added_inv; exact Model.
    + eapply IHb; eassumption.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply join_tests in Tests as[Th Tt]; apply joined_model in Model.
    destruct(@expand_alias_load_correct pred nl rho check(expanded_state s(path_out head))w
      (expanded_value(path_out head))T(expanded_next(path_out head))tail Sound Tail Tt Model)as[Own[NZ Value]].
    cbn; econstructor; [|exact Own|exact NZ|exact Value]. eapply IH; [exact Sound|exact Head|exact Th|].
    eapply models_added_inv; exact Model.
Qed.

Definition path_scoped s n p := n<=expanded_next(path_out p) /\
  bounded_state(expanded_next(path_out p))(expanded_state s(path_out p)) /\path_bounded(expanded_next(path_out p))p.
Lemma joined_path_scoped op s n head tail :
  (forall k t u,below k(term_vars t) ->below k(term_vars u) ->below k(term_vars(op t u))) ->
  path_scoped s n head ->path_scoped(expanded_state s(path_out head))(expanded_next(path_out head))tail ->
  path_scoped s n(join_path op head tail).
Proof.
  intros Op[Leh[Sh Bh]][Let[St Bt]]; split; [cbn; lia|]. split.
  - unfold expanded_state in *; cbn; rewrite <-add_resources_compose; exact St.
  - change(path_bounded(expanded_next(path_out tail))(join_path op head tail)); apply join_path_bounded; assumption.
Qed.
Lemma unary_path_scoped op s n p : path_scoped s n p ->path_scoped s n(unary_path op p).
Proof. intros[Le[State[Value Tests]]]; repeat split; assumption. Qed.
Lemma guard_path_scoped yes s n head tail : path_scoped s n head ->
  path_scoped(expanded_state s(path_out head))(expanded_next(path_out head))tail ->path_scoped s n(guard_path yes head tail).
Proof.
  intros[Leh[Sh Bh]][Let[St Bt]]; split; [cbn; lia|]. split.
  - unfold expanded_state in *; cbn; rewrite <-add_resources_compose; exact St.
  - change(path_bounded(expanded_next(path_out tail))(guard_path yes head tail)); apply guard_path_bounded; assumption.
Qed.
Theorem expand_alias_expr_bounded e : forall check s n p,
  bounded_state n s ->below n(expr_vars e) ->In p(expand_alias_expr check s e n) ->path_scoped s n p.
Proof.
  induction e as[t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n p State Vars Member; cbn in Member,Vars.
  - destruct Member as[<-|[]]; split; [cbn; lia|]. split.
    + unfold expanded_state; cbn; rewrite add_resources_nil; exact State.
    + split; [exact Vars|intros x H; contradiction].
  - destruct(get_local x(gamma(freeze s)))as[a|]eqn:Get; [|contradiction].
    apply(@expand_alias_load_bounded check s a T n p State); [eapply get_local_bounded; eassumption|exact Member].
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    pose proof(IH check s n head State Vars Head)as H; pose proof H as Scoped; destruct H as[Leh[Sh[Vh Th]]].
    eapply joined_path_scoped; [intros; assumption|exact Scoped|].
    exact(@expand_alias_load_bounded check(expanded_state s(path_out head))(expanded_value(path_out head))T
      (expanded_next(path_out head))tail Sh Vh Tail).
  - apply in_map_iff in Member as[head[<- Head]]; apply unary_path_scoped; eapply IH; eassumption.
  - apply below_app in Vars as[Va Vb]; apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    pose proof(IHa check s n head State Va Head)as H; pose proof H as Scoped; destruct H as[Leh[Sh Bh]].
    eapply joined_path_scoped; [intros; apply below_app; auto|exact Scoped|].
    eapply IHb; [exact Sh|eapply below_mono; eassumption|exact Tail].
Qed.
Theorem expand_alias_control_bounded e : forall check s n p,
  bounded_state n s ->below n(cexpr_vars e) ->In p(expand_alias_control check s e n) ->path_scoped s n p.
Proof.
  induction e as[e|g IHg a IHa b IHb|op e IH|op a IHa b IHb|e IH T]; intros check s n p State Vars Member; cbn in Member,Vars.
  - eapply expand_alias_expr_bounded; eassumption.
  - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb].
    apply in_flat_map in Member as[head[Head Tail]]; pose proof(IHg check s n head State Vg Head)as H.
    pose proof H as Scoped; destruct H as[Leh[Sh Bh]]; apply in_app_iff in Tail as[A|B].
    + apply in_map_iff in A as[tail[<- Tail]]; apply guard_path_scoped; [exact Scoped|].
      eapply IHa; [exact Sh|eapply below_mono; eassumption|exact Tail].
    + apply in_map_iff in B as[tail[<- Tail]]; apply guard_path_scoped; [exact Scoped|].
      eapply IHb; [exact Sh|eapply below_mono; eassumption|exact Tail].
  - apply in_map_iff in Member as[head[<- Head]]; apply unary_path_scoped; eapply IH; eassumption.
  - apply below_app in Vars as[Va Vb]; apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    pose proof(IHa check s n head State Va Head)as H; pose proof H as Scoped; destruct H as[Leh[Sh Bh]].
    eapply joined_path_scoped; [intros; apply below_app; auto|exact Scoped|].
    eapply IHb; [exact Sh|eapply below_mono; eassumption|exact Tail].
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    pose proof(IH check s n head State Vars Head)as H; pose proof H as Scoped; destruct H as[Leh[Sh[Vh Th]]].
    eapply joined_path_scoped; [intros; assumption|exact Scoped|].
    exact(@expand_alias_load_bounded check(expanded_state s(path_out head))(expanded_value(path_out head))T
      (expanded_next(path_out head))tail Sh Vh Tail).
Qed.

Theorem alias_control_expansion_scoped check s e start :
  bounded_state start s -> below start(cexpr_vars e) ->
  Forall (fun p=>expansion_scoped start(assertion_path p)) (expand_alias_control check s e start).
Proof.
  intros Bs Be; apply Forall_forall; intros p Member.
  destruct(@expand_alias_control_bounded e check s start p Bs Be Member) as [Le [State [Value Tests]]].
  split; [exact Le|]. apply below_app; split; cbn.
  - pose proof(bound_h State) as H; change (below(expanded_next(path_out p))
      (flat_map resource_vars(expanded_delta(path_out p)++h(freeze s)))) in H.
    rewrite flat_map_app in H; apply below_app in H; tauto.
  - apply tests_value_bounded; auto.
Qed.
(* The compiled assertion implies a defined, true evaluation in the SAME
   concrete world. Old state and newly claimed footprint must be separated;
   no resources from an unchosen branch are demanded. *)
Theorem alias_control_meaning_evaluates pred nl rho check s w e start po pc :
  symcheck_sound check -> models pred nl rho s w -> bounded_state start s -> below start(cexpr_vars e) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po(wperm w) ->
  control_meaning pred rho start(expand_alias_control check s e start) (wmem w) pc ->
  subperm pc(wperm w) -> disjoint pc po -> exists v, cevaluates rho w e v /\ v<>0.
Proof.
  intros Sound Model Bs Be Old Subo [p [Member [rho' [Agree [Delta [Tests True]]]]]] Subc D.
  assert(models pred nl rho' s w) as Model'.
  { apply (@snapshot_agree pred nl rho rho'(freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert(heap_meaning pred rho'(h(freeze s))(wmem w) po) as Old'.
  { apply (@heap_agree pred rho rho'(h(freeze s))(bounded_agreement(bound_h Bs)Agree)); exact Old. }
  assert(models pred nl rho'(expanded_state s(path_out p))w) as Expanded.
  { eapply produce_resources_sound; [exact Model'|]. exists po,pc; tauto. }
  pose proof(@expand_alias_control_correct e pred nl rho' check s w start p Sound Member Tests Expanded) as Eval.
  exists(denote rho'(expanded_value(path_out p))); split; [|exact True].
  eapply cevaluates_agree; [|exact Eval]. intros x H; apply Agree,Be,H.
Qed.
