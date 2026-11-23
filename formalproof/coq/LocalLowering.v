From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ResourceProduction Expand ElaborationClosure ElaborationInterface
  ControlExpansion ControlElaboration BoundExpression.
Import ListNotations.
Set Implicit Arguments.

(* Lower a local VALUE expression to a read of its storage ADDRESS. This uses
   gamma only; it does not read memory, demand initialized local contents, or
   hoist a local read out of a conditional/short-circuit branch. *)
Fixpoint lower_expr gs e : option expr := match e with
  | EValue t=>Some(EValue t)
  | ELocal x T=>match get_local x gs with Some a=>Some(ERead(EValue a)T) | None=>None end
  | ERead e T=>option_map(fun e=>ERead e T)(lower_expr gs e)
  | EUnary op e=>option_map(EUnary op)(lower_expr gs e)
  | EBinary op a b=>match lower_expr gs a,lower_expr gs b with
      Some a,Some b=>Some(EBinary op a b) | _,_=>None end end.
Theorem lower_expr_evaluates e : forall gs lowered rho w value,
  env_matches rho gs(wenv w) -> lower_expr gs e=Some lowered ->
  (evaluates rho w lowered value <-> evaluates rho w e value).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb]; intros gs lowered rho w value Env Lower; cbn in Lower.
  - inversion Lower; subst; reflexivity.
  - destruct(get_local x gs) as [a|] eqn:Get; [|discriminate]. inversion Lower; subst.
    pose proof(@get_local_sound rho gs(wenv w)x a Env Get) as Address; split; intro E; inversion E; subst.
    + match goal with H : evaluates _ _ (EValue a) _ |- _ => inversion H; subst end.
      econstructor; eauto.
    + match goal with H : wenv w x=Some ?p |- _ => assert(p=denote rho a) by congruence; subst p end.
      econstructor; [constructor|eassumption|eassumption|eassumption].
  - destruct(lower_expr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst.
    split; intro E; inversion E; subst; econstructor; try eassumption; apply(IH gs a rho w _ Env A); assumption.
  - destruct(lower_expr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst.
    split; intro E; inversion E; subst; constructor; apply(IH gs a rho w _ Env A); assumption.
  - destruct(lower_expr gs a) as [aa|] eqn:A; destruct(lower_expr gs b) as [bb|] eqn:B; try discriminate;
      inversion Lower; subst.
    split; intro E; inversion E; subst; constructor;
      [apply(IHa gs aa rho w _ Env A)|apply(IHb gs bb rho w _ Env B)|
       apply(IHa gs aa rho w _ Env A)|apply(IHb gs bb rho w _ Env B)]; assumption.
Qed.
Fixpoint lower_cexpr gs e : option cexpr := match e with
  | CAtom e=>option_map CAtom(lower_expr gs e)
  | CIf g y f=>match lower_cexpr gs g,lower_cexpr gs y,lower_cexpr gs f with
      Some g,Some y,Some f=>Some(CIf g y f) | _,_,_=>None end
  | CUnary op e=>option_map(CUnary op)(lower_cexpr gs e)
  | CBinary op a b=>match lower_cexpr gs a,lower_cexpr gs b with
      Some a,Some b=>Some(CBinary op a b) | _,_=>None end
  | CRead e T=>option_map(fun e=>CRead e T)(lower_cexpr gs e) end.
Theorem lower_cexpr_evaluates e : forall gs lowered rho w value,
  env_matches rho gs(wenv w) -> lower_cexpr gs e=Some lowered ->
  (cevaluates rho w lowered value <-> cevaluates rho w e value).
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T]; intros gs lowered rho w value Env Lower; cbn in Lower.
  - destruct(lower_expr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst.
    split; intro E; inversion E; subst; constructor; apply(@lower_expr_evaluates e gs a rho w _ Env A); assumption.
  - destruct(lower_cexpr gs g) as [gg|] eqn:G; destruct(lower_cexpr gs y) as [yy|] eqn:Y;
      destruct(lower_cexpr gs f) as [ff|] eqn:F; try discriminate; inversion Lower; subst.
    split; intro E; inversion E; subst.
    + eapply CE_if_true; [apply(IHg gs gg rho w _ Env G); eassumption|eassumption|apply(IHy gs yy rho w _ Env Y); eassumption].
    + eapply CE_if_false; [apply(IHg gs gg rho w _ Env G); eassumption|apply(IHf gs ff rho w _ Env F); eassumption].
    + eapply CE_if_true; [apply(IHg gs gg rho w _ Env G); eassumption|eassumption|apply(IHy gs yy rho w _ Env Y); eassumption].
    + eapply CE_if_false; [apply(IHg gs gg rho w _ Env G); eassumption|apply(IHf gs ff rho w _ Env F); eassumption].
  - destruct(lower_cexpr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst.
    split; intro E; inversion E; subst; constructor; apply(IH gs a rho w _ Env A); assumption.
  - destruct(lower_cexpr gs a) as [aa|] eqn:A; destruct(lower_cexpr gs b) as [bb|] eqn:B;
      try discriminate; inversion Lower; subst.
    split; intro E; inversion E; subst; constructor;
      [apply(IHa gs aa rho w _ Env A)|apply(IHb gs bb rho w _ Env B)|
       apply(IHa gs aa rho w _ Env A)|apply(IHb gs bb rho w _ Env B)]; assumption.
  - destruct(lower_cexpr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst.
    split; intro E; inversion E; subst; econstructor; try eassumption; apply(IH gs a rho w _ Env A); assumption.
Qed.
Definition gamma_vars gs := flat_map(fun xa:nat*term=>term_vars(snd xa))gs.
Lemma lower_expr_bounded e : forall gs lowered n,
  below n(gamma_vars gs) -> below n(expr_vars e) -> lower_expr gs e=Some lowered -> below n(expr_vars lowered).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb]; intros gs lowered n G B Lower; cbn in Lower,B.
  - inversion Lower; subst; exact B.
  - destruct(get_local x gs) as [a|] eqn:Get; [|discriminate]; inversion Lower; subst; cbn.
    exact(@below_flat_member (nat*term)(fun xa=>term_vars(snd xa)) n gs(x,a)G(get_local_member x gs Get)).
  - destruct(lower_expr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst; cbn; exact(IH gs a n G B A).
  - destruct(lower_expr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst; cbn; exact(IH gs a n G B A).
  - apply below_app in B as [Ba Bb]; destruct(lower_expr gs a) as [aa|] eqn:A;
      destruct(lower_expr gs b) as [bb|] eqn:C; try discriminate; inversion Lower; subst.
    apply below_app; split; [eapply IHa|eapply IHb]; eauto.
Qed.
Lemma lower_cexpr_bounded e : forall gs lowered n,
  below n(gamma_vars gs) -> below n(cexpr_vars e) -> lower_cexpr gs e=Some lowered -> below n(cexpr_vars lowered).
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T]; intros gs lowered n G B Lower; cbn in Lower,B.
  - destruct(lower_expr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst; cbn; exact(@lower_expr_bounded e gs a n G B A).
  - apply below_app in B as [Bg Byf]; apply below_app in Byf as [By Bf].
    destruct(lower_cexpr gs g) as [gg|] eqn:Eg; destruct(lower_cexpr gs y) as [yy|] eqn:Ey;
      destruct(lower_cexpr gs f) as [ff|] eqn:Ef; try discriminate; inversion Lower; subst.
    apply below_app; split; [eapply IHg; eauto|]. apply below_app; split; [eapply IHy|eapply IHf]; eauto.
  - destruct(lower_cexpr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst; cbn; exact(IH gs a n G B A).
  - apply below_app in B as [Ba Bb]; destruct(lower_cexpr gs a) as [aa|] eqn:A;
      destruct(lower_cexpr gs b) as [bb|] eqn:C; try discriminate; inversion Lower; subst.
    apply below_app; split; [eapply IHa|eapply IHb]; eauto.
  - destruct(lower_cexpr gs e) as [a|] eqn:A; [|discriminate]; inversion Lower; subst; cbn; exact(IH gs a n G B A).
Qed.

Definition lower_expand check context e origin := match lower_cexpr(gamma(freeze context))e with
  | Some lowered=>expand_control check context lowered origin | None=>[] end.
Theorem lower_expand_scoped check context e origin : bounded_state origin context -> below origin(cexpr_vars e) ->
  Forall(fun p=>expansion_scoped origin(assertion_path p))(lower_expand check context e origin).
Proof.
  intros Bc Be; unfold lower_expand; destruct(lower_cexpr(gamma(freeze context))e) as [lowered|] eqn:E; [|constructor].
  apply control_expansion_scoped; [exact Bc|]. eapply lower_cexpr_bounded; [apply bound_gamma,Bc|exact Be|exact E].
Qed.
(* The ambient local stores are read dependencies, not silently duplicated in
   delta. The consumer/producer interface must still supply the shown ambient
   footprint and separation obligations; this lemma does not assume them away. *)
Theorem lower_expand_evaluates pred nl rho check context w e origin po pc :
  symcheck_sound check -> models pred nl rho context w -> bounded_state origin context -> below origin(cexpr_vars e) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po -> subperm po(wperm w) ->
  formula_meaning pred rho [] (closed_control origin(lower_expand check context e origin))(wmem w)pc ->
  subperm pc(wperm w) -> disjoint pc po -> exists v, cevaluates rho w e v /\ v<>0.
Proof.
  intros Sound Model Bc Be Heap Subo Formula Subc D.
  apply(@closed_control_meaning pred rho origin(lower_expand check context e origin)(wmem w)pc
    (@lower_expand_scoped check context e origin Bc Be)) in Formula.
  unfold lower_expand in Formula; destruct(lower_cexpr(gamma(freeze context))e) as [lowered|] eqn:E.
  - assert(below origin(cexpr_vars lowered)) as Bl by (eapply lower_cexpr_bounded; [apply bound_gamma,Bc|exact Be|exact E]).
    destruct(@control_meaning_evaluates pred nl rho check context w lowered origin po pc Sound Model Bc Bl Heap Subo Formula Subc D)
      as [v [Eval Nonzero]]. exists v; split; [|exact Nonzero].
    apply(@lower_cexpr_evaluates e (gamma(freeze context))lowered rho w v (proj1(proj2(proj2 Model))) E); exact Eval.
  - destruct Formula as [p [[] Rest]].
Qed.

Definition rebind_gamma args gs := map(fun xa:nat*term=>(fst xa,Rebinding.rebind_term args(snd xa)))gs.
Lemma get_local_rebind args x gs : get_local x(rebind_gamma args gs)=option_map(Rebinding.rebind_term args)(get_local x gs).
Proof.
  induction gs as [|[y a] gs IH]; cbn; [reflexivity|]. destruct(Nat.eqb x y); [reflexivity|exact IH].
Qed.
Theorem lower_expr_rebind e : forall args gs,
  lower_expr(rebind_gamma args gs)(rebind_expr args e)=option_map(rebind_expr args)(lower_expr gs e).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb]; intros args gs; cbn.
  - reflexivity.
  - rewrite get_local_rebind; destruct(get_local x gs); reflexivity.
  - rewrite IH; destruct(lower_expr gs e); reflexivity.
  - rewrite IH; destruct(lower_expr gs e); reflexivity.
  - rewrite IHa,IHb; destruct(lower_expr gs a), (lower_expr gs b); reflexivity.
Qed.
Theorem lower_cexpr_rebind e : forall args gs,
  lower_cexpr(rebind_gamma args gs)(rebind_cexpr args e)=option_map(rebind_cexpr args)(lower_cexpr gs e).
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T]; intros args gs; cbn.
  - rewrite lower_expr_rebind; destruct(lower_expr gs e); reflexivity.
  - rewrite IHg,IHy,IHf; destruct(lower_cexpr gs g),(lower_cexpr gs y),(lower_cexpr gs f); reflexivity.
  - rewrite IH; destruct(lower_cexpr gs e); reflexivity.
  - rewrite IHa,IHb; destruct(lower_cexpr gs a),(lower_cexpr gs b); reflexivity.
  - rewrite IH; destruct(lower_cexpr gs e); reflexivity.
Qed.
(* Address parameters are obtained from gamma, not by eager value evaluation.
   The canonical resource formula includes every local read on its own path.
   Splitting retained private stores out of that footprint is a separate rule. *)
Theorem lowered_compilation_evaluates pred (nl:nl_interpretation) rho check gs e lowered origin args w pc :
  symcheck_sound check -> env_matches rho(rebind_gamma args gs)(wenv w) ->
  below origin(gamma_vars gs) -> below origin(cexpr_vars e) -> lower_cexpr gs e=Some lowered ->
  formula_meaning pred rho [] (BoundControl.rebound_control origin(compile_expression check origin lowered)args)(wmem w)pc ->
  subperm pc(wperm w) -> exists v, cevaluates rho w(rebind_cexpr args e)v /\ v<>0.
Proof.
  intros Sound Env Bg Be Lower Formula Sub.
  destruct(@rebound_compilation_evaluates pred nl rho check origin lowered args w pc Sound
    (@lower_cexpr_bounded e gs lowered origin Bg Be Lower)Formula Sub) as [v [Eval NZ]].
  exists v; split; [|exact NZ].
  apply(@lower_cexpr_evaluates (rebind_cexpr args e)(rebind_gamma args gs)(rebind_cexpr args lowered)rho w v Env).
  - rewrite lower_cexpr_rebind,Lower; reflexivity.
  - exact Eval.
Qed.

Fixpoint expr_declared gs e : Prop := match e with
  | EValue _=>True | ELocal x _=>exists a,get_local x gs=Some a
  | ERead e _ | EUnary _ e=>expr_declared gs e
  | EBinary _ a b=>expr_declared gs a /\ expr_declared gs b end.
Fixpoint cexpr_declared gs e : Prop := match e with
  | CAtom e=>expr_declared gs e
  | CIf g y f=>cexpr_declared gs g /\ cexpr_declared gs y /\ cexpr_declared gs f
  | CUnary _ e | CRead e _=>cexpr_declared gs e
  | CBinary _ a b=>cexpr_declared gs a /\ cexpr_declared gs b end.
Lemma lower_expr_defined e : forall gs, expr_declared gs e -> exists lowered,lower_expr gs e=Some lowered.
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb]; intros gs Decl; cbn in Decl |- *.
  - eexists; reflexivity.
  - destruct Decl as [a A]; rewrite A; eexists; reflexivity.
  - destruct(IH gs Decl)as [a A]; rewrite A; eexists; reflexivity.
  - destruct(IH gs Decl)as [a A]; rewrite A; eexists; reflexivity.
  - destruct Decl as [Da Db]; destruct(IHa gs Da)as[aa A]; destruct(IHb gs Db)as[bb B]; rewrite A,B; eexists; reflexivity.
Qed.
Theorem lower_cexpr_defined e : forall gs, cexpr_declared gs e -> exists lowered,lower_cexpr gs e=Some lowered.
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T]; intros gs Decl; cbn in Decl |- *.
  - destruct(@lower_expr_defined e gs Decl)as[a A]; rewrite A; eexists; reflexivity.
  - destruct Decl as [Dg [Dy Df]]; destruct(IHg gs Dg)as[gg G]; destruct(IHy gs Dy)as[yy Y];
      destruct(IHf gs Df)as[ff F]; rewrite G,Y,F; eexists; reflexivity.
  - destruct(IH gs Decl)as[a A]; rewrite A; eexists; reflexivity.
  - destruct Decl as [Da Db]; destruct(IHa gs Da)as[aa A]; destruct(IHb gs Db)as[bb B]; rewrite A,B; eexists; reflexivity.
  - destruct(IH gs Decl)as[a A]; rewrite A; eexists; reflexivity.
Qed.
Corollary declared_lowering_preserves_exact_evaluation gs e rho w :
  cexpr_declared gs e -> env_matches rho gs(wenv w) -> exists lowered,
    lower_cexpr gs e=Some lowered /\ forall value,cevaluates rho w lowered value <-> cevaluates rho w e value.
Proof.
  intros Decl Env; destruct(@lower_cexpr_defined e gs Decl)as[lowered Lower].
  exists lowered; split; [exact Lower|intro value; exact(@lower_cexpr_evaluates e gs lowered rho w value Env Lower)].
Qed.
