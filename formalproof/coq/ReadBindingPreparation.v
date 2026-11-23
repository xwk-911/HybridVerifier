From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedAssertions QuantifiedSupport ProductionBinders BoundReadExpressions ReadArguments.
Import ListNotations.
Set Implicit Arguments.
(* Resolve logical binders without evaluating reads or local-variable accesses. *)
Fixpoint prepare_bound_read env e :=match e with
 |BValue t=>option_map(fun t=>BValue(QFree t))(resolve_term env t)
 |BLocal x T=>Some(BLocal x T)
 |BRead a T=>option_map(fun a=>BRead a T)(prepare_bound_read env a)
 |BUnary op a=>option_map(BUnary op)(prepare_bound_read env a)
 |BBinary op a b=>match prepare_bound_read env a,prepare_bound_read env b with
   Some a,Some b=>Some(BBinary op a b)|_,_=>None end
 |BIf g a b=>match prepare_bound_read env g,prepare_bound_read env a,prepare_bound_read env b with
   Some g,Some a,Some b=>Some(BIf g a b)|_,_,_=>None end end.
Lemma prepared_bound_resolves e :forall env out,prepare_bound_read env e=Some out ->
 exists resolved,resolve_bound_expr env e=Some resolved /\resolve_bound_expr[]out=Some resolved.
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env out Run; cbn in Run.
 - destruct(resolve_term env t)as[u|]eqn:R; inversion Run; subst; eexists; cbn; rewrite R; split; reflexivity.
 - inversion Run; subst; eexists; split; reflexivity.
 - destruct(prepare_bound_read env a)as[aa|]eqn:A; inversion Run; subst.
   destruct(IH env aa A)as[r[R S]]; eexists; cbn; rewrite R,S; split; reflexivity.
 - destruct(prepare_bound_read env a)as[aa|]eqn:A; inversion Run; subst.
   destruct(IH env aa A)as[r[R S]]; eexists; cbn; rewrite R,S; split; reflexivity.
 - destruct(prepare_bound_read env a)as[aa|]eqn:A; destruct(prepare_bound_read env b)as[bb|]eqn:B; inversion Run; subst.
   destruct(IHa env aa A)as[r[R S]]; destruct(IHb env bb B)as[u[U V]]; eexists; cbn; rewrite R,S,U,V; split; reflexivity.
 - destruct(prepare_bound_read env g)as[gg|]eqn:G; destruct(prepare_bound_read env a)as[aa|]eqn:A;
   destruct(prepare_bound_read env b)as[bb|]eqn:B; inversion Run; subst.
   destruct(IHg env gg G)as[r[R S]]; destruct(IHa env aa A)as[u[U V]]; destruct(IHb env bb B)as[v[V1 V2]].
   eexists; cbn; rewrite R,S,U,V,V1,V2; split; reflexivity.
Qed.
Theorem prepared_bound_meaning e env out rho w value :prepare_bound_read env e=Some out ->
 (bound_evaluates rho[]w out value <->bound_evaluates rho(map(denote rho)env)w e value).
Proof.
 intro Run; destruct(prepared_bound_resolves e env Run)as[r[R S]].
 rewrite <-(@resolved_bound_evaluation e env r rho w value R),<-(@resolved_bound_evaluation out[]r rho w value S); reflexivity.
Qed.
Lemma prepared_bound_scoped e :forall env out,prepare_bound_read env e=Some out ->bound_expr_scoped 0 out.
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env out Run; cbn in Run.
 - destruct(resolve_term env t); inversion Run; subst; cbn; exact I.
 - inversion Run; subst; cbn; exact I.
 - destruct(prepare_bound_read env a)eqn:A; inversion Run; subst; cbn; eapply IH; exact A.
 - destruct(prepare_bound_read env a)eqn:A; inversion Run; subst; cbn; eapply IH; exact A.
 - destruct(prepare_bound_read env a)eqn:A; destruct(prepare_bound_read env b)eqn:B; inversion Run; subst; cbn; split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(prepare_bound_read env g)eqn:G; destruct(prepare_bound_read env a)eqn:A; destruct(prepare_bound_read env b)eqn:B;
   inversion Run; subst; cbn; split; [eapply IHg; exact G|split; [eapply IHa|eapply IHb]; eassumption].
Qed.
Lemma prepared_bound_vars e :forall env out n,below n(terms_vars env) ->below n(bound_expr_vars e) ->
 prepare_bound_read env e=Some out ->below n(bound_expr_vars out).
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env out n Env Vars Run; cbn in Run,Vars.
 - destruct(resolve_term env t)eqn:R; inversion Run; subst; cbn; eapply resolve_term_bounded; eassumption.
 - inversion Run; subst; cbn; intros x' F; contradiction.
 - destruct(prepare_bound_read env a)eqn:A; inversion Run; subst; cbn; eapply IH; eassumption.
 - destruct(prepare_bound_read env a)eqn:A; inversion Run; subst; cbn; eapply IH; eassumption.
 - apply below_app in Vars as[A B]; destruct(prepare_bound_read env a)eqn:Ra; destruct(prepare_bound_read env b)eqn:Rb; inversion Run; subst.
   apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
 - apply below_app in Vars as[G Rest]; apply below_app in Rest as[A B].
   destruct(prepare_bound_read env g)eqn:Rg; destruct(prepare_bound_read env a)eqn:Ra; destruct(prepare_bound_read env b)eqn:Rb; inversion Run; subst.
   apply below_app; split; [eapply IHg; eassumption|apply below_app; split; [eapply IHa|eapply IHb]; eassumption].
Qed.
Lemma scoped_bound_prepares e :forall env,bound_expr_scoped(length env)e ->exists out,prepare_bound_read env e=Some out.
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env Scope; cbn in Scope|-*.
 - destruct(scoped_term_resolves t env Scope)as[u U]; rewrite U; eexists; reflexivity.
 - eexists; reflexivity.
 - destruct(IH env Scope)as[u U]; rewrite U; eexists; reflexivity.
 - destruct(IH env Scope)as[u U]; rewrite U; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env A)as[u U]; destruct(IHb env B)as[v V]; rewrite U,V; eexists; reflexivity.
 - destruct Scope as[G[A B]]; destruct(IHg env G)as[u U]; destruct(IHa env A)as[v V]; destruct(IHb env B)as[z Z]; rewrite U,V,Z; eexists; reflexivity.
Qed.
Fixpoint prepare_read_arguments env es :=match es with
 |[]=>Some[]
 |e::es=>match prepare_bound_read env e,prepare_read_arguments env es with Some e,Some es=>Some(e::es)|_,_=>None end end.
Lemma prepared_arguments_meaning es :forall env out rho w values,prepare_read_arguments env es=Some out ->
 (arguments_evaluate rho[]w out values <->arguments_evaluate rho(map(denote rho)env)w es values).
Proof.
 induction es as[|e es IH]; intros env out rho w values Run; cbn in Run.
 - inversion Run; subst; split; intro H; inversion H; constructor.
 - destruct(prepare_bound_read env e)as[a|]eqn:A; destruct(prepare_read_arguments env es)as[rest|]eqn:R; inversion Run; subst.
   destruct values as[|v vs]; [split; intro H; inversion H|].
   split; intro H; inversion H; subst; constructor.
   + apply(@prepared_bound_meaning e env a rho w v A); assumption.
   + apply(IH env rest rho w vs R); assumption.
   + apply(@prepared_bound_meaning e env a rho w v A); assumption.
   + apply(IH env rest rho w vs R); assumption.
Qed.
Lemma prepared_arguments_scoped es :forall env out,prepare_read_arguments env es=Some out ->arguments_scoped 0 out.
Proof.
 induction es as[|e es IH]; intros env out Run; cbn in Run.
 - inversion Run; constructor.
 - destruct(prepare_bound_read env e)eqn:A; destruct(prepare_read_arguments env es)eqn:R; inversion Run; subst.
   constructor; [eapply prepared_bound_scoped|eapply IH]; eassumption.
Qed.
Lemma prepared_arguments_vars es :forall env out n,below n(terms_vars env) ->below n(arguments_vars es) ->
 prepare_read_arguments env es=Some out ->below n(arguments_vars out).
Proof.
 induction es as[|e es IH]; intros env out n Env Vars Run; cbn in Run.
 - inversion Run; subst; intros x F; contradiction.
 - apply below_app in Vars as[E Es]; destruct(prepare_bound_read env e)eqn:A; destruct(prepare_read_arguments env es)eqn:R; inversion Run; subst.
   apply below_app; split; [eapply prepared_bound_vars|eapply IH]; eassumption.
Qed.
Lemma scoped_arguments_prepare es :forall env,arguments_scoped(length env)es ->exists out,prepare_read_arguments env es=Some out.
Proof.
 induction es as[|e es IH]; intros env Scope; cbn; [eexists; reflexivity|].
 inversion Scope; subst; destruct(scoped_bound_prepares e env H1)as[a A]; destruct(IH env H2)as[rest R].
 rewrite A,R; eexists; reflexivity.
Qed.
From HybridQCP Require Import ReadCPS ResourceProduction Expand ControlExpansion RefiningLoad RefiningExpressions RefiningControl RefiningArguments.
Theorem prepared_bound_expansion e env out check context start :prepare_bound_read env e=Some out ->
 expand_refining_bound check context env e start=expand_refining_bound check context[]out start.
Proof.
 intro Run; destruct(prepared_bound_resolves e env Run)as[r[R S]].
 unfold expand_refining_bound; rewrite R,S; reflexivity.
Qed.
Theorem prepared_arguments_expansion es :forall env out check context start,prepare_read_arguments env es=Some out ->
 expand_refining_arguments check context env es start=expand_refining_arguments check context[]out start.
Proof.
 induction es as[|e es IH]; intros env out check context start Run; cbn in Run.
 - inversion Run; reflexivity.
 - destruct(prepare_bound_read env e)as[a|]eqn:A; destruct(prepare_read_arguments env es)as[rest|]eqn:R; inversion Run; subst.
   cbn[expand_refining_arguments]; rewrite(@prepared_bound_expansion e env a check context start A).
   apply flat_map_ext; intro head; rewrite(IH env rest check(refining_state head)(refining_next head)R); reflexivity.
Qed.
