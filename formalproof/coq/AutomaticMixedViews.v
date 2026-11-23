From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProduceCPS ResourceCaseAlgebra AutomaticResourceCases AutomaticGuardedViews
 MixedAssertions MixedProduction MixedTemplateScope BoundReadExpressions MixedResourceCases.
Import ListNotations.
Set Implicit Arguments.
Lemma mixed_case_combine_bounded n a b :below n(mixed_case_vars a) ->below n(mixed_case_vars b) ->below n(mixed_case_vars(mixed_case_combine a b)).
Proof.
 unfold mixed_case_vars; intros A B; apply below_app in A as[Af An]; apply below_app in B as[Bf Bn].
 unfold mixed_case_combine; cbn[formal_case case_nls]; rewrite flat_map_app; apply below_app; split.
 - apply combine_cases_bounded; assumption.
 - apply below_app; auto.
Qed.
Lemma mixed_case_test_bounded n t positive c :below n(term_vars t) ->below n(mixed_case_vars c) ->below n(mixed_case_vars(mixed_case_test t positive c)).
Proof.
 unfold mixed_case_vars; intros T C; apply below_app in C as[C N].
 unfold mixed_case_test; cbn[formal_case case_nls]; apply below_app; split; [apply case_test_bounded; assumption|exact N].
Qed.
Lemma mixed_case_add_nl_bounded n atom c :below n(terms_vars(nl_args atom)) ->below n(mixed_case_vars c) ->below n(mixed_case_vars(mixed_case_add_nl atom c)).
Proof.
 unfold mixed_case_vars; intros A C; apply below_app in C as[C N].
 unfold mixed_case_add_nl; cbn[formal_case case_nls flat_map]; apply below_app; split; [exact C|apply below_app; auto].
Qed.
Theorem mixed_production_cases_bounded f :forall n,below n(production_vars f) ->Forall(fun c=>below n(mixed_case_vars c))(mixed_production_cases f).
Proof.
 induction f as[|P|r|atom body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb]; intros n Bound; cbn[production_vars]in Bound; cbn[mixed_production_cases].
 - constructor; [intros x F; cbn in F; contradiction|constructor].
 - constructor; [|constructor]. unfold mixed_case_vars; cbn[formal_case case_nls flat_map]; rewrite app_nil_r,pure_case_vars; exact Bound.
 - constructor; [|constructor]. unfold mixed_case_vars,case_vars; cbn; rewrite !app_nil_r; exact Bound.
 - apply below_app in Bound as[A B]; apply Forall_map; eapply Forall_impl; [|apply IH,B].
   intros c H; apply mixed_case_add_nl_bounded; assumption.
 - apply below_app in Bound as[A B]; pose proof(IHa n A)as Ha; pose proof(IHb n B)as Hb.
   apply Forall_forall; intros c Member; apply in_flat_map in Member as[x[Mx Member]].
   apply in_map_iff in Member as[y[<- My]]. apply mixed_case_combine_bounded;
   [apply Forall_forall with(x:=x)in Ha; assumption|apply Forall_forall with(x:=y)in Hb; assumption].
 - apply below_app in Bound as[A B]; apply Forall_app; split; [apply IHa|apply IHb]; assumption.
 - apply below_app in Bound as[T Rest]; apply below_app in Rest as[A B].
   apply Forall_app; split; apply Forall_map;
   [eapply Forall_impl; [|apply IHa,A]|eapply Forall_impl; [|apply IHb,B]];
   intros c H; apply mixed_case_test_bounded; assumption.
Qed.
Theorem prepare_mixed_reflects f :forall pred nl rho env start prepared next w p,
 prepare_mixed env f start=Some(prepared,next) ->production_meaning pred nl rho w prepared p ->mixed_meaning pred nl rho(map(denote rho)env)w f p.
Proof.
 induction f as[formal|id args formal|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
 intros pred nl rho env start prepared next w p Run Meaning; cbn in Run.
 - eapply prepare_production_reflects; eassumption.
 - destruct(resolve_terms env args)as[ts|]eqn:Args; [|discriminate].
   destruct(prepare_production env formal start)as[[body last]|]eqn:Body; inversion Run; subst.
   destruct Meaning as[NL Formal]; cbn[mixed_meaning]; rewrite(@resolve_terms_sound args env rho ts Args).
   split; [exact NL|eapply prepare_production_reflects; eassumption].
 - destruct(prepare_mixed env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_mixed env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; destruct Meaning as[qa[qb[D[J[Ma Mb]]]]]; exists qa,qb; split; [exact D|].
   split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(prepare_mixed env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_mixed env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; destruct Meaning as[Ma|Mb]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - exists(rho start); exact(IH pred nl rho(Sym start::env)(S start)prepared next w p Run Meaning).
 - destruct(resolve_term env t)as[guard|]eqn:Guard; [|discriminate].
   destruct(prepare_mixed env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_mixed env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; cbn[mixed_meaning]; rewrite(@resolve_term_sound t env rho guard Guard).
   cbn[production_meaning]in Meaning; destruct(Nat.eqb(denote rho guard)0); [eapply IHb|eapply IHa]; eassumption.
Qed.
Record mixed_resource_view :=MixedResourceView {mixed_view_count:nat;mixed_view_case:mixed_resource_case}.
Definition mixed_view_bounded start v :=below(start+mixed_view_count v)(mixed_case_vars(mixed_view_case v)).
Definition mixed_view_meaning pred nl rho start v w p :=exists rho',agrees_below start rho rho' /\mixed_case_meaning pred nl rho' w(mixed_view_case v)p.
Definition automatic_mixed_views env f start :=match prepare_mixed env f start with
 |None=>None|Some(prepared,next)=>Some(map(MixedResourceView(next-start))(mixed_production_cases prepared))end.
Theorem automatic_mixed_views_bounded env f start views :below start(terms_vars env) ->below start(hformula_vars f) ->
 automatic_mixed_views env f start=Some views ->Forall(mixed_view_bounded start)views.
Proof.
 intros Env Vars Run; unfold automatic_mixed_views in Run.
 destruct(prepare_mixed env f start)as[[prepared next]|]eqn:Prepared; inversion Run; subst.
 pose proof(@prepare_mixed_monotone f env start prepared next Prepared)as Le.
 pose proof(@mixed_production_cases_bounded prepared next(@prepare_mixed_bounded f env start prepared next Env Vars Prepared))as Bounds.
 apply Forall_map; eapply Forall_impl; [|exact Bounds]. intros c Bound; unfold mixed_view_bounded; cbn[mixed_view_case mixed_view_count].
 replace(start+(next-start))with next by lia; exact Bound.
Qed.
Theorem automatic_mixed_views_meaning pred nl rho env f start views w p :
 below start(terms_vars env) ->below start(hformula_vars f) ->automatic_mixed_views env f start=Some views ->
 ((exists v,In v views /\mixed_view_meaning pred nl rho start v w p) <->
 permission_closure(mixed_meaning pred nl rho(map(denote rho)env)w f)p).
Proof.
 intros Env Vars Run; unfold automatic_mixed_views in Run.
 destruct(prepare_mixed env f start)as[[prepared next]|]eqn:Prepared; inversion Run; subst; split.
 - intros[v[Member[rho'[Agree Meaning]]]]; apply in_map_iff in Member as[c[<- Member]].
   assert(mixed_cases_meaning pred nl rho' w(mixed_production_cases prepared)p)as Normal by(exists c; auto).
   apply mixed_production_cases_meaning in Normal as[q[Equal Meaning']]; exists q; split; [exact Equal|].
   apply(@mixed_shift pred nl rho' rho env f start w q Env Vars ltac:(intros x H; symmetry; apply Agree,H)).
   eapply prepare_mixed_reflects; eassumption.
 - intros[q[Equal Meaning]].
   destruct(@prepare_mixed_realizes f pred nl rho env start prepared next w q Env Vars Prepared Meaning)as[rho'[Agree Produced]].
   assert(mixed_cases_meaning pred nl rho' w(mixed_production_cases prepared)q)as Normal.
   { apply mixed_production_cases_meaning; exists q; split; [intro a; reflexivity|exact Produced]. }
   destruct Normal as[c[Member Normal]]. exists(MixedResourceView(next-start)c); split; [apply in_map,Member|].
   exists rho'; split; [exact Agree|].
   apply(@mixed_case_equivalent pred nl rho' w c q p ltac:(intro a; symmetry; apply Equal)); exact Normal.
Qed.
Theorem scoped_mixed_prepares f :forall env start,mixed_scoped(length env)f ->exists prepared next,prepare_mixed env f start=Some(prepared,next).
Proof.
 induction f as[formal|id args formal|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros env start Scope; cbn in Scope|-*.
 - apply scoped_formula_prepares,Scope.
 - destruct Scope as[Args Formal]; destruct(@scoped_case_terms_resolve args env Args)as[ts Ts].
   destruct(@scoped_formula_prepares formal env start Formal)as[body[next Body]]. rewrite Ts,Body; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env start A)as[pa[na Ea]]; destruct(IHb env na B)as[pb[nb Eb]].
   rewrite Ea,Eb; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env start A)as[pa[na Ea]]; destruct(IHb env na B)as[pb[nb Eb]].
   rewrite Ea,Eb; eexists; eexists; reflexivity.
 - apply(IH(Sym start::env)(S start)Scope).
 - destruct Scope as[T[A B]]; destruct(scoped_term_resolves t env T)as[guard G].
   destruct(IHa env start A)as[pa[na Ea]]; destruct(IHb env na B)as[pb[nb Eb]].
   rewrite G,Ea,Eb; eexists; eexists; reflexivity.
Qed.
Theorem scoped_mixed_has_views env f start :mixed_scoped(length env)f ->exists views,automatic_mixed_views env f start=Some views.
Proof.
 intro Scope; destruct(@scoped_mixed_prepares f env start Scope)as[prepared[next Prepared]].
 unfold automatic_mixed_views; rewrite Prepared; eexists; reflexivity.
Qed.
