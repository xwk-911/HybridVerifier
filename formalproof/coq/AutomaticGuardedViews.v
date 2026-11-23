From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProduceCPS ResourceCaseAlgebra AutomaticResourceCases
 QuantifiedResourceExposure GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.
Lemma pure_case_vars P :case_vars(pure_resource_case P)=prop_vars P.
Proof.
 unfold case_vars,pure_resource_case; cbn[case_resources case_terms flat_map app].
 unfold terms_vars; induction(prop_vars P)as[|x xs IH]; cbn; [reflexivity|rewrite IH; reflexivity].
Qed.
Lemma combine_cases_bounded n a b :below n(case_vars a) ->below n(case_vars b) ->below n(case_vars(combine_cases a b)).
Proof.
 unfold case_vars; intros A B; apply below_app in A as[Ar At]; apply below_app in B as[Br Bt].
 unfold combine_cases; cbn[case_resources case_terms]; rewrite flat_map_app.
 apply below_app; split; [apply below_app; auto|].
 unfold terms_vars; rewrite flat_map_app; apply below_app; auto.
Qed.
Lemma case_test_bounded n t positive c :below n(term_vars t) ->below n(case_vars c) ->below n(case_vars(case_test t positive c)).
Proof.
 unfold case_vars; intros T C; apply below_app in C as[R A].
 unfold case_test; cbn[case_resources case_terms terms_vars flat_map]; apply below_app; split; [exact R|apply below_app; auto].
Qed.
Theorem production_cases_bounded f :forall n cases,
 below n(production_vars f) ->production_cases f=Some cases ->Forall(fun c=>below n(case_vars c))cases.
Proof.
 induction f as[|P|r|atom body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb]; intros n cases Bound Run; cbn in Run,Bound.
 - inversion Run; subst; constructor; [intros x F; cbn in F; contradiction|constructor].
 - inversion Run; subst; constructor; [rewrite pure_case_vars; exact Bound|constructor].
 - inversion Run; subst; constructor; [|constructor]. unfold case_vars; cbn; rewrite !app_nil_r; exact Bound.
 - discriminate.
 - destruct(production_cases a)as[ca|]eqn:A; [|discriminate]; destruct(production_cases b)as[cb|]eqn:B; [|discriminate].
   inversion Run; subst; apply below_app in Bound as[Ba Bb].
   pose proof(IHa n ca Ba eq_refl)as Ha; pose proof(IHb n cb Bb eq_refl)as Hb.
   apply Forall_forall; intros c Member; apply in_flat_map in Member as[x[Mx Member]].
   apply in_map_iff in Member as[y[<- My]]. apply combine_cases_bounded;
   [apply Forall_forall with(x:=x)in Ha; assumption|apply Forall_forall with(x:=y)in Hb; assumption].
 - destruct(production_cases a)as[ca|]eqn:A; [|discriminate]; destruct(production_cases b)as[cb|]eqn:B; [|discriminate].
   inversion Run; subst; apply below_app in Bound as[Ba Bb]; apply Forall_app; split; [apply IHa|apply IHb]; auto.
 - destruct(production_cases a)as[ca|]eqn:A; [|discriminate]; destruct(production_cases b)as[cb|]eqn:B; [|discriminate].
   inversion Run; subst; apply below_app in Bound as[Bt Rest]; apply below_app in Rest as[Ba Bb].
   pose proof(IHa n ca Ba eq_refl)as Ha; pose proof(IHb n cb Bb eq_refl)as Hb.
   apply Forall_app; split; apply Forall_map;
   [eapply Forall_impl; [|exact Ha]|eapply Forall_impl; [|exact Hb]];
   intros c H; apply case_test_bounded; assumption.
Qed.
Definition resource_case_view count c :=GuardedView(ResourceView count(case_resources c))(case_relation c)(case_terms c).
Definition automatic_resource_views env f start :=match prepare_production env f start with
 |None=>None
 |Some(prepared,next)=>match production_cases prepared with
   |None=>None|Some cases=>Some(map(resource_case_view(next-start))cases)end end.
Theorem prepared_has_automatic_views env f start prepared next :
 prepare_production env f start=Some(prepared,next) ->exists views,automatic_resource_views env f start=Some views.
Proof.
 intro Prepared; destruct(@formal_production_has_cases prepared(@prepared_production_formal f env start prepared next Prepared))as[cases Cases].
 unfold automatic_resource_views; rewrite Prepared,Cases; eexists; reflexivity.
Qed.
Theorem automatic_views_bounded env f start views :below start(terms_vars env) ->below start(qformula_vars f) ->
 automatic_resource_views env f start=Some views ->Forall(guarded_view_bounded start)views.
Proof.
 intros Env Vars Run; unfold automatic_resource_views in Run.
 destruct(prepare_production env f start)as[[prepared next]|]eqn:Prepared; [|discriminate].
 destruct(production_cases prepared)as[cases|]eqn:Cases; [|discriminate]. inversion Run; subst.
 pose proof(@prepare_production_monotone f env start prepared next Prepared)as Le.
 pose proof(@production_cases_bounded prepared next cases(@prepare_production_bounded f env start prepared next Env Vars Prepared)Cases)as Bounds.
 apply Forall_map; eapply Forall_impl; [|exact Bounds]. intros c Bound; apply below_app in Bound as[R T].
 unfold guarded_view_bounded,view_bounded,resource_case_view; cbn[guarded_resources view_count view_resources guard_arguments].
 replace(start+(next-start))with next by lia; auto.
Qed.
Theorem automatic_views_meaning pred (nl:nl_interpretation) rho env f start views w p :
 below start(terms_vars env) ->below start(qformula_vars f) ->automatic_resource_views env f start=Some views ->
 ((exists v,In v views /\guarded_view_meaning pred rho start v(wmem w)p) <->
 permission_closure(formula_meaning pred rho(map(denote rho)env)f(wmem w))p).
Proof.
 intros Env Vars Run; unfold automatic_resource_views in Run.
 destruct(prepare_production env f start)as[[prepared next]|]eqn:Prepared; [|discriminate].
 destruct(production_cases prepared)as[cases|]eqn:Cases; [|discriminate]. inversion Run; subst; split.
 - intros[v[Member[rho'[Agree[Guard Heap]]]]]; apply in_map_iff in Member as[c[<- Member]].
   assert(cases_meaning pred rho'(wmem w)cases p)as Normal by(exists c; split; [exact Member|split; [exact Guard|exact Heap]]).
   apply(@production_cases_meaning prepared pred nl rho' w cases p Cases)in Normal as[q[Equal Meaning]].
   exists q; split; [exact Equal|].
   apply(@formula_shift pred rho' rho env f start(wmem w)q Env Vars ltac:(intros x H; symmetry; apply Agree,H)).
   eapply prepare_production_reflects; eassumption.
 - intros[q[Equal Meaning]].
   destruct(@prepare_production_realizes f pred nl rho env start prepared next w q Env Vars Prepared Meaning)as[rho'[Agree Produced]].
   assert(cases_meaning pred rho'(wmem w)cases q)as Normal.
   { apply(@production_cases_meaning prepared pred nl rho' w cases q Cases); exists q; split; [intro a; reflexivity|exact Produced]. }
   destruct Normal as[c[Member Normal]]. exists(resource_case_view(next-start)c); split; [apply in_map,Member|].
   exists rho'; split; [exact Agree|].
   apply(@case_footprint_equivalent pred rho'(wmem w)c q p ltac:(intro a; symmetry; apply Equal))in Normal.
   exact Normal.
Qed.
Definition formal_resource_declaration pred original env f :=forall rho m p,
 heap_meaning pred rho original m p <->permission_closure(formula_meaning pred rho(map(denote rho)env)f m)p.
Theorem automatic_views_declaration pred original env f start views :
 below start(terms_vars env) ->below start(qformula_vars f) ->automatic_resource_views env f start=Some views ->
 formal_resource_declaration pred original env f ->
 guarded_exposure_sound pred original start views /\guarded_exposure_complete pred original start views.
Proof.
 intros Env Vars Run Declaration; split.
 - intros rho v Member m p Meaning; apply Declaration.
   apply(@automatic_views_meaning pred(fun _ _ _=>True)rho env f start views(World m(fun _=>False)(fun _=>None))p Env Vars Run).
   exists v; auto.
 - intros rho m p Original; apply Declaration in Original.
   apply(@automatic_views_meaning pred(fun _ _ _=>True)rho env f start views(World m(fun _=>False)(fun _=>None))p Env Vars Run); exact Original.
Qed.

From HybridQCP Require Import BoundReadExpressions MixedTemplateScope.
Lemma scoped_case_terms_resolve ts :forall env,
 Forall(bound_term_scoped(length env))ts ->exists out,resolve_terms env ts=Some out.
Proof.
 induction ts as[|t ts IH]; intros env Scope; cbn; [eexists; reflexivity|].
 inversion Scope; subst; destruct(scoped_term_resolves t env H1)as[x X]; destruct(IH env H2)as[xs Xs].
 rewrite X,Xs; eexists; reflexivity.
Qed.
Lemma scoped_case_atom_resolves a env :atom_scoped(length env)a ->exists out,resolve_atom env a=Some out.
Proof.
 destruct a as[R ts|a T[v|]|id ts]; cbn; intro Scope.
 - destruct(@scoped_case_terms_resolve ts env Scope)as[out E]; rewrite E; eexists; reflexivity.
 - destruct Scope as[A V]; destruct(scoped_term_resolves a env A)as[x X]; destruct(scoped_term_resolves v env V)as[y Y].
   rewrite X,Y; eexists; reflexivity.
 - destruct(scoped_term_resolves a env Scope)as[x X]; rewrite X; eexists; reflexivity.
 - destruct(@scoped_case_terms_resolve ts env Scope)as[out E]; rewrite E; eexists; reflexivity.
Qed.
Theorem scoped_formula_prepares f :forall env start,
 formula_scoped(length env)f ->exists prepared next,prepare_production env f start=Some(prepared,next).
Proof.
 induction f as[|atom|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros env start Scope; cbn in Scope|-*.
 - eexists; eexists; reflexivity.
 - destruct(@scoped_case_atom_resolves atom env Scope)as[out E]; rewrite E; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env start A)as[pa[na Ea]]; destruct(IHb env na B)as[pb[nb Eb]].
   rewrite Ea,Eb; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env start A)as[pa[na Ea]]; destruct(IHb env na B)as[pb[nb Eb]].
   rewrite Ea,Eb; eexists; eexists; reflexivity.
 - apply(IH(Sym start::env)(S start)Scope).
 - destruct Scope as[T[A B]]; destruct(scoped_term_resolves t env T)as[guard G].
   destruct(IHa env start A)as[pa[na Ea]]; destruct(IHb env na B)as[pb[nb Eb]].
   rewrite G,Ea,Eb; eexists; eexists; reflexivity.
Qed.
Theorem scoped_formula_has_automatic_views env f start :formula_scoped(length env)f ->
 exists views,automatic_resource_views env f start=Some views.
Proof.
 intro Scope; destruct(@scoped_formula_prepares f env start Scope)as[prepared[next Prepared]].
 eapply prepared_has_automatic_views; exact Prepared.
Qed.
