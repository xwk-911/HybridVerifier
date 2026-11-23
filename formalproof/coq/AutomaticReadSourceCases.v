From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation ReadSourceCases.
Import ListNotations.
Set Implicit Arguments.
Fixpoint read_spine_vars spine :=match spine with ReadLeaf _ args=>arguments_vars args|ReadJoin a b=>read_spine_vars a++read_spine_vars b end.
Definition read_condition_vars c :=match c with ReadNLCondition _ args=>arguments_vars args|ReadGuardCondition g _=>bound_expr_vars g end.
Definition read_case_vars c :=read_spine_vars(read_case_spine c)++flat_map read_condition_vars(read_case_conditions c).
Fixpoint read_spine_scoped depth spine :=match spine with ReadLeaf _ args=>arguments_scoped depth args|ReadJoin a b=>read_spine_scoped depth a /\read_spine_scoped depth b end.
Definition read_condition_scoped depth c :=match c with ReadNLCondition _ args=>arguments_scoped depth args|ReadGuardCondition g _=>bound_expr_scoped depth g end.
Definition read_case_scoped depth c :=read_spine_scoped depth(read_case_spine c) /\Forall(read_condition_scoped depth)(read_case_conditions c).
Lemma combine_read_cases_bounded n a b :below n(read_case_vars a) ->below n(read_case_vars b) ->below n(read_case_vars(combine_read_cases a b)).
Proof.
 unfold read_case_vars,combine_read_cases; cbn; rewrite flat_map_app; intros A B; apply below_app in A as[As Ac]; apply below_app in B as[Bs Bc].
 repeat rewrite below_app; auto.
Qed.
Lemma add_read_condition_bounded n condition c :below n(read_condition_vars condition) ->below n(read_case_vars c) ->
 below n(read_case_vars(add_read_condition condition c)).
Proof.
 unfold read_case_vars,add_read_condition; cbn; intros A B; apply below_app in B as[S C]; repeat rewrite below_app; auto.
Qed.
Theorem normalized_read_cases_bounded f :forall cases n,normalize_read_source f=Some cases ->below n(read_formula_vars f) ->Forall(fun c=>below n(read_case_vars c))cases.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros cases n Run Bound; cbn in Run,Bound.
 - inversion Run; subst; constructor; [unfold read_case_vars; cbn; rewrite app_nil_r; exact Bound|constructor].
 - apply below_app in Bound as[A B]; destruct(normalize_read_source body)as[cs|]eqn:R; inversion Run; subst.
   apply Forall_map; eapply Forall_impl; [|exact(IH cs n eq_refl B)]; intros c C; apply add_read_condition_bounded; assumption.
 - apply below_app in Bound as[A B]; destruct(normalize_read_source a)as[ca|]eqn:Ra; destruct(normalize_read_source b)as[cb|]eqn:Rb; inversion Run; subst.
   pose proof(IHa ca n eq_refl A)as Ha; pose proof(IHb cb n eq_refl B)as Hb.
   apply Forall_forall; intros c Member; apply in_flat_map in Member as[x[Mx M]]. apply in_map_iff in M as[y[<- My]].
   apply combine_read_cases_bounded; [apply Forall_forall with(x:=x)in Ha; assumption|apply Forall_forall with(x:=y)in Hb; assumption].
 - apply below_app in Bound as[A B]; destruct(normalize_read_source a)as[ca|]eqn:Ra; destruct(normalize_read_source b)as[cb|]eqn:Rb; inversion Run; subst.
   apply Forall_app; split; [apply IHa|apply IHb]; auto.
 - discriminate.
 - apply below_app in Bound as[G Rest]; apply below_app in Rest as[A B]; destruct(normalize_read_source a)as[ca|]eqn:Ra; destruct(normalize_read_source b)as[cb|]eqn:Rb; inversion Run; subst.
   apply Forall_app; split; apply Forall_map; [eapply Forall_impl; [|exact(IHa ca n eq_refl A)]|eapply Forall_impl; [|exact(IHb cb n eq_refl B)]];
   intros c C; apply add_read_condition_bounded; assumption.
Qed.
Lemma combine_read_cases_scoped depth a b :read_case_scoped depth a ->read_case_scoped depth b ->read_case_scoped depth(combine_read_cases a b).
Proof. intros[As Ac][Bs Bc]; split; [split; assumption|apply Forall_app; auto]. Qed.
Lemma add_read_condition_scoped depth condition c :read_condition_scoped depth condition ->read_case_scoped depth c ->read_case_scoped depth(add_read_condition condition c).
Proof. intros C[S Cs]; split; [exact S|constructor; assumption]. Qed.
Theorem normalized_read_cases_scoped f :forall cases depth,normalize_read_source f=Some cases ->read_formula_scoped depth f ->Forall(read_case_scoped depth)cases.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros cases depth Run Scope; cbn in Run,Scope.
 - inversion Run; subst; constructor; [split; [exact Scope|constructor]|constructor].
 - destruct Scope as[A B]; destruct(normalize_read_source body)as[cs|]eqn:R; inversion Run; subst.
   apply Forall_map; eapply Forall_impl; [|exact(IH cs depth eq_refl B)]; intros c C; apply add_read_condition_scoped; assumption.
 - destruct Scope as[A B]; destruct(normalize_read_source a)as[ca|]eqn:Ra; destruct(normalize_read_source b)as[cb|]eqn:Rb; inversion Run; subst.
   pose proof(IHa ca depth eq_refl A)as Ha; pose proof(IHb cb depth eq_refl B)as Hb.
   apply Forall_forall; intros c Member; apply in_flat_map in Member as[x[Mx M]]; apply in_map_iff in M as[y[<- My]].
   apply combine_read_cases_scoped; [apply Forall_forall with(x:=x)in Ha; assumption|apply Forall_forall with(x:=y)in Hb; assumption].
 - destruct Scope as[A B]; destruct(normalize_read_source a)as[ca|]eqn:Ra; destruct(normalize_read_source b)as[cb|]eqn:Rb; inversion Run; subst.
   apply Forall_app; split; [apply IHa|apply IHb]; auto.
 - discriminate.
 - destruct Scope as[G[A B]]; destruct(normalize_read_source a)as[ca|]eqn:Ra; destruct(normalize_read_source b)as[cb|]eqn:Rb; inversion Run; subst.
   apply Forall_app; split; apply Forall_map; [eapply Forall_impl; [|exact(IHa ca depth eq_refl A)]|eapply Forall_impl; [|exact(IHb cb depth eq_refl B)]];
   intros c C; apply add_read_condition_scoped; assumption.
Qed.
Definition automatic_read_source_cases env f start :=match prepare_read_source env f start with
 |Some(prepared,next)=>option_map(fun cases=>(cases,next))(normalize_read_source prepared)|None=>None end.
Theorem automatic_read_cases_meaning pred nl rho env f start cases next w p :
 below start(terms_vars env) ->below start(read_formula_vars f) ->automatic_read_source_cases env f start=Some(cases,next) ->
 (read_source_meaning pred nl rho(map(denote rho)env)w f p <->
 exists rho',agrees_below start rho rho' /\read_cases_meaning pred nl rho'[]w cases p).
Proof.
 intros Env Vars Run; unfold automatic_read_source_cases in Run; destruct(prepare_read_source env f start)as[[prepared last]|]eqn:P; [|discriminate].
 destruct(normalize_read_source prepared)as[cs|]eqn:C; inversion Run; subst.
 rewrite(@read_source_preparation_equivalent pred nl rho env f start prepared next w p Env Vars P).
 setoid_rewrite(@normalized_read_source_meaning prepared cases pred nl _[]w p C); reflexivity.
Qed.
Theorem automatic_read_cases_bounded env f start cases next :below start(terms_vars env) ->below start(read_formula_vars f) ->
 automatic_read_source_cases env f start=Some(cases,next) ->start<=next /\Forall(fun c=>below next(read_case_vars c))cases /\Forall(read_case_scoped 0)cases.
Proof.
 intros Env Vars Run; unfold automatic_read_source_cases in Run; destruct(prepare_read_source env f start)as[[prepared last]|]eqn:P; [|discriminate].
 destruct(normalize_read_source prepared)as[cs|]eqn:C; inversion Run; subst.
 split; [eapply prepare_read_source_monotone; eassumption|]. split.
 - eapply normalized_read_cases_bounded; [exact C|eapply prepare_read_source_bounded; eassumption].
 - eapply normalized_read_cases_scoped; [exact C|exact(proj1(@prepared_read_source_closed f env start prepared next P))].
Qed.
Theorem scoped_source_has_read_cases env f start :read_formula_scoped(length env)f ->exists cases next,automatic_read_source_cases env f start=Some(cases,next).
Proof.
 intro Scope; destruct(@scoped_read_source_prepares f env start Scope)as[prepared[next P]].
 destruct(@binder_free_read_source_normalizes prepared(proj2(@prepared_read_source_closed f env start prepared next P)))as[cases C].
 exists cases,next; unfold automatic_read_source_cases; rewrite P,C; reflexivity.
Qed.
