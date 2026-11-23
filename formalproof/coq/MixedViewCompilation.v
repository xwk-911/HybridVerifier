From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProduceCPS MixedAssertions MixedClosure MixedReadExpansion
 ResourceCaseAlgebra GuardedResourceViews MixedResourceCases AutomaticMixedViews.
Import ListNotations.
Set Implicit Arguments.
Definition quote_formal_case c :=HSep(guard_formula(case_relation c)(case_terms c))(HPhi(quote_read_body(case_resources c)[])).
Fixpoint quote_case_nls atoms c :=match atoms with
 |[]=>quote_formal_case c
 |atom::atoms=>HSep(HNL(nl_id atom)(map QFree(nl_args atom))QEmp)(quote_case_nls atoms c)end.
Definition quote_mixed_case c :=quote_case_nls(case_nls c)(formal_case c).
Lemma quote_formal_case_meaning pred nl rho w c p :
 mixed_meaning pred nl rho[]w(quote_formal_case c)p <->case_meaning pred rho(wmem w)c p.
Proof.
 unfold quote_formal_case; rewrite mixed_guard_meaning.
 - cbn[mixed_meaning]; rewrite quote_read_body_meaning; unfold case_meaning; split; [tauto|intros[G H]; split; [exact G|split; [exact H|constructor]]].
 - intros p' q Equal Meaning; cbn[mixed_meaning]in Meaning|-*; apply quote_read_body_meaning in Meaning as[Heap Tests].
   apply quote_read_body_meaning; split; [eapply GuardedResourceViews.heap_footprint_equivalent; eassumption|exact Tests].
Qed.
Lemma quote_case_nls_meaning pred nl rho w atoms c p :
 mixed_meaning pred nl rho[]w(quote_case_nls atoms c)p <->
 case_meaning pred rho(wmem w)c p /\Forall(fun a=>nl_holds nl rho a w)atoms.
Proof.
 revert p; induction atoms as[|atom atoms IH]; intro p; cbn[quote_case_nls].
 - rewrite quote_formal_case_meaning; split; [intro H; split; [exact H|constructor]|tauto].
 - cbn[mixed_meaning]; rewrite eval_free_terms; cbn[formula_meaning]; unfold sep.
   split.
   + intros[pe[pb[D[J[[NL Empty]Body]]]]]; apply IH in Body as[Formal Nls].
     split.
     * eapply case_footprint_equivalent; [|exact Formal]. intro a; rewrite(J a); split; [auto|].
       intros[F|H]; [exfalso; exact(Empty a F)|exact H].
     * constructor; assumption.
   + intros[Formal Nls]; inversion Nls; subst; exists(fun _=>False),p; split; [intros a F H; contradiction|].
     split; [intro a; tauto|]. split; [split; [assumption|intros a F; contradiction]|apply IH; auto].
Qed.
Lemma quote_mixed_case_meaning pred nl rho w c p :mixed_meaning pred nl rho[]w(quote_mixed_case c)p <->mixed_case_meaning pred nl rho w c p.
Proof. apply quote_case_nls_meaning. Qed.
Lemma quote_formal_case_bounded n c :below n(case_vars c) ->below n(hformula_vars(quote_formal_case c)).
Proof.
 unfold case_vars; intro Bound; apply below_app in Bound as[R T].
 unfold quote_formal_case,guard_formula; cbn[hformula_vars qformula_vars qatom_vars]. rewrite free_term_vars,quote_read_body_vars,app_nil_r.
 apply below_app; auto.
Qed.
Lemma quote_case_nls_bounded atoms n c :below n(case_vars c) ->below n(flat_map(fun a=>terms_vars(nl_args a))atoms) ->
 below n(hformula_vars(quote_case_nls atoms c)).
Proof.
 intros Formal; induction atoms as[|atom atoms IH]; intro Nls; cbn[quote_case_nls hformula_vars qformula_vars].
 - apply quote_formal_case_bounded,Formal.
 - rewrite free_term_vars,app_nil_r; apply below_app in Nls as[A Rest]. apply below_app; split; [exact A|apply IH,Rest].
Qed.
Lemma quote_mixed_case_bounded n c :below n(mixed_case_vars c) ->below n(hformula_vars(quote_mixed_case c)).
Proof. intro Bound; apply below_app in Bound as[F N]; apply quote_case_nls_bounded; assumption. Qed.
Definition close_mixed_view start v :=close_mixed start(mixed_view_count v)(quote_mixed_case(mixed_view_case v)).
Fixpoint compile_mixed_views start views :=match views with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |v::vs=>HOr(close_mixed_view start v)(compile_mixed_views start vs)end.
Lemma close_mixed_view_meaning pred nl rho start v w p :mixed_view_bounded start v ->
 (mixed_meaning pred nl rho[]w(close_mixed_view start v)p <->mixed_view_meaning pred nl rho start v w p).
Proof.
 intro Bound; unfold close_mixed_view; rewrite close_mixed_meaning by(apply quote_mixed_case_bounded,Bound).
 unfold expanded_mixed_meaning,mixed_view_meaning; setoid_rewrite quote_mixed_case_meaning; reflexivity.
Qed.
Lemma compile_mixed_views_meaning pred nl rho start views w p :Forall(mixed_view_bounded start)views ->
 (mixed_meaning pred nl rho[]w(compile_mixed_views start views)p <->exists v,In v views /\mixed_view_meaning pred nl rho start v w p).
Proof.
 intro Bounds; induction Bounds as[|v vs B Bounds IH]; cbn[compile_mixed_views mixed_meaning].
 - cbn; unfold pure; firstorder.
 - rewrite(@close_mixed_view_meaning pred nl rho start v w p B),IH; split.
   + intros[H|[r[M H]]]; [exists v|exists r]; cbn; auto.
   + intros[r[[<-|M]H]]; [left; exact H|right; exists r; auto].
Qed.
Lemma compile_mixed_views_bounded start views :below start(hformula_vars(compile_mixed_views start views)).
Proof.
 induction views; cbn[compile_mixed_views hformula_vars].
 - intros x F; cbn in F; contradiction.
 - apply below_app; split; [apply close_mixed_bounded|exact IHviews].
Qed.
Theorem automatic_mixed_compilation_meaning pred nl rho env f start views w p :
 below start(terms_vars env) ->below start(hformula_vars f) ->automatic_mixed_views env f start=Some views ->
 (mixed_meaning pred nl rho[]w(compile_mixed_views start views)p <->permission_closure(mixed_meaning pred nl rho(map(denote rho)env)w f)p).
Proof.
 intros Env Vars Generated; rewrite compile_mixed_views_meaning by(eapply automatic_mixed_views_bounded; eassumption).
 apply automatic_mixed_views_meaning; assumption.
Qed.
