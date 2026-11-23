From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProduceCPS ResourceCaseAlgebra AutomaticResourceCases AutomaticGuardedViews.
Import ListNotations.
Set Implicit Arguments.
Record mixed_resource_case :=MixedResourceCase {formal_case:resource_case;case_nls:list nl_atom}.
Definition mixed_case_meaning pred nl rho w c p :=case_meaning pred rho(wmem w)(formal_case c)p /\Forall(fun a=>nl_holds nl rho a w)(case_nls c).
Definition mixed_cases_meaning pred nl rho w cases p :=exists c,In c cases /\mixed_case_meaning pred nl rho w c p.
Definition mixed_case_vars c :=case_vars(formal_case c)++flat_map(fun a=>terms_vars(nl_args a))(case_nls c).
Definition mixed_case_combine a b :=MixedResourceCase(combine_cases(formal_case a)(formal_case b))(case_nls a++case_nls b).
Definition mixed_case_product left right :=flat_map(fun a=>map(mixed_case_combine a)right)left.
Definition mixed_case_test t positive c :=MixedResourceCase(case_test t positive(formal_case c))(case_nls c).
Definition mixed_case_add_nl a c :=MixedResourceCase(formal_case c)(a::case_nls c).
Lemma mixed_case_equivalent pred nl rho w c p q :same_permission p q ->mixed_case_meaning pred nl rho w c p ->mixed_case_meaning pred nl rho w c q.
Proof. intros Equal[Formal NL]; split; [eapply case_footprint_equivalent; eassumption|exact NL]. Qed.
Lemma mixed_case_combine_meaning pred nl rho w a b p :
 mixed_case_meaning pred nl rho w(mixed_case_combine a b)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\mixed_case_meaning pred nl rho w a pa /\mixed_case_meaning pred nl rho w b pb.
Proof.
 unfold mixed_case_meaning,mixed_case_combine; cbn[formal_case case_nls]; rewrite combine_cases_meaning,Forall_app.
 split.
 - intros[[pa[pb[D[J[A B]]]]][Na Nb]]; exists pa,pb; auto.
 - intros[pa[pb[D[J[[A Na][B Nb]]]]]]; split; [exists pa,pb; auto|auto].
Qed.
Lemma mixed_case_product_meaning pred nl rho w left right p :
 mixed_cases_meaning pred nl rho w(mixed_case_product left right)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\mixed_cases_meaning pred nl rho w left pa /\mixed_cases_meaning pred nl rho w right pb.
Proof.
 split.
 - intros[c[Member Meaning]]; apply in_flat_map in Member as[a[Ma Member]].
   apply in_map_iff in Member as[b[<- Mb]]; apply mixed_case_combine_meaning in Meaning as[pa[pb[D[J[A B]]]]].
   exists pa,pb; split; [exact D|]. split; [exact J|]. split; [exists a|exists b]; auto.
 - intros[pa[pb[D[J[[a[Ma A]][b[Mb B]]]]]]]; exists(mixed_case_combine a b); split.
   + apply in_flat_map; exists a; split; [exact Ma|apply in_map,Mb].
   + apply mixed_case_combine_meaning; exists pa,pb; auto.
Qed.
Lemma mixed_cases_append pred nl rho w left right p :
 mixed_cases_meaning pred nl rho w(left++right)p <->mixed_cases_meaning pred nl rho w left p \/mixed_cases_meaning pred nl rho w right p.
Proof. unfold mixed_cases_meaning; setoid_rewrite in_app_iff; firstorder. Qed.
Lemma mixed_tested_cases pred nl rho w t positive cases p :
 mixed_cases_meaning pred nl rho w(map(mixed_case_test t positive)cases)p <->
 (if positive then denote rho t<>0 else denote rho t=0) /\mixed_cases_meaning pred nl rho w cases p.
Proof.
 split.
 - intros[c[Member[Formal NL]]]; apply in_map_iff in Member as[old[<- Member]].
   apply case_test_meaning in Formal as[Test Formal]; split; [exact Test|exists old; split; [exact Member|split; assumption]].
 - intros[Test[c[Member[Formal NL]]]]; exists(mixed_case_test t positive c); split; [apply in_map,Member|].
   split; [apply case_test_meaning; auto|exact NL].
Qed.
Lemma mixed_added_nl pred nl rho w atom cases p :
 mixed_cases_meaning pred nl rho w(map(mixed_case_add_nl atom)cases)p <->
 nl_holds nl rho atom w /\mixed_cases_meaning pred nl rho w cases p.
Proof.
 split.
 - intros[c[Member[Formal NL]]]; apply in_map_iff in Member as[old[<- Member]].
   inversion NL; subst; split; [assumption|exists old; split; [exact Member|split; assumption]].
 - intros[Atom[c[Member[Formal NL]]]]; exists(mixed_case_add_nl atom c); split; [apply in_map,Member|].
   split; [exact Formal|constructor; assumption].
Qed.
Fixpoint mixed_production_cases f :=match f with
 |ProdEmp=>[MixedResourceCase(ResourceCase[](fun _=>True)[])[]]
 |ProdPure P=>[MixedResourceCase(pure_resource_case P)[]]
 |ProdResource r=>[MixedResourceCase(ResourceCase[r](fun _=>True)[])[]]
 |ProdNL atom body=>map(mixed_case_add_nl atom)(mixed_production_cases body)
 |ProdSep a b=>mixed_case_product(mixed_production_cases a)(mixed_production_cases b)
 |ProdOr a b=>mixed_production_cases a++mixed_production_cases b
 |ProdIf t a b=>map(mixed_case_test t true)(mixed_production_cases a)++map(mixed_case_test t false)(mixed_production_cases b)end.
Lemma mixed_case_singleton pred nl rho w c p :mixed_cases_meaning pred nl rho w[c]p <->mixed_case_meaning pred nl rho w c p.
Proof. unfold mixed_cases_meaning; cbn; split; [intros[x[[<-|[]]H]]; exact H|intro H; exists c; auto]. Qed.
Lemma closure_condition P F p :permission_closure(fun p=>P /\F p)p <->P /\permission_closure F p.
Proof. unfold permission_closure; firstorder. Qed.
Theorem mixed_production_cases_meaning f :forall pred nl rho w p,
 mixed_cases_meaning pred nl rho w(mixed_production_cases f)p <->permission_closure(production_meaning pred nl rho w f)p.
Proof.
 induction f as[|P|r|atom body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb]; intros pred nl rho w p; cbn[mixed_production_cases].
 - rewrite mixed_case_singleton; change(((True /\empty p) /\Forall(fun a=>nl_holds nl rho a w)[])<->permission_closure empty p).
   rewrite closure_empty; split; [tauto|intro H; split; [auto|constructor]].
 - rewrite mixed_case_singleton; unfold mixed_case_meaning; cbn[formal_case case_nls]. rewrite pure_case_meaning.
   cbn[production_meaning]; unfold pure; rewrite closure_pure; split; [tauto|intro H; split; [exact H|constructor]].
 - rewrite mixed_case_singleton; unfold mixed_case_meaning; cbn[formal_case case_nls].
   change(((True /\heap_meaning pred rho[r](wmem w)p) /\Forall(fun a=>nl_holds nl rho a w)[])<->permission_closure(resource_meaning pred rho r(wmem w))p).
   rewrite resource_singleton_closure; split; [tauto|intro H; split; [auto|constructor]].
 - rewrite mixed_added_nl,IH; apply iff_sym,closure_condition.
 - rewrite mixed_case_product_meaning; cbn[production_meaning]; unfold sep; rewrite closure_sep.
   setoid_rewrite(IHa pred nl rho w); setoid_rewrite(IHb pred nl rho w); reflexivity.
 - rewrite mixed_cases_append,IHa,IHb; apply iff_sym,closure_or.
 - rewrite mixed_cases_append,!mixed_tested_cases,IHa,IHb; cbn[production_meaning].
   destruct(Nat.eqb(denote rho t)0)eqn:Zero; [apply Nat.eqb_eq in Zero|apply Nat.eqb_neq in Zero]; tauto.
Qed.
