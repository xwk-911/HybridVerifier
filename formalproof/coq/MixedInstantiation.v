From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
  Instantiation MixedAssertions MixedContractKinds.
Import ListNotations.
Set Implicit Arguments.

(* Formal parameters are substituted below existing logical binders. NL and
   formal atoms share the same depth and the same actual symbolic arguments. *)
Fixpoint instantiate_mixed_formula depth args f : option hformula := match f with
  | HPhi body=>match instantiate_formula depth args body with Some body=>Some(HPhi body)|None=>None end
  | HNL id ts body=>match instantiate_terms depth args ts,instantiate_formula depth args body with
      Some ts,Some body=>Some(HNL id ts body)|_,_=>None end
  | HSep a b=>match instantiate_mixed_formula depth args a,instantiate_mixed_formula depth args b with
      Some a,Some b=>Some(HSep a b)|_,_=>None end
  | HOr a b=>match instantiate_mixed_formula depth args a,instantiate_mixed_formula depth args b with
      Some a,Some b=>Some(HOr a b)|_,_=>None end
  | HExists body=>match instantiate_mixed_formula(S depth)args body with Some b=>Some(HExists b)|None=>None end
  | HIf t a b=>match instantiate_term depth args t,instantiate_mixed_formula depth args a,instantiate_mixed_formula depth args b with
      Some t,Some a,Some b=>Some(HIf t a b)|_,_,_=>None end end.
Definition instantiate_mixed args f := instantiate_mixed_formula 0 args f.
Theorem instantiate_mixed_kind_meaning f : forall depth args out pred nl rho locals w kind p,
  length locals=depth ->instantiate_mixed_formula depth args f=Some out ->
  mixed_kind_meaning pred nl rho locals w out kind p <->
  mixed_kind_meaning pred nl rho(locals++terms_denote rho args)w f kind p.
Proof.
  induction f as[f|id ts f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros depth args out pred nl rho locals w kind p Length E; cbn in E.
  - destruct(instantiate_formula depth args f)as[f'|]eqn:F; [|discriminate].
    inversion E; subst out; cbn. rewrite(@instantiate_formula_meaning f depth args f' pred rho locals(wmem w)p Length F); reflexivity.
  - destruct(instantiate_terms depth args ts)as[ts'|]eqn:T; [|discriminate].
    destruct(instantiate_formula depth args f)as[f'|]eqn:F; [|discriminate].
    inversion E; subst out; cbn. rewrite(@instantiate_terms_meaning ts depth args ts' rho locals Length T).
    destruct(eval_qterms rho(locals++terms_denote rho args)ts); [rewrite(@instantiate_formula_meaning f depth args f' pred rho locals(wmem w)p Length F)|]; reflexivity.
  - destruct(instantiate_mixed_formula depth args a)as[a'|]eqn:A; [|discriminate].
    destruct(instantiate_mixed_formula depth args b)as[b'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn; unfold sep.
    setoid_rewrite(IHa depth args a' pred nl rho locals w); [|exact Length|exact A].
    setoid_rewrite(IHb depth args b' pred nl rho locals w); [reflexivity|exact Length|exact B].
  - destruct(instantiate_mixed_formula depth args a)as[a'|]eqn:A; [|discriminate].
    destruct(instantiate_mixed_formula depth args b)as[b'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn.
    rewrite(IHa depth args a' pred nl rho locals w kind p Length A),(IHb depth args b' pred nl rho locals w kind p Length B); reflexivity.
  - destruct(instantiate_mixed_formula(S depth)args body)as[body'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn; split; intros[v H]; exists v;
      apply(IH(S depth)args body' pred nl rho(v::locals)w kind p ltac:(cbn; lia)B); exact H.
  - destruct(instantiate_term depth args t)as[t'|]eqn:T; [|discriminate].
    destruct(instantiate_mixed_formula depth args a)as[a'|]eqn:A; [|discriminate].
    destruct(instantiate_mixed_formula depth args b)as[b'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn. rewrite(@instantiate_term_meaning t depth args t' rho locals Length T).
    destruct(eval_qterm rho(locals++terms_denote rho args)t)as[v|]; [destruct(Nat.eqb v 0)|];
      [exact(IHb depth args b' pred nl rho locals w kind p Length B)|exact(IHa depth args a' pred nl rho locals w kind p Length A)|reflexivity].
Qed.
Corollary instantiate_mixed_kind_correct args f out pred nl rho w kind p : instantiate_mixed args f=Some out ->
  mixed_kind_meaning pred nl rho[]w out kind p <->mixed_kind_meaning pred nl rho(terms_denote rho args)w f kind p.
Proof. apply(@instantiate_mixed_kind_meaning f 0 args out pred nl rho[]w kind p eq_refl). Qed.
Theorem instantiate_mixed_meaning f : forall depth args out pred nl rho locals w p,
  length locals=depth ->instantiate_mixed_formula depth args f=Some out ->
  mixed_meaning pred nl rho locals w out p <->mixed_meaning pred nl rho(locals++terms_denote rho args)w f p.
Proof.
  intros depth args out pred nl rho locals w p Length E; split; intro H.
  - destruct(@mixed_kind_exists out pred nl rho locals w p H)as[k K].
    eapply mixed_kind_forget; apply(@instantiate_mixed_kind_meaning f depth args out pred nl rho locals w k p Length E); exact K.
  - destruct(@mixed_kind_exists f pred nl rho(locals++terms_denote rho args)w p H)as[k K].
    eapply mixed_kind_forget; apply(@instantiate_mixed_kind_meaning f depth args out pred nl rho locals w k p Length E); exact K.
Qed.
Corollary instantiate_mixed_correct args f out pred nl rho w p : instantiate_mixed args f=Some out ->
  mixed_meaning pred nl rho[]w out p <->mixed_meaning pred nl rho(terms_denote rho args)w f p.
Proof. apply(@instantiate_mixed_meaning f 0 args out pred nl rho[]w p eq_refl). Qed.
Theorem instantiate_mixed_formula_bounded f : forall depth args out n,
  below n(terms_vars args) ->below n(hformula_vars f) ->instantiate_mixed_formula depth args f=Some out ->below n(hformula_vars out).
Proof.
  induction f as[f|id ts f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros depth args out n Ba Bf E; cbn in E,Bf.
  - destruct(instantiate_formula depth args f)as[f'|]eqn:F; [|discriminate].
    inversion E; subst out; eapply instantiate_formula_bounded; eassumption.
  - apply below_app in Bf as[Bt Bf]. destruct(instantiate_terms depth args ts)as[ts'|]eqn:T; [|discriminate].
    destruct(instantiate_formula depth args f)as[f'|]eqn:F; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [eapply instantiate_terms_bounded|eapply instantiate_formula_bounded]; eassumption.
  - apply below_app in Bf as[B1 B2].
    destruct(instantiate_mixed_formula depth args a)as[a'|]eqn:A; [|discriminate].
    destruct(instantiate_mixed_formula depth args b)as[b'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
  - apply below_app in Bf as[B1 B2].
    destruct(instantiate_mixed_formula depth args a)as[a'|]eqn:A; [|discriminate].
    destruct(instantiate_mixed_formula depth args b)as[b'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
  - destruct(instantiate_mixed_formula(S depth)args body)as[body'|]eqn:B; [|discriminate].
    inversion E; subst out; exact(IH(S depth)args body' n Ba Bf B).
  - apply below_app in Bf as[Bt Bf]; apply below_app in Bf as[B1 B2].
    destruct(instantiate_term depth args t)as[t'|]eqn:T; [|discriminate].
    destruct(instantiate_mixed_formula depth args a)as[a'|]eqn:A; [|discriminate].
    destruct(instantiate_mixed_formula depth args b)as[b'|]eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [eapply instantiate_term_bounded; eassumption|].
    apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
Qed.
Corollary instantiate_mixed_bounded args f out n :
  below n(terms_vars args) ->below n(hformula_vars f) ->instantiate_mixed args f=Some out ->below n(hformula_vars out).
Proof. apply(@instantiate_mixed_formula_bounded f 0 args out n). Qed.

Definition nested_parameter_template := HExists(HNL 0[QBound 1;QBound 0]
  (QAtom(QData(QBound 1)0(Some(QBound 0))))).
Example parameter_substitution_preserves_the_nl_binder : instantiate_mixed[Sym 5]nested_parameter_template=
  Some(HExists(HNL 0[QFree(Sym 5);QBound 0](QAtom(QData(QFree(Sym 5))0(Some(QBound 0)))))).
Proof. reflexivity. Qed.
Example missing_parameter_is_rejected : instantiate_mixed[]nested_parameter_template=None.
Proof. reflexivity. Qed.
