From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
  Instantiation HybridContracts HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.

(* NL has the same argument binding discipline as symbolic atoms. Function
   parameters (and __return for Ensure) are de Bruijn QBound indices; source
   symbolic variables remain QFree. This is still the TOP-LEVEL NL interface. *)
Record hybrid_template := HybridTemplate {
  template_nl : option (nat * list qterm);
  template_formula : qformula
}.
Definition hybrid_template_vars f := match template_nl f with
  | None => qformula_vars (template_formula f)
  | Some (_,ts) => flat_map qterm_vars ts ++ qformula_vars (template_formula f) end.
Definition hybrid_template_meaning pred nl rho values w f p :=
  match template_nl f with
  | None => formula_meaning pred rho values (template_formula f) (wmem w) p
  | Some (id,ts) => match eval_qterms rho values ts with
      | Some vs => nl id vs w /\ formula_meaning pred rho values (template_formula f) (wmem w) p
      | None => False end end.
Definition instantiate_hybrid args template :=
  match instantiate args (template_formula template) with
  | None => None
  | Some f => match template_nl template with
      | None => Some(Formal f)
      | Some(id,ts) => match resolve_terms args ts with
          | Some ts => Some(WithNL (NLAtom id ts) f) | None => None end end end.
Theorem instantiate_hybrid_correct args template out pred nl rho w p :
  instantiate_hybrid args template=Some out ->
  hybrid_meaning pred nl rho w out p <->
  hybrid_template_meaning pred nl rho (terms_denote rho args) w template p.
Proof.
  destruct template as [[[id ts]|] f]; unfold instantiate_hybrid; cbn [template_formula template_nl].
  - destruct (instantiate args f) as [f'|] eqn:F; [|discriminate].
    destruct (resolve_terms args ts) as [ts'|] eqn:T; [|discriminate].
    intro E; inversion E; subst out; cbn [hybrid_meaning hybrid_template_meaning template_nl template_formula].
    unfold terms_denote.
    rewrite (@resolve_terms_sound ts args rho ts' T).
    unfold nl_holds; cbn; rewrite (@instantiate_correct args f f' pred rho (wmem w) p F); reflexivity.
  - destruct (instantiate args f) as [f'|] eqn:F; [|discriminate].
    intro E; inversion E; subst out; apply instantiate_correct,F.
Qed.
Theorem instantiate_hybrid_bounded args template out n :
  below n (terms_vars args) -> below n (hybrid_template_vars template) ->
  instantiate_hybrid args template=Some out -> below n (hybrid_vars out).
Proof.
  destruct template as [[[id ts]|] f]; intros Ba Bt; unfold instantiate_hybrid; cbn [hybrid_template_vars template_formula template_nl] in *.
  - apply below_app in Bt as [Bn Bf].
    destruct (instantiate args f) as [f'|] eqn:F; [|discriminate].
    destruct (resolve_terms args ts) as [ts'|] eqn:T; [|discriminate].
    intro E; inversion E; subst out; cbn; apply below_app; split.
    + eapply resolve_terms_bounded; eauto.
    + eapply instantiate_formula_bounded; eauto.
  - destruct (instantiate args f) as [f'|] eqn:F; [|discriminate].
    intro E; inversion E; subst out; eapply instantiate_formula_bounded; eauto.
Qed.
Lemma hybrid_template_meaning_agree template pred nl rho rho' values w p :
  agree_on (hybrid_template_vars template) rho rho' ->
  hybrid_template_meaning pred nl rho values w template p <->
  hybrid_template_meaning pred nl rho' values w template p.
Proof.
  destruct template as [[[id ts]|] f]; cbn; intro A.
  - apply agree_app in A as [An Af]; rewrite (@eval_qterms_agree ts rho rho' values An).
    destruct (eval_qterms rho' values ts); [rewrite (@formula_meaning_agree f pred rho rho' values (wmem w) p Af)|]; reflexivity.
  - apply formula_meaning_agree,A.
Qed.
Definition template_call_effect template before consumed protected after :=
  match template_nl template with
  | None => CallBoundary.call_frame_effect before consumed after
  | Some _ => protected_call_effect before protected after end.
Definition template_return_disjoint template before consumed protected returned :=
  match template_nl template with
  | None => disjoint returned (PredicateConsume.subtract_perm (wperm before) consumed)
  | Some _ => disjoint returned protected end.
Lemma instantiate_hybrid_effect args template out before consumed protected after :
  instantiate_hybrid args template=Some out ->
  hybrid_call_effect out before consumed protected after=template_call_effect template before consumed protected after.
Proof.
  destruct template as [[[id ts]|] f]; unfold instantiate_hybrid; cbn [template_formula template_nl];
    destruct (instantiate args f); try discriminate.
  - destruct (resolve_terms args ts); intro E; inversion E; reflexivity.
  - intro E; inversion E; reflexivity.
Qed.
Lemma instantiate_hybrid_return_disjoint args template out before consumed protected returned :
  instantiate_hybrid args template=Some out ->
  returned_disjoint out before consumed protected returned=template_return_disjoint template before consumed protected returned.
Proof.
  destruct template as [[[id ts]|] f]; unfold instantiate_hybrid; cbn [template_formula template_nl];
    destruct (instantiate args f); try discriminate.
  - destruct (resolve_terms args ts); intro E; inversion E; reflexivity.
  - intro E; inversion E; reflexivity.
Qed.
