From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions ConsumeSplit ConsumeFrame.
Import ListNotations.
Set Implicit Arguments.
Fixpoint qterm_vars t := match t with
  | QFree t => term_vars t | QBound _ => [] | QUnary _ a => qterm_vars a
  | QBinary _ a b => qterm_vars a ++ qterm_vars b end.
Definition qatom_vars a := match a with
  | QRelation _ ts | QPredicate _ ts => flat_map qterm_vars ts
  | QData a _ None => qterm_vars a
  | QData a _ (Some v) => qterm_vars a ++ qterm_vars v end.
Fixpoint qformula_vars f := match f with
  | QEmp => [] | QAtom a => qatom_vars a
  | QSep a b | QOr a b => qformula_vars a ++ qformula_vars b
  | QExists body => qformula_vars body
  | QIf t a b => qterm_vars t ++ qformula_vars a ++ qformula_vars b end.
Fixpoint spine_vars f := match f with
  | CEmp => [] | CPure P => prop_vars P | CResource r => resource_vars r
  | CSep a b => spine_vars a ++ spine_vars b end.
Lemma agree_app xs ys rho rho' : agree_on (xs++ys) rho rho' ->
  agree_on xs rho rho' /\ agree_on ys rho rho'.
Proof. intros A; split; intros x H; apply A; apply in_or_app; auto. Qed.
Lemma eval_qterm_agree t : forall rho rho' env,
  agree_on (qterm_vars t) rho rho' -> eval_qterm rho env t = eval_qterm rho' env t.
Proof.
  induction t as [t|i|op a IH|op a IHa b IHb]; intros rho rho' env A; cbn in *.
  - rewrite (term_agree t A); reflexivity.
  - reflexivity.
  - rewrite (IH rho rho' env A); reflexivity.
  - apply agree_app in A as [Aa Ab]; rewrite (IHa rho rho' env Aa),(IHb rho rho' env Ab); reflexivity.
Qed.
Lemma eval_qterms_agree ts : forall rho rho' env,
  agree_on (flat_map qterm_vars ts) rho rho' -> eval_qterms rho env ts = eval_qterms rho' env ts.
Proof.
  induction ts as [|t ts IH]; intros rho rho' env A; cbn in *; [reflexivity|].
  apply agree_app in A as [At Ats]; rewrite (@eval_qterm_agree t rho rho' env At),(IH rho rho' env Ats); reflexivity.
Qed.
Lemma atom_meaning_agree pred rho rho' env a : agree_on (qatom_vars a) rho rho' ->
  forall m p, atom_meaning pred rho env a m p <-> atom_meaning pred rho' env a m p.
Proof.
  destruct a as [R ts|a T [v|]|id ts]; cbn; intros A m p.
  - rewrite (@eval_qterms_agree ts rho rho' env A); reflexivity.
  - apply agree_app in A as [Aa Av].
    rewrite (@eval_qterm_agree a rho rho' env Aa),(@eval_qterm_agree v rho rho' env Av); reflexivity.
  - rewrite (@eval_qterm_agree a rho rho' env A); reflexivity.
  - rewrite (@eval_qterms_agree ts rho rho' env A); reflexivity.
Qed.
Theorem formula_meaning_agree f : forall pred rho rho' env m p,
  agree_on (qformula_vars f) rho rho' ->
  formula_meaning pred rho env f m p <-> formula_meaning pred rho' env f m p.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred rho rho' env m p A; cbn in *; try reflexivity.
  - apply atom_meaning_agree; exact A.
  - apply agree_app in A as [Aa Ab]; unfold sep.
    setoid_rewrite (IHa pred rho rho' env m); [|exact Aa].
    setoid_rewrite (IHb pred rho rho' env m); [reflexivity|exact Ab].
  - apply agree_app in A as [Aa Ab]; unfold sl_or.
    rewrite (IHa pred rho rho' env m p Aa),(IHb pred rho rho' env m p Ab); reflexivity.
  - unfold sl_exists; split; intros [v H]; exists v; [apply (IH pred rho rho' (v::env) m p A)|apply (IH pred rho rho' (v::env) m p A)]; exact H.
  - apply agree_app in A as [At A]; apply agree_app in A as [Aa Ab].
    rewrite (@eval_qterm_agree t rho rho' env At).
    destruct (eval_qterm rho' env t) as [v|]; [destruct (Nat.eqb v 0)|];
      [apply IHb|apply IHa|reflexivity]; assumption.
Qed.
Lemma resolve_term_bounded t : forall env n out,
  below n (terms_vars env) -> below n (qterm_vars t) -> resolve_term env t = Some out -> below n (term_vars out).
Proof.
  induction t as [t|i|op a IH|op a IHa b IHb]; intros env n out Be Bt E; cbn in E,Bt |- *.
  - inversion E; subst; exact Bt.
  - eapply below_flat_member; [exact Be|eapply nth_error_In; exact E].
  - destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    inversion E; subst; cbn; eapply IH; eauto.
  - apply below_app in Bt as [Ba Bb].
    destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    destruct (resolve_term env b) as [tb|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split; [eapply IHa|eapply IHb]; eauto.
Qed.
Lemma resolve_terms_bounded ts : forall env n out,
  below n (terms_vars env) -> below n (flat_map qterm_vars ts) -> resolve_terms env ts = Some out -> below n (terms_vars out).
Proof.
  induction ts as [|t ts IH]; intros env n out Be Bt E; cbn in E,Bt |- *.
  - inversion E; subst; intros x H; contradiction.
  - apply below_app in Bt as [Ba Bb].
    destruct (resolve_term env t) as [ta|] eqn:A; [|discriminate].
    destruct (resolve_terms env ts) as [tb|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split; [eapply resolve_term_bounded|eapply IH]; eauto.
Qed.
Lemma resolve_atom_bounded a env n out :
  below n (terms_vars env) -> below n (qatom_vars a) -> resolve_atom env a = Some out -> below n (spine_vars out).
Proof.
  intros Be Ba E; destruct a as [R ts|a T [v|]|id ts]; cbn in E,Ba.
  - destruct (resolve_terms env ts) as [args|] eqn:A; [|discriminate].
    inversion E; subst; eapply resolve_terms_bounded; eauto.
  - apply below_app in Ba as [Ba Bv].
    destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    destruct (resolve_term env v) as [tv|] eqn:V; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + exact (@resolve_term_bounded a env n ta Be Ba A).
    + exact (@resolve_term_bounded v env n tv Be Bv V).
  - destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    inversion E; subst; cbn; rewrite app_nil_r; eapply resolve_term_bounded; eauto.
  - destruct (resolve_terms env ts) as [args|] eqn:A; [|discriminate].
    inversion E; subst; eapply resolve_terms_bounded; eauto.
Qed.
Lemma resolve_atom_complete pred a env rho out m p : resolve_atom env a = Some out ->
  atom_meaning pred rho (map (denote rho) env) a m p -> spine_meaning pred rho out m p.
Proof.
  destruct a as [R ts|a T [v|]|id ts]; cbn; intro E.
  - destruct (resolve_terms env ts) as [args|] eqn:Args; [|discriminate].
    inversion E; subst. rewrite (@resolve_terms_sound ts env rho args Args); auto.
  - destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    destruct (resolve_term env v) as [tv|] eqn:V; [|discriminate].
    inversion E; subst. rewrite (@resolve_term_sound a env rho ta A),(@resolve_term_sound v env rho tv V); auto.
  - destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    inversion E; subst. rewrite (@resolve_term_sound a env rho ta A); auto.
  - destruct (resolve_terms env ts) as [args|] eqn:Args; [|discriminate].
    inversion E; subst. rewrite (@resolve_terms_sound ts env rho args Args); auto.
Qed.
