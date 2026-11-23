From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
  HybridContracts.
Import ListNotations.
Set Implicit Arguments.

(* Compiler input symbols are parameters, distinct from existential read
   witnesses. Rebind only QFree terms; QBound witnesses cannot be captured.
   A public compiler interface checks the parameter arity separately. *)
Definition parameter_valuation rho args : valuation := fun i=>denote rho(nth i args(Sym i)).
Fixpoint rebind_term args t := match t with
  | Lit v=>Lit v | Sym i=>nth i args(Sym i)
  | Unary op t=>Unary op(rebind_term args t)
  | Binary op t u=>Binary op(rebind_term args t)(rebind_term args u) end.
Lemma rebind_term_meaning args t rho : denote rho(rebind_term args t)=denote(parameter_valuation rho args)t.
Proof. induction t; cbn; [reflexivity|reflexivity|rewrite IHt; reflexivity|rewrite IHt1,IHt2; reflexivity]. Qed.
Fixpoint rebind_qterm args t := match t with
  | QFree t=>QFree(rebind_term args t) | QBound i=>QBound i
  | QUnary op t=>QUnary op(rebind_qterm args t)
  | QBinary op t u=>QBinary op(rebind_qterm args t)(rebind_qterm args u) end.
Lemma rebind_qterm_meaning args t rho env : eval_qterm rho env(rebind_qterm args t)=
  eval_qterm(parameter_valuation rho args)env t.
Proof. induction t; cbn; [rewrite rebind_term_meaning| |rewrite IHt|rewrite IHt1,IHt2]; reflexivity. Qed.
Lemma rebind_qterms_meaning args ts rho env : eval_qterms rho env(map(rebind_qterm args)ts)=
  eval_qterms(parameter_valuation rho args)env ts.
Proof. induction ts; cbn; [|rewrite rebind_qterm_meaning,IHts]; reflexivity. Qed.
Definition rebind_atom args a := match a with
  | QRelation R ts=>QRelation R(map(rebind_qterm args)ts)
  | QPredicate id ts=>QPredicate id(map(rebind_qterm args)ts)
  | QData a T v=>QData(rebind_qterm args a)T(option_map(rebind_qterm args)v) end.
Lemma rebind_atom_meaning pred rho args env a m p :
  atom_meaning pred rho env(rebind_atom args a)m p <-> atom_meaning pred(parameter_valuation rho args)env a m p.
Proof.
  destruct a as [R ts|a T [v|]|id ts]; cbn;
    rewrite ?rebind_qterms_meaning,?rebind_qterm_meaning; reflexivity.
Qed.
Fixpoint rebind_formula args f := match f with
  | QEmp=>QEmp | QAtom a=>QAtom(rebind_atom args a)
  | QSep a b=>QSep(rebind_formula args a)(rebind_formula args b)
  | QOr a b=>QOr(rebind_formula args a)(rebind_formula args b)
  | QExists f=>QExists(rebind_formula args f)
  | QIf t a b=>QIf(rebind_qterm args t)(rebind_formula args a)(rebind_formula args b) end.
Theorem rebind_formula_meaning f : forall pred rho args env m p,
  formula_meaning pred rho env(rebind_formula args f)m p <->
  formula_meaning pred(parameter_valuation rho args)env f m p.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|f IH|t a IHa b IHb]; intros pred rho args env m p; cbn.
  - reflexivity.
  - apply rebind_atom_meaning.
  - unfold sep; setoid_rewrite IHa; setoid_rewrite IHb; reflexivity.
  - unfold sl_or; rewrite IHa,IHb; reflexivity.
  - unfold sl_exists; split; intros [v H]; exists v; apply IH; exact H.
  - rewrite rebind_qterm_meaning; destruct(eval_qterm(parameter_valuation rho args)env t) as [v|];
      [destruct(Nat.eqb v 0); [apply IHb|apply IHa]|reflexivity].
Qed.
Lemma rebind_term_bounded t : forall args n,
  below(length args)(term_vars t) -> below n(terms_vars args) -> below n(term_vars(rebind_term args t)).
Proof.
  induction t as [v|i|op t IH|op t IHt u IHu]; intros args n Bt Ba; cbn in Bt |- *.
  - intros x H; contradiction.
  - assert(i<length args) as I by (apply Bt; left; reflexivity).
    apply (@below_flat_member term term_vars n args(nth i args(Sym i)) Ba); apply nth_In; exact I.
  - apply IH; assumption.
  - apply below_app in Bt as [Bt Bu]; apply below_app; split; [apply IHt|apply IHu]; assumption.
Qed.
Lemma rebind_qterm_bounded t : forall args n,
  below(length args)(qterm_vars t) -> below n(terms_vars args) -> below n(qterm_vars(rebind_qterm args t)).
Proof.
  induction t as [t|i|op t IH|op t IHt u IHu]; intros args n Bt Ba; cbn in Bt |- *.
  - apply rebind_term_bounded; assumption.
  - intros x H; contradiction.
  - apply IH; assumption.
  - apply below_app in Bt as [Bt Bu]; apply below_app; split; [apply IHt|apply IHu]; assumption.
Qed.
Lemma rebind_qterms_bounded ts : forall args n,
  below(length args)(flat_map qterm_vars ts) -> below n(terms_vars args) ->
  below n(flat_map qterm_vars(map(rebind_qterm args)ts)).
Proof.
  induction ts as [|t ts IH]; intros args n Bt Ba; cbn in Bt |- *; [intros x H; contradiction|].
  apply below_app in Bt as [Bt Bs]; apply below_app; split; [apply rebind_qterm_bounded|apply IH]; assumption.
Qed.
Lemma rebind_atom_bounded a args n : below(length args)(qatom_vars a) -> below n(terms_vars args) ->
  below n(qatom_vars(rebind_atom args a)).
Proof.
  destruct a as [R ts|a T [v|]|id ts]; cbn; intros Bt Ba; try (apply rebind_qterms_bounded; assumption).
  - apply below_app in Bt as [Bt Bv]; apply below_app; split; apply rebind_qterm_bounded; assumption.
  - apply rebind_qterm_bounded; assumption.
Qed.
Theorem rebind_formula_bounded f : forall args n,
  below(length args)(qformula_vars f) -> below n(terms_vars args) -> below n(qformula_vars(rebind_formula args f)).
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|f IH|t a IHa b IHb]; intros args n Bf Ba; cbn in Bf |- *.
  - intros x H; contradiction.
  - apply rebind_atom_bounded; assumption.
  - apply below_app in Bf as [Bl Br]; apply below_app; split; [apply IHa|apply IHb]; assumption.
  - apply below_app in Bf as [Bl Br]; apply below_app; split; [apply IHa|apply IHb]; assumption.
  - apply IH; assumption.
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Bl Br]; apply below_app; split.
    + apply rebind_qterm_bounded; assumption.
    + apply below_app; split; [apply IHa|apply IHb]; assumption.
Qed.
Definition rebind_nl args n := NLAtom(nl_id n)(map(rebind_term args)(nl_args n)).
Lemma rebind_terms_meaning rho args ts : terms_denote rho(map(rebind_term args)ts)=
  terms_denote(parameter_valuation rho args)ts.
Proof. induction ts as [|t ts IH]; [reflexivity|]. change (denote rho(rebind_term args t)::terms_denote rho(map(rebind_term args)ts)=denote(parameter_valuation rho args)t::terms_denote(parameter_valuation rho args)ts). rewrite rebind_term_meaning,IH; reflexivity. Qed.
Lemma rebind_nl_meaning nl rho args n w : nl_holds nl rho(rebind_nl args n)w <->
  nl_holds nl(parameter_valuation rho args)n w.
Proof. change (nl(nl_id n)(terms_denote rho(map(rebind_term args)(nl_args n))) w <-> nl(nl_id n)(terms_denote(parameter_valuation rho args)(nl_args n))w). rewrite rebind_terms_meaning; reflexivity. Qed.
Definition rebind_hybrid args f := match f with
  | Formal f=>Formal(rebind_formula args f)
  | WithNL n f=>WithNL(rebind_nl args n)(rebind_formula args f) end.
Theorem rebind_hybrid_meaning pred nl rho args w f p : hybrid_meaning pred nl rho w(rebind_hybrid args f)p <->
  hybrid_meaning pred nl(parameter_valuation rho args)w f p.
Proof. destruct f; cbn; rewrite ?rebind_nl_meaning,rebind_formula_meaning; reflexivity. Qed.
