From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport.
Import ListNotations.
Set Implicit Arguments.

(* Locally bound quantifiers occupy indices [0,depth). Formal parameters occupy
   the remaining indices. Substitution preserves local binders and inserts
   actual symbolic terms as QFree, so no quantifier captures an argument. *)
Fixpoint instantiate_term depth args t : option qterm := match t with
  | QFree t => Some (QFree t)
  | QBound i => if Nat.ltb i depth then Some (QBound i)
      else match nth_error args (i-depth) with Some t => Some (QFree t) | None => None end
  | QUnary op a => match instantiate_term depth args a with Some a => Some (QUnary op a) | None => None end
  | QBinary op a b => match instantiate_term depth args a,instantiate_term depth args b with
      Some a,Some b => Some (QBinary op a b) | _,_ => None end end.
Fixpoint instantiate_terms depth args ts : option (list qterm) := match ts with
  | [] => Some []
  | t::ts => match instantiate_term depth args t,instantiate_terms depth args ts with
      Some t,Some ts => Some (t::ts) | _,_ => None end end.
Definition instantiate_atom depth args a : option qatom := match a with
  | QRelation R ts => match instantiate_terms depth args ts with Some ts => Some (QRelation R ts) | None => None end
  | QPredicate id ts => match instantiate_terms depth args ts with Some ts => Some (QPredicate id ts) | None => None end
  | QData a T None => match instantiate_term depth args a with Some a => Some (QData a T None) | None => None end
  | QData a T (Some v) => match instantiate_term depth args a,instantiate_term depth args v with
      Some a,Some v => Some (QData a T (Some v)) | _,_ => None end end.
Fixpoint instantiate_formula depth args f : option qformula := match f with
  | QEmp => Some QEmp
  | QAtom a => match instantiate_atom depth args a with Some a => Some (QAtom a) | None => None end
  | QSep a b => match instantiate_formula depth args a,instantiate_formula depth args b with
      Some a,Some b => Some (QSep a b) | _,_ => None end
  | QOr a b => match instantiate_formula depth args a,instantiate_formula depth args b with
      Some a,Some b => Some (QOr a b) | _,_ => None end
  | QExists body => match instantiate_formula (S depth) args body with Some b => Some (QExists b) | None => None end
  | QIf t a b => match instantiate_term depth args t,instantiate_formula depth args a,instantiate_formula depth args b with
      Some t,Some a,Some b => Some (QIf t a b) | _,_,_ => None end end.
Definition instantiate args f := instantiate_formula 0 args f.

Lemma instantiate_term_meaning t : forall depth args out rho locals,
  length locals = depth -> instantiate_term depth args t = Some out ->
  eval_qterm rho locals out = eval_qterm rho (locals ++ terms_denote rho args) t.
Proof.
  induction t as [t|i|op a IH|op a IHa b IHb]; intros depth args out rho locals Length E; cbn in E |- *.
  - inversion E; reflexivity.
  - change ((if Nat.ltb i depth then Some (QBound i) else
        match nth_error args (i-depth) with Some t => Some (QFree t) | None => None end) = Some out) in E.
    destruct (Nat.ltb i depth) eqn:B.
    + inversion E; subst out; cbn. rewrite nth_error_app1; [reflexivity|apply Nat.ltb_lt in B; lia].
    + destruct (nth_error args (i-depth)) as [t|] eqn:A; [|discriminate].
      inversion E; subst out; cbn. rewrite nth_error_app2; [|apply Nat.ltb_ge in B; lia].
      rewrite Length; unfold terms_denote; rewrite nth_error_map,A; reflexivity.
  - destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; cbn. rewrite (IH depth args a' rho locals Length A); reflexivity.
  - destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_term depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn. rewrite (IHa depth args a' rho locals Length A),(IHb depth args b' rho locals Length B); reflexivity.
Qed.
Lemma instantiate_terms_meaning ts : forall depth args out rho locals,
  length locals = depth -> instantiate_terms depth args ts = Some out ->
  eval_qterms rho locals out = eval_qterms rho (locals ++ terms_denote rho args) ts.
Proof.
  induction ts as [|t ts IH]; intros depth args out rho locals Length E; cbn in E |- *.
  - inversion E; reflexivity.
  - destruct (instantiate_term depth args t) as [t'|] eqn:T; [|discriminate].
    destruct (instantiate_terms depth args ts) as [ts'|] eqn:Ts; [|discriminate].
    inversion E; subst out; cbn. rewrite (@instantiate_term_meaning t depth args t' rho locals Length T),
      (IH depth args ts' rho locals Length Ts); reflexivity.
Qed.
Lemma instantiate_atom_meaning a : forall depth args out pred rho locals m p,
  length locals = depth -> instantiate_atom depth args a = Some out ->
  atom_meaning pred rho locals out m p <-> atom_meaning pred rho (locals ++ terms_denote rho args) a m p.
Proof.
  destruct a as [R ts|a T [v|]|id ts]; intros depth args out pred rho locals m p Length E; cbn in E.
  - destruct (instantiate_terms depth args ts) as [ts'|] eqn:Ts; [|discriminate].
    inversion E; subst out; cbn. rewrite (@instantiate_terms_meaning ts depth args ts' rho locals Length Ts); reflexivity.
  - destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_term depth args v) as [v'|] eqn:V; [|discriminate].
    inversion E; subst out; cbn. rewrite (@instantiate_term_meaning a depth args a' rho locals Length A),
      (@instantiate_term_meaning v depth args v' rho locals Length V); reflexivity.
  - destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; cbn. rewrite (@instantiate_term_meaning a depth args a' rho locals Length A); reflexivity.
  - destruct (instantiate_terms depth args ts) as [ts'|] eqn:Ts; [|discriminate].
    inversion E; subst out; cbn. rewrite (@instantiate_terms_meaning ts depth args ts' rho locals Length Ts); reflexivity.
Qed.
Theorem instantiate_formula_meaning f : forall depth args out pred rho locals m p,
  length locals = depth -> instantiate_formula depth args f = Some out ->
  formula_meaning pred rho locals out m p <-> formula_meaning pred rho (locals ++ terms_denote rho args) f m p.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|a IH|t a IHa b IHb];
    intros depth args out pred rho locals m p Length E; cbn in E.
  - inversion E; reflexivity.
  - destruct (instantiate_atom depth args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; exact (@instantiate_atom_meaning a depth args a' pred rho locals m p Length A).
  - destruct (instantiate_formula depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_formula depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn; unfold sep.
    setoid_rewrite (IHa depth args a' pred rho locals m); [|exact Length|exact A].
    setoid_rewrite (IHb depth args b' pred rho locals m); [reflexivity|exact Length|exact B].
  - destruct (instantiate_formula depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_formula depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn; unfold sl_or.
    rewrite (IHa depth args a' pred rho locals m p Length A),(IHb depth args b' pred rho locals m p Length B); reflexivity.
  - destruct (instantiate_formula (S depth) args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; cbn; unfold sl_exists; split; intros [v H]; exists v.
    + apply (IH (S depth) args a' pred rho (v::locals) m p ltac:(cbn; lia) A); exact H.
    + apply (IH (S depth) args a' pred rho (v::locals) m p ltac:(cbn; lia) A); exact H.
  - destruct (instantiate_term depth args t) as [t'|] eqn:T; [|discriminate].
    destruct (instantiate_formula depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_formula depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn. rewrite (@instantiate_term_meaning t depth args t' rho locals Length T).
    destruct (eval_qterm rho (locals ++ terms_denote rho args) t) as [v|]; [destruct (Nat.eqb v 0)|];
      [exact (IHb depth args b' pred rho locals m p Length B)|exact (IHa depth args a' pred rho locals m p Length A)|reflexivity].
Qed.
Corollary instantiate_correct args f out pred rho m p : instantiate args f = Some out ->
  formula_meaning pred rho [] out m p <-> formula_meaning pred rho (terms_denote rho args) f m p.
Proof. apply (@instantiate_formula_meaning f 0 args out pred rho [] m p eq_refl). Qed.

Lemma instantiate_term_bounded t : forall depth args out n,
  below n (terms_vars args) -> below n (qterm_vars t) -> instantiate_term depth args t = Some out ->
  below n (qterm_vars out).
Proof.
  induction t as [t|i|op a IH|op a IHa b IHb]; intros depth args out n Bargs Bt E; cbn in E,Bt.
  - inversion E; subst out; exact Bt.
  - change ((if Nat.ltb i depth then Some (QBound i) else
        match nth_error args (i-depth) with Some t => Some (QFree t) | None => None end) = Some out) in E.
    destruct (Nat.ltb i depth); [inversion E; subst out; intros x H; contradiction|].
    destruct (nth_error args (i-depth)) as [a|] eqn:A; [|discriminate].
    inversion E; subst out; cbn. eapply below_flat_member; [exact Bargs|eapply nth_error_In; exact A].
  - destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; exact (IH depth args a' n Bargs Bt A).
  - apply below_app in Bt as [Ba Bb].
    destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_term depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [exact (IHa depth args a' n Bargs Ba A)|exact (IHb depth args b' n Bargs Bb B)].
Qed.
Lemma instantiate_terms_bounded ts : forall depth args out n,
  below n (terms_vars args) -> below n (flat_map qterm_vars ts) -> instantiate_terms depth args ts = Some out ->
  below n (flat_map qterm_vars out).
Proof.
  induction ts as [|t ts IH]; intros depth args out n Bargs Bt E; cbn in E,Bt.
  - inversion E; subst out; intros x H; contradiction.
  - apply below_app in Bt as [Bt Bts].
    destruct (instantiate_term depth args t) as [t'|] eqn:T; [|discriminate].
    destruct (instantiate_terms depth args ts) as [ts'|] eqn:Ts; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split.
    + exact (@instantiate_term_bounded t depth args t' n Bargs Bt T).
    + exact (IH depth args ts' n Bargs Bts Ts).
Qed.
Lemma instantiate_atom_bounded a : forall depth args out n,
  below n (terms_vars args) -> below n (qatom_vars a) -> instantiate_atom depth args a = Some out ->
  below n (qatom_vars out).
Proof.
  destruct a as [R ts|a T [v|]|id ts]; intros depth args out n Bargs Bf E; cbn in E,Bf.
  - destruct (instantiate_terms depth args ts) as [ts'|] eqn:Ts; [|discriminate].
    inversion E; subst out; exact (@instantiate_terms_bounded ts depth args ts' n Bargs Bf Ts).
  - apply below_app in Bf as [Ba Bv].
    destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_term depth args v) as [v'|] eqn:V; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split.
    + exact (@instantiate_term_bounded a depth args a' n Bargs Ba A).
    + exact (@instantiate_term_bounded v depth args v' n Bargs Bv V).
  - destruct (instantiate_term depth args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; exact (@instantiate_term_bounded a depth args a' n Bargs Bf A).
  - destruct (instantiate_terms depth args ts) as [ts'|] eqn:Ts; [|discriminate].
    inversion E; subst out; exact (@instantiate_terms_bounded ts depth args ts' n Bargs Bf Ts).
Qed.
Theorem instantiate_formula_bounded f : forall depth args out n,
  below n (terms_vars args) -> below n (qformula_vars f) -> instantiate_formula depth args f = Some out ->
  below n (qformula_vars out).
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|a IH|t a IHa b IHb];
    intros depth args out n Bargs Bf E; cbn in E,Bf.
  - inversion E; subst out; intros x H; contradiction.
  - destruct (instantiate_atom depth args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; exact (@instantiate_atom_bounded a depth args a' n Bargs Bf A).
  - apply below_app in Bf as [Ba Bb].
    destruct (instantiate_formula depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_formula depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [exact (IHa depth args a' n Bargs Ba A)|exact (IHb depth args b' n Bargs Bb B)].
  - apply below_app in Bf as [Ba Bb].
    destruct (instantiate_formula depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_formula depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [exact (IHa depth args a' n Bargs Ba A)|exact (IHb depth args b' n Bargs Bb B)].
  - destruct (instantiate_formula (S depth) args a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst out; exact (IH (S depth) args a' n Bargs Bf A).
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    destruct (instantiate_term depth args t) as [t'|] eqn:T; [|discriminate].
    destruct (instantiate_formula depth args a) as [a'|] eqn:A; [|discriminate].
    destruct (instantiate_formula depth args b) as [b'|] eqn:B; [|discriminate].
    inversion E; subst out; cbn; apply below_app; split; [exact (@instantiate_term_bounded t depth args t' n Bargs Bt T)|].
    apply below_app; split; [exact (IHa depth args a' n Bargs Ba A)|exact (IHb depth args b' n Bargs Bb B)].
Qed.
