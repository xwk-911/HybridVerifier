From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ConsumeSplit ConsumeFrame.
Import ListNotations.
Set Implicit Arguments.

(* Locally bound variables use de Bruijn indices. Free symbolic terms retain
   the existing valuation. Binding a witness cannot capture a free symbol. *)
Inductive qterm := QFree (t : term) | QBound (index : nat)
  | QUnary (op : nat -> nat) (a : qterm)
  | QBinary (op : nat -> nat -> nat) (a b : qterm).
Fixpoint resolve_term env t : option term := match t with
  | QFree t => Some t | QBound i => nth_error env i
  | QUnary op a => match resolve_term env a with Some t => Some (Unary op t) | None => None end
  | QBinary op a b => match resolve_term env a,resolve_term env b with
      Some t,Some u => Some (Binary op t u) | _,_ => None end end.
Fixpoint eval_qterm rho env t : option nat := match t with
  | QFree t => Some (denote rho t) | QBound i => nth_error env i
  | QUnary op a => match eval_qterm rho env a with Some v => Some (op v) | None => None end
  | QBinary op a b => match eval_qterm rho env a,eval_qterm rho env b with
      Some v,Some w => Some (op v w) | _,_ => None end end.
Fixpoint resolve_terms env ts : option (list term) := match ts with
  | [] => Some [] | t::ts => match resolve_term env t,resolve_terms env ts with
      Some t,Some ts => Some (t::ts) | _,_ => None end end.
Fixpoint eval_qterms rho env ts : option (list nat) := match ts with
  | [] => Some [] | t::ts => match eval_qterm rho env t,eval_qterms rho env ts with
      Some t,Some ts => Some (t::ts) | _,_ => None end end.
Lemma resolve_term_sound t : forall env rho out, resolve_term env t = Some out ->
  eval_qterm rho (map (denote rho) env) t = Some (denote rho out).
Proof.
  induction t as [t|i|op a IH|op a IHa b IHb]; intros env rho out E; cbn in E |- *.
  - inversion E; reflexivity.
  - rewrite nth_error_map,E; reflexivity.
  - destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    inversion E; subst. rewrite (IH env rho ta A); reflexivity.
  - destruct (resolve_term env a) as [ta|] eqn:A; [|discriminate].
    destruct (resolve_term env b) as [tb|] eqn:B; [|discriminate].
    inversion E; subst. rewrite (IHa env rho ta A),(IHb env rho tb B); reflexivity.
Qed.
Lemma resolve_terms_sound ts : forall env rho out, resolve_terms env ts = Some out ->
  eval_qterms rho (map (denote rho) env) ts = Some (terms_denote rho out).
Proof.
  induction ts as [|t ts IH]; intros env rho out E; cbn in E |- *.
  - inversion E; reflexivity.
  - destruct (resolve_term env t) as [a|] eqn:A; [|discriminate].
    destruct (resolve_terms env ts) as [rest|] eqn:R; [|discriminate].
    inversion E; subst. rewrite (@resolve_term_sound t env rho a A),(IH env rho rest R); reflexivity.
Qed.
Definition sprop_relation (R : list nat -> Prop) (ts : list term) : sprop.
Proof.
  refine (@MkSProp (terms_vars ts) (fun rho => R (terms_denote rho ts)) _).
  intros rho rho' H; rewrite (@terms_agree rho rho' ts H); reflexivity.
Defined.
Inductive qatom := QRelation (R : list nat -> Prop) (args : list qterm)
  | QData (a : qterm) (T : nat) (value : option qterm)
  | QPredicate (id : nat) (args : list qterm).
Definition resolve_atom env a : option consume_spine := match a with
  | QRelation R ts => match resolve_terms env ts with Some ts => Some (CPure (sprop_relation R ts)) | None => None end
  | QData a T None => match resolve_term env a with Some a => Some (CResource (Storage (Cell a T None))) | None => None end
  | QData a T (Some v) => match resolve_term env a,resolve_term env v with
      Some a,Some v => Some (CResource (Storage (Cell a T (Some v)))) | _,_ => None end
  | QPredicate id ts => match resolve_terms env ts with Some ts => Some (CResource (Predicate id ts)) | None => None end end.
Definition atom_meaning pred rho env a : SL := match a with
  | QRelation R ts => match eval_qterms rho env ts with Some vs => pure (R vs) | None => fun _ _ => False end
  | QData a T None => match eval_qterm rho env a with Some a => undef_data_at a T | None => fun _ _ => False end
  | QData a T (Some v) => match eval_qterm rho env a,eval_qterm rho env v with
      Some a,Some v => data_at a T v | _,_ => fun _ _ => False end
  | QPredicate id ts => match eval_qterms rho env ts with Some vs => pred id vs | None => fun _ _ => False end end.
Lemma resolve_atom_sound pred a env rho out m p : resolve_atom env a = Some out ->
  spine_meaning pred rho out m p -> atom_meaning pred rho (map (denote rho) env) a m p.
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

Inductive qformula := QEmp | QAtom (a : qatom) | QSep (a b : qformula)
  | QOr (a b : qformula) | QExists (body : qformula)
  | QIf (guard : qterm) (yes no : qformula).
Fixpoint formula_meaning pred rho env f : SL := match f with
  | QEmp => emp | QAtom a => atom_meaning pred rho env a
  | QSep a b => sep (formula_meaning pred rho env a) (formula_meaning pred rho env b)
  | QOr a b => sl_or (formula_meaning pred rho env a) (formula_meaning pred rho env b)
  | QExists body => sl_exists (fun v : nat => formula_meaning pred rho (v::env) body)
  | QIf guard yes no => match eval_qterm rho env guard with
      Some v => if Nat.eqb v 0 then formula_meaning pred rho env no else formula_meaning pred rho env yes
      | None => fun _ _ => False end end.
Inductive match_plan := PlanAtom | PlanSep (a b : match_plan)
  | PlanLeft (p : match_plan) | PlanRight (p : match_plan)
  | PlanWitness (witness : qterm) (p : match_plan) | PlanIf (yes no : match_plan).
Fixpoint normalize env f plan : option consume_spine := match f,plan with
  | QEmp,PlanAtom => Some CEmp
  | QAtom a,PlanAtom => resolve_atom env a
  | QSep a b,PlanSep pa pb => match normalize env a pa,normalize env b pb with
      Some fa,Some fb => Some (CSep fa fb) | _,_ => None end
  | QOr a _,PlanLeft pa => normalize env a pa
  | QOr _ b,PlanRight pb => normalize env b pb
  | QExists body,PlanWitness w p => match resolve_term env w with
      Some t => normalize (t::env) body p | None => None end
  | _,_ => None end.
Theorem normalize_sound f : forall pred env plan rho out m p,
  normalize env f plan = Some out -> spine_meaning pred rho out m p ->
  formula_meaning pred rho (map (denote rho) env) f m p.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|body IH|guard yes IHy no IHn];
    intros pred env plan rho out m p E H; destruct plan; cbn in E |- *; try discriminate.
  - inversion E; subst; exact H.
  - eapply resolve_atom_sound; eauto.
  - destruct (normalize env a plan1) as [fa|] eqn:A; [|discriminate].
    destruct (normalize env b plan2) as [fb|] eqn:B; [|discriminate].
    inversion E; subst. destruct H as [pa [pb [D [J [Ha Hb]]]]].
    exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eauto.
  - left; eapply IHa; eauto.
  - right; eapply IHb; eauto.
  - destruct (resolve_term env witness) as [t|] eqn:W; [|discriminate].
    exists (denote rho t). exact (IH pred (t::env) plan rho out m p E H).
Qed.
