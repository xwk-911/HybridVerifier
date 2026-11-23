From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState QuantifiedAssertions
  Instantiation MixedAssertions MixedInstantiation BoundReadExpressions EvalModes ReadCPS
  ProductionBinders QuantifiedSupport ReadArguments InitializedLoadCoverage ArgumentCoverage.
Import ListNotations.
Set Implicit Arguments.

Definition atom_scoped n a := match a with
  | QRelation _ ts | QPredicate _ ts => Forall (bound_term_scoped n) ts
  | QData a _ None => bound_term_scoped n a
  | QData a _ (Some v) => bound_term_scoped n a /\ bound_term_scoped n v end.
Fixpoint formula_scoped n f := match f with
  | QEmp => True | QAtom a => atom_scoped n a
  | QSep a b | QOr a b => formula_scoped n a /\ formula_scoped n b
  | QExists a => formula_scoped (S n) a
  | QIf t a b => bound_term_scoped n t /\ formula_scoped n a /\ formula_scoped n b end.
Fixpoint mixed_scoped n f := match f with
  | HPhi f => formula_scoped n f
  | HNL _ ts f => Forall (bound_term_scoped n) ts /\ formula_scoped n f
  | HSep a b | HOr a b => mixed_scoped n a /\ mixed_scoped n b
  | HExists a => mixed_scoped (S n) a
  | HIf t a b => bound_term_scoped n t /\ mixed_scoped n a /\ mixed_scoped n b end.

Lemma scoped_term_instantiates t : forall depth args,
  bound_term_scoped (depth+length args) t -> exists out, instantiate_term depth args t=Some out.
Proof.
  induction t as[t|i|op a IH|op a IHa b IHb]; intros depth args Scope; cbn in *.
  - eexists; reflexivity.
  - change (exists out, (if i <? depth then Some(QBound i) else match nth_error args(i-depth) with Some t=>Some(QFree t)|None=>None end)=Some out).
    destruct(i <? depth)eqn:B; [eexists; reflexivity|].
    apply Nat.ltb_ge in B.
    destruct(nth_error args(i-depth))eqn:E; [eexists; reflexivity|].
    apply nth_error_None in E; lia.
  - destruct(IH depth args Scope)as[out E]; rewrite E; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y].
    rewrite X,Y; eexists; reflexivity.
Qed.
Lemma scoped_terms_instantiate ts : forall depth args,
  Forall(bound_term_scoped(depth+length args))ts -> exists out,instantiate_terms depth args ts=Some out.
Proof.
  induction ts as[|t ts IH]; intros depth args Scope; cbn; [eexists; reflexivity|].
  inversion Scope; subst; destruct(scoped_term_instantiates t depth args H1)as[x X].
  destruct(IH depth args H2)as[ys Ys]; rewrite X,Ys; eexists; reflexivity.
Qed.
Lemma scoped_atom_instantiates a : forall depth args,
  atom_scoped(depth+length args)a ->exists out,instantiate_atom depth args a=Some out.
Proof.
  destruct a as[R ts|a T [v|]|id ts]; intros depth args Scope; cbn in *.
  - destruct(@scoped_terms_instantiate ts depth args Scope)as[x X]; rewrite X; eexists; reflexivity.
  - destruct Scope as[A V]; destruct(scoped_term_instantiates a depth args A)as[x X].
    destruct(scoped_term_instantiates v depth args V)as[y Y]; rewrite X,Y; eexists; reflexivity.
  - destruct(scoped_term_instantiates a depth args Scope)as[x X]; rewrite X; eexists; reflexivity.
  - destruct(@scoped_terms_instantiate ts depth args Scope)as[x X]; rewrite X; eexists; reflexivity.
Qed.
Lemma scoped_formula_instantiates f : forall depth args,
  formula_scoped(depth+length args)f ->exists out,instantiate_formula depth args f=Some out.
Proof.
  induction f as[|a|a IHa b IHb|a IHa b IHb|a IH|t a IHa b IHb]; intros depth args Scope; cbn in *.
  - eexists; reflexivity.
  - destruct(@scoped_atom_instantiates a depth args Scope)as[x X]; rewrite X; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y]; rewrite X,Y; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y]; rewrite X,Y; eexists; reflexivity.
  - destruct(IH(S depth)args Scope)as[x X]; rewrite X; eexists; reflexivity.
  - destruct Scope as[T[A B]]; destruct(scoped_term_instantiates t depth args T)as[z Z].
    destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y]; rewrite Z,X,Y; eexists; reflexivity.
Qed.
Theorem scoped_mixed_instantiates f : forall depth args,
  mixed_scoped(depth+length args)f ->exists out,instantiate_mixed_formula depth args f=Some out.
Proof.
  induction f as[f|id ts f|a IHa b IHb|a IHa b IHb|a IH|t a IHa b IHb]; intros depth args Scope; cbn in *.
  - destruct(@scoped_formula_instantiates f depth args Scope)as[x X]; rewrite X; eexists; reflexivity.
  - destruct Scope as[T F]; destruct(@scoped_terms_instantiate ts depth args T)as[x X].
    destruct(@scoped_formula_instantiates f depth args F)as[y Y]; rewrite X,Y; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y]; rewrite X,Y; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y]; rewrite X,Y; eexists; reflexivity.
  - destruct(IH(S depth)args Scope)as[x X]; rewrite X; eexists; reflexivity.
  - destruct Scope as[T[A B]]; destruct(scoped_term_instantiates t depth args T)as[z Z].
    destruct(IHa depth args A)as[x X]; destruct(IHb depth args B)as[y Y]; rewrite Z,X,Y; eexists; reflexivity.
Qed.
Theorem scoped_mixed_instantiation_correct args f : mixed_scoped(length args)f ->
  exists out,instantiate_mixed args f=Some out /\
    forall pred nl rho w p,mixed_meaning pred nl rho [] w out p <->
      mixed_meaning pred nl rho(terms_denote rho args)w f p.
Proof.
  intro Scope; destruct(@scoped_mixed_instantiates f 0 args Scope)as[out E].
  exists out; split; [exact E|intros; apply instantiate_mixed_correct; exact E].
Qed.

(* Two nested binders, shared formal/NL parameters, and all structural forms. *)
Definition full_scoped_template := HExists(HOr
  (HSep(HPhi(QAtom(QData(QBound 1)0(Some(QBound 0)))))
    (HNL 0 [QBound 1;QBound 0] QEmp))
  (HIf(QBound 0)
    (HExists(HNL 1 [QBound 2;QBound 1;QBound 0]
      (QExists(QAtom(QPredicate 3 [QBound 3;QBound 0])))))
    (HPhi(QIf(QBound 1)(QAtom(QData(QBound 1)0 None))
      (QOr QEmp (QSep QEmp(QAtom(QRelation(fun _=>True)[QBound 0])))))))).
Example full_template_scope : mixed_scoped 1 full_scoped_template.
Proof. repeat constructor; cbn; lia. Qed.
Example full_template_total (argument:term) : exists out,
  instantiate_mixed [argument] full_scoped_template=Some out /\
  forall pred nl rho w p,mixed_meaning pred nl rho [] w out p <->
    mixed_meaning pred nl rho [denote rho argument] w full_scoped_template p.
Proof. apply scoped_mixed_instantiation_correct; exact full_template_scope. Qed.
Example free_argument_not_captured :
  instantiate_mixed [Sym 0](HExists(HNL 0[QBound 1;QBound 0]QEmp))=
  Some(HExists(HNL 0[QFree(Sym 0);QBound 0]QEmp)).
Proof. reflexivity. Qed.
Example missing_formal_rejected :
  instantiate_mixed [](HExists(HNL 0[QBound 1]QEmp))=None.
Proof. reflexivity. Qed.

(* This is a source condition, independent of expansion and symbolic witnesses.
   The body's footprint is retained separately; it must not blindly be separated
   from the read footprint, since explicit resources and reads can overlap. *)
Definition source_template_meaning pred nl rho env w es template owned :=
  exists values,arguments_evaluate rho(map(denote rho)env)w es values /\
    mixed_meaning pred nl rho values w template owned.
Theorem source_template_arguments_coverage pred nl rho check context w env es n template owned :
  symcheck_sound check ->models pred nl rho context w ->bounded_state n context ->
  below n(terms_vars env) ->below n(arguments_vars es) ->arguments_scoped(length env)es ->
  initialized_heap(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
  mixed_scoped(length es)template ->below n(hformula_vars template) ->
  source_template_meaning pred nl rho env w es template owned ->
  exists rho' path out,agrees_below n rho rho' /\
    In path(expand_arguments check context env es n) /\argument_holds rho' path /\
    models pred nl rho'(argument_state context path)w /\
    instantiate_mixed(argument_values path)template=Some out /\
    mixed_meaning pred nl rho' [] w out owned.
Proof.
  intros Sound Model State Env Vars Scope Shape Locals Template Free[values[Eval Body]].
  destruct(@arguments_coverage es pred nl rho check context w env n values Sound Model State Env Vars Scope Shape Locals Eval)
    as[rho'[path[Agree[Member[Tests[Out Values]]]]]].
  assert(mixed_scoped(length(argument_values path))template)as Scoped.
  { rewrite(@expand_arguments_arity es check context env n path Member); exact Template. }
  destruct(@scoped_mixed_instantiation_correct(argument_values path)template Scoped)as[compiled[Compiled Meaning]].
  exists rho',path,compiled; split; [exact Agree|]. split; [exact Member|].
  split; [exact Tests|]. split; [exact Out|]. split; [exact Compiled|].
  apply Meaning; rewrite Values.
  apply(@mixed_meaning_agree template pred nl rho rho' values w owned(bounded_agreement Free Agree)); exact Body.
Qed.
