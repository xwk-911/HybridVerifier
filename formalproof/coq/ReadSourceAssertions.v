From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedAssertions QuantifiedSupport ProductionBinders BoundReadExpressions ReadArguments.
Import ListNotations.
Set Implicit Arguments.
Inductive read_atom_kind := ReadEmp | ReadPure(R:list nat->Prop) | ReadData(T:nat) | ReadUndef(T:nat) | ReadPredicate(id:nat).
Definition read_atom_meaning (pred:nat->list nat->SL) kind values w :permission->Prop :=match kind with
 |ReadEmp=>fun p=>values=[] /\empty p
 |ReadPure R=>pure(R values)(wmem w)
 |ReadData T=>match values with [a;v]=>data_at a T v(wmem w)|_=>fun _=>False end
 |ReadUndef T=>match values with [a]=>undef_data_at a T(wmem w)|_=>fun _=>False end
 |ReadPredicate id=>pred id values(wmem w)end.
Inductive read_formula := ReadAtom(kind:read_atom_kind)(args:list bound_expr)
 |ReadNL(id:nat)(args:list bound_expr)(body:read_formula)
 |ReadSep(a b:read_formula) |ReadOr(a b:read_formula)
 |ReadExists(body:read_formula) |ReadIf(guard:bound_expr)(yes no:read_formula).
Fixpoint read_formula_vars f :=match f with
 |ReadAtom _ args=>arguments_vars args
 |ReadNL _ args body=>arguments_vars args++read_formula_vars body
 |ReadSep a b|ReadOr a b=>read_formula_vars a++read_formula_vars b
 |ReadExists body=>read_formula_vars body
 |ReadIf g a b=>bound_expr_vars g++read_formula_vars a++read_formula_vars b end.
Fixpoint read_formula_scoped depth f :=match f with
 |ReadAtom _ args=>arguments_scoped depth args
 |ReadNL _ args body=>arguments_scoped depth args /\read_formula_scoped depth body
 |ReadSep a b|ReadOr a b=>read_formula_scoped depth a /\read_formula_scoped depth b
 |ReadExists body=>read_formula_scoped(S depth)body
 |ReadIf g a b=>bound_expr_scoped depth g /\read_formula_scoped depth a /\read_formula_scoped depth b end.
Fixpoint read_source_meaning pred nl rho env w f p :=match f with
 |ReadAtom kind args=>exists values,arguments_evaluate rho env w args values /\read_atom_meaning pred kind values w p
 |ReadNL id args body=>exists values,arguments_evaluate rho env w args values /\nl id values w /\read_source_meaning pred nl rho env w body p
 |ReadSep a b=>exists pa pb,disjoint pa pb /\joins pa pb p /\read_source_meaning pred nl rho env w a pa /\read_source_meaning pred nl rho env w b pb
 |ReadOr a b=>read_source_meaning pred nl rho env w a p \/read_source_meaning pred nl rho env w b p
 |ReadExists body=>exists v,read_source_meaning pred nl rho(v::env)w body p
 |ReadIf g a b=>exists v,bound_evaluates rho env w g v /\
   (if Nat.eqb v 0 then read_source_meaning pred nl rho env w b p else read_source_meaning pred nl rho env w a p)end.
Lemma bound_evaluation_agree rho env w e v :bound_evaluates rho env w e v ->forall rho',
 agree_on(bound_expr_vars e)rho rho' ->bound_evaluates rho' env w e v.
Proof.
 intro Eval; induction Eval; intros rho' Agree; cbn in Agree.
 - constructor; rewrite <-(@eval_qterm_agree t rho rho' env Agree); exact H.
 - apply BE_local; eapply evaluates_agree; [intros z F; contradiction|exact H].
 - eapply BE_read; [apply IHEval,Agree|exact H|exact H0|exact H1].
 - constructor; apply IHEval,Agree.
 - apply agree_app in Agree as[A B]; constructor; [apply IHEval1,A|apply IHEval2,B].
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   eapply BE_true; [apply IHEval1,G|exact H|apply IHEval2,A].
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   eapply BE_false; [apply IHEval1,G|apply IHEval2,B].
Qed.
Lemma read_arguments_agree es :forall rho rho' env w vs,agree_on(arguments_vars es)rho rho' ->
 (arguments_evaluate rho env w es vs <->arguments_evaluate rho' env w es vs).
Proof.
 induction es as[|e es IH]; intros rho rho' env w vs Agree; destruct vs as[|v vs];
 try solve[split; intro H; inversion H; constructor].
 apply agree_app in Agree as[A B]; split; intro H; inversion H; subst; constructor.
 - eapply bound_evaluation_agree; eassumption.
 - apply(IH rho rho' env w vs B); assumption.
 - eapply bound_evaluation_agree; [eassumption|intros x Member; symmetry; apply A,Member].
 - apply(IH rho rho' env w vs B); assumption.
Qed.
Theorem read_source_agree f :forall pred nl rho rho' env w p,agree_on(read_formula_vars f)rho rho' ->
 (read_source_meaning pred nl rho env w f p <->read_source_meaning pred nl rho' env w f p).
Proof.
 induction f as[kind args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred nl rho rho' env w p Agree; cbn in Agree|-*.
 - setoid_rewrite(@read_arguments_agree args rho rho' env w _ Agree); reflexivity.
 - apply agree_app in Agree as[A B]; setoid_rewrite(@read_arguments_agree args rho rho' env w _ A).
   setoid_rewrite(IH pred nl rho rho' env w p B); reflexivity.
 - apply agree_app in Agree as[A B]; setoid_rewrite(IHa pred nl rho rho' env w _ A); setoid_rewrite(IHb pred nl rho rho' env w _ B); reflexivity.
 - apply agree_app in Agree as[A B]; rewrite(IHa pred nl rho rho' env w p A),(IHb pred nl rho rho' env w p B); reflexivity.
 - setoid_rewrite(IH pred nl rho rho' _ w p Agree); reflexivity.
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B]; split; intros[v[Eval Body]]; exists v; split.
   + eapply bound_evaluation_agree; eassumption.
   + destruct(Nat.eqb v 0); [apply(proj1(IHb pred nl rho rho' env w p B))|apply(proj1(IHa pred nl rho rho' env w p A))]; exact Body.
   + eapply bound_evaluation_agree; [exact Eval|intros x Member; symmetry; apply G,Member].
   + destruct(Nat.eqb v 0); [apply(proj2(IHb pred nl rho rho' env w p B))|apply(proj2(IHa pred nl rho rho' env w p A))]; exact Body.
Qed.
Lemma read_source_shift pred nl rho rho' env f n w p :
 below n(terms_vars env) ->below n(read_formula_vars f) ->agrees_below n rho rho' ->
 read_source_meaning pred nl rho(map(denote rho)env)w f p ->read_source_meaning pred nl rho'(map(denote rho')env)w f p.
Proof.
 intros Be Bf A H; rewrite <-(@env_agree rho rho' env(bounded_agreement Be A)).
 apply(@read_source_agree f pred nl rho rho'(map(denote rho)env)w p(bounded_agreement Bf A)); exact H.
Qed.
