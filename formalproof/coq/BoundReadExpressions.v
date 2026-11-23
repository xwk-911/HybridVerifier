From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
  QuantifiedAssertions QuantifiedSupport.
Import ListNotations.
Set Implicit Arguments.

(* Internal binder-aware representation of the existing expression language.
   Bound indices are logical witnesses; Local names still read QCP stack cells.
   Resolving names does not evaluate either a local or a memory dereference. *)
Inductive bound_expr := BValue(t:qterm) | BLocal(x T:nat)
  | BRead(a:bound_expr)(T:nat) | BUnary(op:nat->nat)(a:bound_expr)
  | BBinary(op:nat->nat->nat)(a b:bound_expr) | BIf(g yes no:bound_expr).
Fixpoint bound_expr_vars e := match e with
  | BValue t=>qterm_vars t | BLocal _ _=>[]
  | BRead a _ | BUnary _ a=>bound_expr_vars a
  | BBinary _ a b=>bound_expr_vars a++bound_expr_vars b
  | BIf g a b=>bound_expr_vars g++bound_expr_vars a++bound_expr_vars b end.
Fixpoint resolve_bound_expr env e : option cexpr := match e with
  | BValue t=>option_map(fun t=>CAtom(EValue t))(resolve_term env t)
  | BLocal x T=>Some(CAtom(ELocal x T))
  | BRead a T=>option_map(fun a=>CRead a T)(resolve_bound_expr env a)
  | BUnary op a=>option_map(CUnary op)(resolve_bound_expr env a)
  | BBinary op a b=>match resolve_bound_expr env a,resolve_bound_expr env b with
      Some a,Some b=>Some(CBinary op a b)|_,_=>None end
  | BIf g a b=>match resolve_bound_expr env g,resolve_bound_expr env a,resolve_bound_expr env b with
      Some g,Some a,Some b=>Some(CIf g a b)|_,_,_=>None end end.
Inductive bound_evaluates(rho:valuation)(env:list nat)(w:world):bound_expr->nat->Prop :=
  | BE_value t v : eval_qterm rho env t=Some v ->bound_evaluates rho env w(BValue t)v
  | BE_local x T v : evaluates rho w(ELocal x T)v ->bound_evaluates rho env w(BLocal x T)v
  | BE_read a T p v : bound_evaluates rho env w a p ->wperm w p ->p<>0 ->wmem w p=Some(T,Some v) ->
      bound_evaluates rho env w(BRead a T)v
  | BE_unary op a v : bound_evaluates rho env w a v ->bound_evaluates rho env w(BUnary op a)(op v)
  | BE_binary op a b v u : bound_evaluates rho env w a v ->bound_evaluates rho env w b u ->
      bound_evaluates rho env w(BBinary op a b)(op v u)
  | BE_true g a b v u : bound_evaluates rho env w g v ->v<>0 ->bound_evaluates rho env w a u ->
      bound_evaluates rho env w(BIf g a b)u
  | BE_false g a b u : bound_evaluates rho env w g 0 ->bound_evaluates rho env w b u ->
      bound_evaluates rho env w(BIf g a b)u.

Theorem resolved_bound_evaluation e : forall env out rho w v,
  resolve_bound_expr env e=Some out ->
  (cevaluates rho w out v <->bound_evaluates rho(map(denote rho)env)w e v).
Proof.
  induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env out rho w v Res; cbn in Res.
  - destruct(resolve_term env t)as[u|]eqn:R; [|discriminate]; inversion Res; subst out.
    pose proof(resolve_term_sound t env rho R)as Value.
    split; intro Eval.
    + inversion Eval; subst; match goal with H:evaluates _ _(EValue _) _|-_=>inversion H; subst end.
      constructor; exact Value.
    + inversion Eval; subst; assert(v=denote rho u)by congruence; subst v; constructor; constructor.
  - inversion Res; subst out; split; intro Eval; inversion Eval; subst; constructor; assumption.
  - destruct(resolve_bound_expr env a)as[aa|]eqn:A; [|discriminate]; inversion Res; subst out.
    split; intro Eval; inversion Eval; subst; econstructor; try eassumption; apply(IH env aa rho w _ A); assumption.
  - destruct(resolve_bound_expr env a)as[aa|]eqn:A; [|discriminate]; inversion Res; subst out.
    split; intro Eval; inversion Eval; subst; constructor; apply(IH env aa rho w _ A); assumption.
  - destruct(resolve_bound_expr env a)as[aa|]eqn:A; destruct(resolve_bound_expr env b)as[bb|]eqn:B;
      try discriminate; inversion Res; subst out.
    split; intro Eval; inversion Eval; subst; constructor;
      [apply(IHa env aa rho w _ A)|apply(IHb env bb rho w _ B)|apply(IHa env aa rho w _ A)|apply(IHb env bb rho w _ B)]; assumption.
  - destruct(resolve_bound_expr env g)as[gg|]eqn:G; destruct(resolve_bound_expr env a)as[aa|]eqn:A;
      destruct(resolve_bound_expr env b)as[bb|]eqn:B; try discriminate; inversion Res; subst out.
    split; intro Eval; inversion Eval; subst.
    + eapply BE_true; [apply(IHg env gg rho w _ G); eassumption|eassumption|apply(IHa env aa rho w _ A); eassumption].
    + eapply BE_false; [apply(IHg env gg rho w _ G); eassumption|apply(IHb env bb rho w _ B); eassumption].
    + eapply CE_if_true; [apply(IHg env gg rho w _ G); eassumption|eassumption|apply(IHa env aa rho w _ A); eassumption].
    + eapply CE_if_false; [apply(IHg env gg rho w _ G); eassumption|apply(IHb env bb rho w _ B); eassumption].
Qed.
Theorem resolve_bound_expr_bounded e : forall env out n,
  below n(terms_vars env) ->below n(bound_expr_vars e) ->resolve_bound_expr env e=Some out ->below n(cexpr_vars out).
Proof.
  induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env out n Env Vars Res; cbn in Res,Vars.
  - destruct(resolve_term env t)as[u|]eqn:R; [|discriminate]; inversion Res; subst out.
    eapply resolve_term_bounded; eassumption.
  - inversion Res; subst out; intros z Member; contradiction.
  - destruct(resolve_bound_expr env a)as[aa|]eqn:A; [|discriminate]; inversion Res; subst out; exact(IH env aa n Env Vars A).
  - destruct(resolve_bound_expr env a)as[aa|]eqn:A; [|discriminate]; inversion Res; subst out; exact(IH env aa n Env Vars A).
  - apply below_app in Vars as[Va Vb]; destruct(resolve_bound_expr env a)as[aa|]eqn:A;
      destruct(resolve_bound_expr env b)as[bb|]eqn:B; try discriminate; inversion Res; subst out.
    apply below_app; split; [exact(IHa env aa n Env Va A)|exact(IHb env bb n Env Vb B)].
  - apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb].
    destruct(resolve_bound_expr env g)as[gg|]eqn:G; destruct(resolve_bound_expr env a)as[aa|]eqn:A;
      destruct(resolve_bound_expr env b)as[bb|]eqn:B; try discriminate; inversion Res; subst out.
    apply below_app; split; [exact(IHg env gg n Env Vg G)|]. apply below_app; split; [exact(IHa env aa n Env Va A)|exact(IHb env bb n Env Vb B)].
Qed.

Fixpoint bound_term_scoped depth t : Prop := match t with
  | QFree _=>True | QBound i=>i<depth | QUnary _ a=>bound_term_scoped depth a
  | QBinary _ a b=>bound_term_scoped depth a /\bound_term_scoped depth b end.
Fixpoint bound_expr_scoped depth e : Prop := match e with
  | BValue t=>bound_term_scoped depth t | BLocal _ _=>True
  | BRead a _ | BUnary _ a=>bound_expr_scoped depth a
  | BBinary _ a b=>bound_expr_scoped depth a /\bound_expr_scoped depth b
  | BIf g a b=>bound_expr_scoped depth g /\bound_expr_scoped depth a /\bound_expr_scoped depth b end.
Lemma scoped_term_resolves t : forall env,bound_term_scoped(length env)t ->exists out,resolve_term env t=Some out.
Proof.
  induction t as[t|i|op a IH|op a IHa b IHb]; intros env Scope; cbn in Scope|-*.
  - eexists; reflexivity.
  - destruct(nth_error env i)eqn:E; [eauto|apply nth_error_None in E; lia].
  - destruct(IH env Scope)as[u U]; rewrite U; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa env A)as[u U]; destruct(IHb env B)as[v V]; rewrite U,V; eexists; reflexivity.
Qed.
Theorem scoped_bound_expr_resolves e : forall env,bound_expr_scoped(length env)e ->exists out,resolve_bound_expr env e=Some out.
Proof.
  induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros env Scope; cbn in Scope|-*.
  - destruct(scoped_term_resolves t env Scope)as[u U]; rewrite U; eexists; reflexivity.
  - eexists; reflexivity.
  - destruct(IH env Scope)as[aa A]; rewrite A; eexists; reflexivity.
  - destruct(IH env Scope)as[aa A]; rewrite A; eexists; reflexivity.
  - destruct Scope as[A B]; destruct(IHa env A)as[aa R]; destruct(IHb env B)as[bb S]; rewrite R,S; eexists; reflexivity.
  - destruct Scope as[G[A B]]; destruct(IHg env G)as[gg R]; destruct(IHa env A)as[aa S]; destruct(IHb env B)as[bb T].
    rewrite R,S,T; eexists; reflexivity.
Qed.

(* Fresh symbols introduced by expansion must not reinterpret source witnesses.
   Both valuations interpret the same resolved expression and concrete world. *)
Theorem bound_evaluates_below_agree e env n rho rho' w v :
  bound_expr_scoped(length env)e ->below n(terms_vars env) ->
  below n(bound_expr_vars e) ->agrees_below n rho rho' ->
  (bound_evaluates rho(map(denote rho)env)w e v <->
   bound_evaluates rho'(map(denote rho')env)w e v).
Proof.
  intros Scope Env Expr Agree.
  destruct(scoped_bound_expr_resolves e env Scope)as[out Res].
  assert(below n(cexpr_vars out))as Bound by
    exact(@resolve_bound_expr_bounded e env out n Env Expr Res).
  rewrite <-(@resolved_bound_evaluation e env out rho w v Res).
  rewrite <-(@resolved_bound_evaluation e env out rho' w v Res).
  split; intro Eval; eapply cevaluates_agree; [|exact Eval| |exact Eval].
  - exact(@cexpr_below_agree n rho rho' out Bound Agree).
  - intros x Member; exact(Agree x (Bound x Member)).
Qed.
