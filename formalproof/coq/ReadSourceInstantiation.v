From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport Instantiation
 BoundReadExpressions ReadArguments ReadSourceAssertions.
Import ListNotations.
Set Implicit Arguments.
Fixpoint instantiate_bound_read depth args e :=match e with
 |BValue t=>option_map BValue(instantiate_term depth args t)
 |BLocal x T=>Some(BLocal x T)
 |BRead a T=>option_map(fun a=>BRead a T)(instantiate_bound_read depth args a)
 |BUnary op a=>option_map(BUnary op)(instantiate_bound_read depth args a)
 |BBinary op a b=>match instantiate_bound_read depth args a,instantiate_bound_read depth args b with
   Some a,Some b=>Some(BBinary op a b)|_,_=>None end
 |BIf g a b=>match instantiate_bound_read depth args g,instantiate_bound_read depth args a,instantiate_bound_read depth args b with
   Some g,Some a,Some b=>Some(BIf g a b)|_,_,_=>None end end.
Fixpoint instantiate_read_arguments depth args es :=match es with
 |[]=>Some[]|e::es=>match instantiate_bound_read depth args e,instantiate_read_arguments depth args es with
   Some e,Some es=>Some(e::es)|_,_=>None end end.
Fixpoint instantiate_read_formula depth args f :=match f with
 |ReadAtom kind es=>option_map(ReadAtom kind)(instantiate_read_arguments depth args es)
 |ReadNL id es body=>match instantiate_read_arguments depth args es,instantiate_read_formula depth args body with
   Some es,Some body=>Some(ReadNL id es body)|_,_=>None end
 |ReadSep a b=>match instantiate_read_formula depth args a,instantiate_read_formula depth args b with
   Some a,Some b=>Some(ReadSep a b)|_,_=>None end
 |ReadOr a b=>match instantiate_read_formula depth args a,instantiate_read_formula depth args b with
   Some a,Some b=>Some(ReadOr a b)|_,_=>None end
 |ReadExists body=>option_map ReadExists(instantiate_read_formula(S depth)args body)
 |ReadIf g a b=>match instantiate_bound_read depth args g,instantiate_read_formula depth args a,instantiate_read_formula depth args b with
   Some g,Some a,Some b=>Some(ReadIf g a b)|_,_,_=>None end end.
Definition instantiate_read_source args f :=instantiate_read_formula 0 args f.
Theorem instantiate_bound_read_meaning e :forall depth args out rho locals w v,
 length locals=depth ->instantiate_bound_read depth args e=Some out ->
 (bound_evaluates rho locals w out v <->bound_evaluates rho(locals++terms_denote rho args)w e v).
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb];
 intros depth args out rho locals w v Len Run; cbn in Run.
 - destruct(instantiate_term depth args t)as[t'|]eqn:E; inversion Run; subst out.
   pose proof(@instantiate_term_meaning t depth args t' rho locals Len E)as Agree.
   split; intro H; inversion H; subst; apply BE_value; rewrite Agree in *; assumption.
 - inversion Run; subst out; split; intro H; inversion H; subst; apply BE_local; assumption.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; inversion Run; subst out.
   assert(forall value,bound_evaluates rho locals w a' value <->bound_evaluates rho(locals++terms_denote rho args)w a value)as Agree
   by(intro value; apply(IH depth args a' rho locals w value Len A)).
   split; intro H; inversion H; subst; eapply BE_read; try eassumption; apply Agree; eassumption.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; inversion Run; subst out.
   assert(forall value,bound_evaluates rho locals w a' value <->bound_evaluates rho(locals++terms_denote rho args)w a value)as Agree
   by(intro value; apply(IH depth args a' rho locals w value Len A)).
   split; intro H; inversion H; subst; constructor; apply Agree; assumption.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_bound_read depth args b)as[b'|]eqn:B; inversion Run; subst out.
   pose proof(fun v=>IHa depth args a' rho locals w v Len A)as Ea.
   pose proof(fun v=>IHb depth args b' rho locals w v Len B)as Eb.
   split; intro H; inversion H; subst; constructor; [apply Ea|apply Eb|apply Ea|apply Eb]; assumption.
 - destruct(instantiate_bound_read depth args g)as[g'|]eqn:G; [|discriminate].
   destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_bound_read depth args b)as[b'|]eqn:B; inversion Run; subst out.
   pose proof(fun v=>IHg depth args g' rho locals w v Len G)as Eg.
   pose proof(fun v=>IHa depth args a' rho locals w v Len A)as Ea.
   pose proof(fun v=>IHb depth args b' rho locals w v Len B)as Eb.
   split; intro H; inversion H; subst.
   + eapply BE_true; [apply Eg; eassumption|eassumption|apply Ea; assumption].
   + eapply BE_false; [apply Eg|apply Eb]; assumption.
   + eapply BE_true; [apply Eg; eassumption|eassumption|apply Ea; assumption].
   + eapply BE_false; [apply Eg|apply Eb]; assumption.

Qed.
Theorem instantiate_read_arguments_meaning es :forall depth args out rho locals w vs,
 length locals=depth ->instantiate_read_arguments depth args es=Some out ->
 (arguments_evaluate rho locals w out vs <->arguments_evaluate rho(locals++terms_denote rho args)w es vs).
Proof.
 induction es as[|e es IH]; intros depth args out rho locals w vs Len Run; cbn in Run.
 - inversion Run; subst out; split; intro H; inversion H; constructor.
 - destruct(instantiate_bound_read depth args e)as[e'|]eqn:E; [|discriminate].
   destruct(instantiate_read_arguments depth args es)as[es'|]eqn:Es; inversion Run; subst out.
   pose proof(fun v=>@instantiate_bound_read_meaning e depth args e' rho locals w v Len E)as Head.
   pose proof(fun vs=>IH depth args es' rho locals w vs Len Es)as Tail.
   split; intro H; inversion H; subst; constructor; [apply Head|apply Tail|apply Head|apply Tail]; assumption.
Qed.
Theorem instantiate_read_formula_meaning f :forall depth args out pred nl rho locals w p,
 length locals=depth ->instantiate_read_formula depth args f=Some out ->
 (read_source_meaning pred nl rho locals w out p <->read_source_meaning pred nl rho(locals++terms_denote rho args)w f p).
Proof.
 induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros depth args out pred nl rho locals w p Len Run; cbn in Run.
 - destruct(instantiate_read_arguments depth args es)as[es'|]eqn:E; inversion Run; subst out; cbn.
   setoid_rewrite(@instantiate_read_arguments_meaning es depth args es' rho locals w _ Len E); reflexivity.
 - destruct(instantiate_read_arguments depth args es)as[es'|]eqn:E; [|discriminate].
   destruct(instantiate_read_formula depth args body)as[body'|]eqn:B; inversion Run; subst out; cbn.
   setoid_rewrite(@instantiate_read_arguments_meaning es depth args es' rho locals w _ Len E).
   setoid_rewrite(IH depth args body' pred nl rho locals w p Len B); reflexivity.
 - destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   setoid_rewrite(IHa depth args a' pred nl rho locals w); [|exact Len|exact A].
   setoid_rewrite(IHb depth args b' pred nl rho locals w); [reflexivity|exact Len|exact B].
 - destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   rewrite(IHa depth args a' pred nl rho locals w p Len A),(IHb depth args b' pred nl rho locals w p Len B); reflexivity.
 - destruct(instantiate_read_formula(S depth)args body)as[body'|]eqn:B; inversion Run; subst out; cbn.
   split; intros[v H]; exists v; apply(IH(S depth)args body' pred nl rho(v::locals)w p ltac:(cbn; lia)B); exact H.
 - destruct(instantiate_bound_read depth args g)as[g'|]eqn:G; [|discriminate].
   destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   setoid_rewrite(@instantiate_bound_read_meaning g depth args g' rho locals w _ Len G).
   split; intros[v[Eval Body]]; exists v; split; [exact Eval| |exact Eval|]; destruct(Nat.eqb v 0);
   [apply(IHb depth args b' pred nl rho locals w p Len B)|apply(IHa depth args a' pred nl rho locals w p Len A)|
    apply(IHb depth args b' pred nl rho locals w p Len B)|apply(IHa depth args a' pred nl rho locals w p Len A)]; exact Body.
Qed.
