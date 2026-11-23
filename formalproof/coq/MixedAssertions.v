From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders HybridContracts.
Import ListNotations.
Set Implicit Arguments.

(* Full HFORMULA grammar from source section 1. NL arguments use the same
   de Bruijn binders as the formal formula; free symbols cannot be captured.
   NL is a condition on the whole world, not an additional SL footprint. *)
Inductive hformula := HPhi(f:qformula) | HNL(id:nat)(args:list qterm)(f:qformula)
  | HSep(a b:hformula) | HOr(a b:hformula) | HExists(body:hformula)
  | HIf(guard:qterm)(yes no:hformula).
Fixpoint hformula_vars f := match f with
  | HPhi f=>qformula_vars f | HNL _ args f=>flat_map qterm_vars args++qformula_vars f
  | HSep a b | HOr a b=>hformula_vars a++hformula_vars b
  | HExists body=>hformula_vars body
  | HIf guard a b=>qterm_vars guard++hformula_vars a++hformula_vars b end.
Fixpoint mixed_meaning pred nl rho env w f : permission->Prop := match f with
  | HPhi f=>formula_meaning pred rho env f(wmem w)
  | HNL id args f=>fun p=>match eval_qterms rho env args with
      Some values=>nl id values w /\formula_meaning pred rho env f(wmem w)p | None=>False end
  | HSep a b=>sep(fun _=>mixed_meaning pred nl rho env w a)(fun _=>mixed_meaning pred nl rho env w b)(wmem w)
  | HOr a b=>fun p=>mixed_meaning pred nl rho env w a p \/mixed_meaning pred nl rho env w b p
  | HExists body=>fun p=>exists v,mixed_meaning pred nl rho(v::env)w body p
  | HIf guard a b=>match eval_qterm rho env guard with Some v=>
      if Nat.eqb v 0 then mixed_meaning pred nl rho env w b else mixed_meaning pred nl rho env w a
      | None=>fun _=>False end end.
Theorem mixed_meaning_agree f : forall pred nl rho rho' env w p,
  agree_on(hformula_vars f)rho rho' ->mixed_meaning pred nl rho env w f p <->mixed_meaning pred nl rho' env w f p.
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho rho' env w p Agree; cbn in Agree|-*.
  - apply formula_meaning_agree,Agree.
  - apply agree_app in Agree as[Aargs Af]; rewrite(@eval_qterms_agree args rho rho' env Aargs).
    destruct(eval_qterms rho' env args); [rewrite(@formula_meaning_agree f pred rho rho' env(wmem w)p Af)|]; reflexivity.
  - apply agree_app in Agree as[Aa Ab]; unfold sep.
    setoid_rewrite(IHa pred nl rho rho' env w); [|exact Aa].
    setoid_rewrite(IHb pred nl rho rho' env w); [reflexivity|exact Ab].
  - apply agree_app in Agree as[Aa Ab]. rewrite(IHa pred nl rho rho' env w p Aa),(IHb pred nl rho rho' env w p Ab); reflexivity.
  - split; intros[v Body]; exists v; [apply(IH pred nl rho rho' (v::env) w p Agree)|apply(IH pred nl rho rho' (v::env) w p Agree)]; exact Body.
  - apply agree_app in Agree as[At A]; apply agree_app in A as[Aa Ab].
    rewrite(@eval_qterm_agree t rho rho' env At).
    destruct(eval_qterm rho' env t)as[v|]; [destruct(Nat.eqb v 0)|]; [apply IHb|apply IHa|reflexivity]; assumption.
Qed.
Lemma mixed_shift pred nl rho rho' env f n w p :
  below n(terms_vars env) ->below n(hformula_vars f) ->agrees_below n rho rho' ->
  mixed_meaning pred nl rho(map(denote rho)env)w f p ->mixed_meaning pred nl rho'(map(denote rho')env)w f p.
Proof.
  intros Be Bf A H; rewrite <-(@env_agree rho rho' env(bounded_agreement Be A)).
  apply(@mixed_meaning_agree f pred nl rho rho'(map(denote rho)env)w p(bounded_agreement Bf A)); exact H.
Qed.
Lemma resolve_free_terms env ts : resolve_terms env(map QFree ts)=Some ts.
Proof. induction ts; cbn; [reflexivity|rewrite IHts; reflexivity]. Qed.
Lemma eval_free_terms rho env ts : eval_qterms rho env(map QFree ts)=Some(terms_denote rho ts).
Proof. induction ts; cbn; [reflexivity|rewrite IHts; reflexivity]. Qed.
Lemma free_term_vars ts : flat_map qterm_vars(map QFree ts)=terms_vars ts.
Proof. unfold terms_vars; induction ts; cbn; congruence. Qed.
Definition embed_hybrid f := match f with
  | Formal f=>HPhi f | WithNL atom f=>HNL(nl_id atom)(map QFree(nl_args atom))f end.
Lemma embed_hybrid_vars f : hformula_vars(embed_hybrid f)=hybrid_vars f.
Proof. destruct f; cbn; [reflexivity|rewrite free_term_vars; reflexivity]. Qed.
Lemma embed_hybrid_meaning f pred nl rho w p : mixed_meaning pred nl rho[]w(embed_hybrid f)p <->hybrid_meaning pred nl rho w f p.
Proof. destruct f; cbn; [reflexivity|rewrite eval_free_terms; reflexivity]. Qed.
