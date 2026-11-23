From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState QuantifiedAssertions MixedAssertions.
Import ListNotations.
Set Implicit Arguments.
Definition predicate_inclusion (a b:pred_interpretation) :=forall id args m p,a id args m p ->b id args m p.
Definition predicate_union (family:nat->pred_interpretation) :pred_interpretation :=fun id args m p=>exists n,family n id args m p.
Definition predicate_chain family :=forall i j,i<=j ->predicate_inclusion(family i)(family j).
Lemma atom_predicate_monotone a :forall pred pred' rho env m p,predicate_inclusion pred pred' ->atom_meaning pred rho env a m p ->atom_meaning pred' rho env a m p.
Proof.
 destruct a as[R args|a T[v|]|id args]; intros pred pred' rho env m p Incl Meaning; cbn in *;
 try exact Meaning; destruct(eval_qterms rho env args); [eapply Incl; exact Meaning|contradiction].
Qed.
Theorem formula_predicate_monotone f :forall pred pred' rho env m p,predicate_inclusion pred pred' ->formula_meaning pred rho env f m p ->formula_meaning pred' rho env f m p.
Proof.
 induction f as[|a|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred pred' rho env m p Incl Meaning; cbn in *.
 - exact Meaning.
 - eapply atom_predicate_monotone; eassumption.
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
 - destruct Meaning as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Meaning as[v H]; exists v; eapply IH; eassumption.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|contradiction].
Qed.
Theorem mixed_predicate_monotone f :forall pred pred' nl rho env w p,predicate_inclusion pred pred' ->mixed_meaning pred nl rho env w f p ->mixed_meaning pred' nl rho env w f p.
Proof.
 induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred pred' nl rho env w p Incl Meaning; cbn in *.
 - eapply formula_predicate_monotone; eassumption.
 - destruct(eval_qterms rho env args); [destruct Meaning as[NL Body]; split; [exact NL|eapply formula_predicate_monotone; eassumption]|contradiction].
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
 - destruct Meaning as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Meaning as[v H]; exists v; eapply IH; eassumption.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|contradiction].
Qed.
Lemma atom_predicate_finite a :forall family rho env m p,atom_meaning(predicate_union family)rho env a m p ->exists n,atom_meaning(family n)rho env a m p.
Proof.
 destruct a as[R args|a T[v|]|id args]; intros family rho env m p Meaning; cbn in *;
 try solve[exists 0; exact Meaning].
 destruct(eval_qterms rho env args); [exact Meaning|contradiction].
Qed.
Theorem formula_predicate_finite f :forall family rho env m p,predicate_chain family ->
 formula_meaning(predicate_union family)rho env f m p ->exists n,formula_meaning(family n)rho env f m p.
Proof.
 induction f as[|a|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros family rho env m p Chain Meaning; cbn in *.
 - exists 0; exact Meaning.
 - eapply atom_predicate_finite; exact Meaning.
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; destruct(IHa family rho env m pa Chain A)as[na Ha]; destruct(IHb family rho env m pb Chain B)as[nb Hb].
   exists(Nat.max na nb),pa,pb; split; [exact D|]. split; [exact J|]. split.
   + eapply formula_predicate_monotone; [apply Chain,Nat.le_max_l|exact Ha].
   + eapply formula_predicate_monotone; [apply Chain,Nat.le_max_r|exact Hb].
 - destruct Meaning as[A|B]; [destruct(IHa family rho env m p Chain A)as[n H]; exists n; left|destruct(IHb family rho env m p Chain B)as[n H]; exists n; right]; exact H.
 - destruct Meaning as[v H]; destruct(IH family rho(v::env)m p Chain H)as[n Hn]; exists n,v; exact Hn.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|contradiction].
Qed.
Theorem mixed_predicate_finite f :forall family nl rho env w p,predicate_chain family ->
 mixed_meaning(predicate_union family)nl rho env w f p ->exists n,mixed_meaning(family n)nl rho env w f p.
Proof.
 induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros family nl rho env w p Chain Meaning; cbn in *.
 - eapply formula_predicate_finite; eassumption.
 - destruct(eval_qterms rho env args); [|contradiction]. destruct Meaning as[NL Body].
   destruct(@formula_predicate_finite f family rho env(wmem w)p Chain Body)as[n H]; exists n; auto.
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; destruct(IHa family nl rho env w pa Chain A)as[na Ha]; destruct(IHb family nl rho env w pb Chain B)as[nb Hb].
   exists(Nat.max na nb),pa,pb; split; [exact D|]. split; [exact J|]. split.
   + eapply mixed_predicate_monotone; [apply Chain,Nat.le_max_l|exact Ha].
   + eapply mixed_predicate_monotone; [apply Chain,Nat.le_max_r|exact Hb].
 - destruct Meaning as[A|B]; [destruct(IHa family nl rho env w p Chain A)as[n H]; exists n; left|destruct(IHb family nl rho env w p Chain B)as[n H]; exists n; right]; exact H.
 - destruct Meaning as[v H]; destruct(IH family nl rho(v::env)w p Chain H)as[n Hn]; exists n,v; exact Hn.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|contradiction].
Qed.
Theorem mixed_predicate_union_meaning f family nl rho env w p :predicate_chain family ->
 (mixed_meaning(predicate_union family)nl rho env w f p <->exists n,mixed_meaning(family n)nl rho env w f p).
Proof.
 intro Chain; split; [apply mixed_predicate_finite,Chain|].
 intros[n H]; eapply mixed_predicate_monotone; [intros id args m owned Body; exists n; exact Body|exact H].
Qed.
