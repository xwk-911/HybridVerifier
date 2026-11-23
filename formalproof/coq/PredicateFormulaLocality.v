From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame QuantifiedAssertions MixedAssertions.
Import ListNotations.
Set Implicit Arguments.
Lemma atom_assertion_local a pred rho env :predicates_local pred ->assertion_local(atom_meaning pred rho env a).
Proof.
 intro Local; destruct a as[R args|a T[v|]|id args]; cbn.
 - destruct(eval_qterms rho env args); [apply pure_local|intros m m' p A F; contradiction].
 - destruct(eval_qterm rho env a), (eval_qterm rho env v); try apply data_at_local; intros m m' p A F; contradiction.
 - destruct(eval_qterm rho env a); [apply undef_data_at_local|intros m m' p A F; contradiction].
 - destruct(eval_qterms rho env args); [apply Local|intros m m' p A F; contradiction].
Qed.
Theorem formula_assertion_local f :forall pred rho env,predicates_local pred ->assertion_local(formula_meaning pred rho env f).
Proof.
 induction f as[|a|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred rho env Local; cbn.
 - apply emp_local.
 - apply atom_assertion_local,Local.
 - apply sep_local; [apply IHa|apply IHb]; exact Local.
 - apply or_local; [apply IHa|apply IHb]; exact Local.
 - apply exists_local; intro v; apply IH,Local.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [apply IHb|apply IHa]; exact Local|intros m m' p A F; contradiction].
Qed.
Definition nl_world_preserved (nl:nl_interpretation) w w' :=forall id args,nl id args w ->nl id args w'.
Theorem mixed_meaning_memory_frame f :forall pred nl rho env w w' protected p,
 predicates_local pred ->memory_agrees protected(wmem w)(wmem w') ->subperm p protected ->nl_world_preserved nl w w' ->
 mixed_meaning pred nl rho env w f p ->mixed_meaning pred nl rho env w' f p.
Proof.
 induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred nl rho env w w' protected p Local Agree Sub NL Meaning; cbn in *.
 - apply(@formula_assertion_local f pred rho env Local(wmem w)(wmem w')p); [intros x Own; apply Agree,Sub,Own|exact Meaning].
 - destruct(eval_qterms rho env args); [|contradiction]. destruct Meaning as[Condition Body]; split; [apply NL,Condition|].
   apply(@formula_assertion_local f pred rho env Local(wmem w)(wmem w')p); [intros x Own; apply Agree,Sub,Own|exact Body].
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split.
   + eapply IHa; [exact Local|exact Agree|intros x Own; apply Sub,J; left; exact Own|exact NL|exact A].
   + eapply IHb; [exact Local|exact Agree|intros x Own; apply Sub,J; right; exact Own|exact NL|exact B].
 - destruct Meaning as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Meaning as[v H]; exists v; eapply IH; eassumption.
 - destruct(eval_qterm rho env g)as[v|]; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|contradiction].
Qed.
(* NL is interpreted in the whole owned world, not the empty footprint of
   its syntactic pure guard. This permits ownership-sensitive local NL. *)
Definition nl_footprint_local (nl:nl_interpretation) :=forall m m' p locals,
 memory_agrees p m m' ->nl_world_preserved nl(World m p locals)(World m' p locals).
Definition owned_formula pred nl rho env f :SL :=fun m p=>mixed_meaning pred nl rho env(World m p(fun _=>None))f p.
Theorem owned_formula_local pred nl rho env f :predicates_local pred ->nl_footprint_local nl ->assertion_local(owned_formula pred nl rho env f).
Proof.
 intros Local NL m m' p Agree Meaning; eapply(@mixed_meaning_memory_frame f pred nl rho env(World m p(fun _=>None))(World m' p(fun _=>None))p p);
 [exact Local|exact Agree|intros a Own; exact Own|apply NL,Agree|exact Meaning].
Qed.
Lemma empty_nl_footprint_local :nl_footprint_local(fun _ _ _=>False).
Proof. intros m m' p locals Agree id args F; contradiction. Qed.
