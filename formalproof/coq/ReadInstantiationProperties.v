From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport Instantiation MixedTemplateScope
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceInstantiation.
Import ListNotations.
Set Implicit Arguments.
Lemma scoped_bound_read_instantiates e :forall depth args,bound_expr_scoped(depth+length args)e ->
 exists out,instantiate_bound_read depth args e=Some out.
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros depth args Scope; cbn in *.
 - destruct(scoped_term_instantiates t depth args Scope)as[out E]; rewrite E; eexists; reflexivity.
 - eexists; reflexivity.
 - destruct(IH depth args Scope)as[out E]; rewrite E; eexists; reflexivity.
 - destruct(IH depth args Scope)as[out E]; rewrite E; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa depth args A)as[a' Ea]; destruct(IHb depth args B)as[b' Eb]; rewrite Ea,Eb; eexists; reflexivity.
 - destruct Scope as[G[A B]]; destruct(IHg depth args G)as[g' Eg]; destruct(IHa depth args A)as[a' Ea]; destruct(IHb depth args B)as[b' Eb]; rewrite Eg,Ea,Eb; eexists; reflexivity.
Qed.
Lemma scoped_read_arguments_instantiate es :forall depth args,arguments_scoped(depth+length args)es ->
 exists out,instantiate_read_arguments depth args es=Some out.
Proof.
 induction es as[|e es IH]; intros depth args Scope; cbn; [eexists; reflexivity|].
 inversion Scope; subst; destruct(scoped_bound_read_instantiates e depth args H1)as[e' E].
 destruct(IH depth args H2)as[es' Es]; rewrite E,Es; eexists; reflexivity.
Qed.
Theorem scoped_read_formula_instantiates f :forall depth args,read_formula_scoped(depth+length args)f ->
 exists out,instantiate_read_formula depth args f=Some out.
Proof.
 induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros depth args Scope; cbn in *.
 - destruct(@scoped_read_arguments_instantiate es depth args Scope)as[out E]; rewrite E; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(@scoped_read_arguments_instantiate es depth args A)as[es' E]; destruct(IH depth args B)as[b' Eb]; rewrite E,Eb; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa depth args A)as[a' Ea]; destruct(IHb depth args B)as[b' Eb]; rewrite Ea,Eb; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa depth args A)as[a' Ea]; destruct(IHb depth args B)as[b' Eb]; rewrite Ea,Eb; eexists; reflexivity.
 - destruct(IH(S depth)args Scope)as[out E]; rewrite E; eexists; reflexivity.
 - destruct Scope as[G[A B]]; destruct(scoped_bound_read_instantiates g depth args G)as[g' Eg];
   destruct(IHa depth args A)as[a' Ea]; destruct(IHb depth args B)as[b' Eb]; rewrite Eg,Ea,Eb; eexists; reflexivity.
Qed.
Lemma instantiate_bound_read_bounded e :forall depth args out n,below n(terms_vars args) ->below n(bound_expr_vars e) ->
 instantiate_bound_read depth args e=Some out ->below n(bound_expr_vars out).
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb]; intros depth args out n Args Vars Run; cbn in Run,Vars.
 - destruct(instantiate_term depth args t)as[t'|]eqn:E; inversion Run; subst out; eapply instantiate_term_bounded; eassumption.
 - inversion Run; subst out; exact Vars.
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; inversion Run; subst out; exact(IH depth args a' n Args Vars A).
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; inversion Run; subst out; exact(IH depth args a' n Args Vars A).
 - destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_bound_read depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   apply below_app in Vars as[Va Vb]; apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(instantiate_bound_read depth args g)as[g'|]eqn:G; [|discriminate].
   destruct(instantiate_bound_read depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_bound_read depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb].
   apply below_app; split; [eapply IHg; eassumption|]. apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
Qed.
Lemma instantiate_read_arguments_bounded es :forall depth args out n,below n(terms_vars args) ->below n(arguments_vars es) ->
 instantiate_read_arguments depth args es=Some out ->below n(arguments_vars out).
Proof.
 induction es as[|e es IH]; intros depth args out n Args Vars Run; cbn in Run,Vars.
 - inversion Run; subst out; exact Vars.
 - destruct(instantiate_bound_read depth args e)as[e'|]eqn:E; [|discriminate].
   destruct(instantiate_read_arguments depth args es)as[es'|]eqn:Es; inversion Run; subst out; cbn.
   apply below_app in Vars as[Ve Ves]; apply below_app; split; [eapply instantiate_bound_read_bounded|eapply IH]; eassumption.
Qed.
Theorem instantiate_read_formula_bounded f :forall depth args out n,below n(terms_vars args) ->below n(read_formula_vars f) ->
 instantiate_read_formula depth args f=Some out ->below n(read_formula_vars out).
Proof.
 induction f as[k es|id es body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros depth args out n Args Vars Run; cbn in Run,Vars.
 - destruct(instantiate_read_arguments depth args es)as[es'|]eqn:E; inversion Run; subst out; eapply instantiate_read_arguments_bounded; eassumption.
 - destruct(instantiate_read_arguments depth args es)as[es'|]eqn:E; [|discriminate].
   destruct(instantiate_read_formula depth args body)as[body'|]eqn:B; inversion Run; subst out; cbn.
   apply below_app in Vars as[Ve Vb]; apply below_app; split; [eapply instantiate_read_arguments_bounded|eapply IH]; eassumption.
 - destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   apply below_app in Vars as[Va Vb]; apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   apply below_app in Vars as[Va Vb]; apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(instantiate_read_formula(S depth)args body)as[body'|]eqn:B; inversion Run; subst out; exact(IH(S depth)args body' n Args Vars B).
 - destruct(instantiate_bound_read depth args g)as[g'|]eqn:G; [|discriminate].
   destruct(instantiate_read_formula depth args a)as[a'|]eqn:A; [|discriminate].
   destruct(instantiate_read_formula depth args b)as[b'|]eqn:B; inversion Run; subst out; cbn.
   apply below_app in Vars as[Vg Vars]; apply below_app in Vars as[Va Vb].
   apply below_app; split; [eapply instantiate_bound_read_bounded; eassumption|].
   apply below_app; split; [eapply IHa|eapply IHb]; eassumption.
Qed.
