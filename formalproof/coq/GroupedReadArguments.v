From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions
 QuantifiedSupport ProductionBinders BoundReadExpressions ReadArguments SourceArgumentCompilation.
Import ListNotations.
Set Implicit Arguments.

Record source_nl_group := SourceNLGroup {group_id:nat; group_arguments:list bound_expr}.
Definition flatten_groups groups :=flat_map group_arguments groups.
Definition source_groups nl rho env w groups :=Forall(fun g=>source_argument_nl nl rho env w(group_arguments g)(group_id g))groups.
Fixpoint group_values_hold (nl:nl_interpretation) w groups values :=match groups with
 |[]=>True
 |g::gs=>nl(group_id g)(firstn(length(group_arguments g))values)w /\
   group_values_hold nl w gs(skipn(length(group_arguments g))values)end.
Fixpoint group_atoms groups values :=match groups with
 |[]=>[]
 |g::gs=>NLAtom(group_id g)(firstn(length(group_arguments g))values)::
   group_atoms gs(skipn(length(group_arguments g))values)end.
Lemma arguments_split rho env w es tail values :arguments_evaluate rho env w(es++tail)values ->
 arguments_evaluate rho env w es(firstn(length es)values) /\
 arguments_evaluate rho env w tail(skipn(length es)values).
Proof.
 revert values; induction es as[|e es IH]; intros values Eval; cbn; [split; [constructor|exact Eval]|].
 inversion Eval as[|a b aa bb EV REST]; subst; cbn; destruct(IH _ REST)as[A B]; split; [constructor; assumption|exact B].
Qed.
Lemma arguments_length rho env w es values :arguments_evaluate rho env w es values ->length es=length values.
Proof. intro Eval; induction Eval; cbn; congruence. Qed.
Lemma source_groups_flat nl rho env w groups :source_groups nl rho env w groups <->
 exists values,arguments_evaluate rho(map(denote rho)env)w(flatten_groups groups)values /\group_values_hold nl w groups values.
Proof.
 induction groups as[|g gs IH]; cbn[flatten_groups flat_map group_values_hold]; unfold source_groups in *; cbn.
 - split; [intro H; exists []; split; [constructor|exact I]|intro H; constructor].
 - split.
   + intro Source; inversion Source as[|a rest Head Tail]; subst; apply IH in Tail as[vs[Eval Rest]].
     destruct Head as[head[Ev NL]]; exists(head++vs); split; [apply Forall2_app; assumption|].
     rewrite(arguments_length Ev),firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag; cbn.
     rewrite app_nil_r; auto.
   + intros[values[Eval[NL Rest]]]; destruct(@arguments_split rho (map(denote rho)env) w (group_arguments g) (flatten_groups gs) values Eval)as[Head Tail].
     constructor; [exists(firstn(length(group_arguments g))values); auto|apply IH; eexists; eauto].
Qed.
Lemma group_atoms_meaning nl rho w groups values :
 Forall(fun a=>nl_holds nl rho a w)(group_atoms groups values) <->
 group_values_hold nl w groups(terms_denote rho values).
Proof.
 revert values; induction groups as[|g gs IH]; intro values; cbn[group_atoms group_values_hold]; [split; [intro H; exact I|intro H; constructor]|].
 rewrite Forall_cons_iff,IH; unfold nl_holds; cbn[nl_id nl_args]; unfold terms_denote.
 rewrite firstn_map,skipn_map; reflexivity.
Qed.
Lemma terms_prefix_bounded n values k :below n(terms_vars values) ->below n(terms_vars(firstn k values)).
Proof.
 intro Bound; rewrite <-(firstn_skipn k values)in Bound; unfold terms_vars in Bound; rewrite flat_map_app in Bound.
 apply below_app in Bound; tauto.
Qed.
Lemma terms_suffix_bounded n values k :below n(terms_vars values) ->below n(terms_vars(skipn k values)).
Proof.
 intro Bound; rewrite <-(firstn_skipn k values)in Bound; unfold terms_vars in Bound; rewrite flat_map_app in Bound.
 apply below_app in Bound; tauto.
Qed.
Lemma group_atoms_bounded groups n values :below n(terms_vars values) ->
 below n(flat_map(fun a=>terms_vars(nl_args a))(group_atoms groups values)).
Proof.
 revert values; induction groups as[|g gs IH]; intros values Bound; cbn; [intros x F; contradiction|].
 apply below_app; split; [apply terms_prefix_bounded,Bound|apply IH,terms_suffix_bounded,Bound].
Qed.
