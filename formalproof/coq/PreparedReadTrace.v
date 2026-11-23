From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedAssertions QuantifiedSupport BoundReadExpressions ReadArguments ReadBindingPreparation
 BoundValueReadTrace ResolvedReadTrace ArgumentReadFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem prepared_bound_value_trace e env out rho w value reads :prepare_bound_read env e=Some out ->
 (bound_value_reads rho [] w out value reads <->bound_value_reads rho(map(denote rho)env)w e value reads).
Proof.
 intro Run; destruct(prepared_bound_resolves e env Run)as[resolved[Original Prepared]].
 rewrite (@resolved_bound_value_reads out [] resolved rho w value reads Prepared).
 rewrite (@resolved_bound_value_reads e env resolved rho w value reads Original); reflexivity.
Qed.
Theorem prepared_arguments_value_trace es :forall env out rho w values reads,prepare_read_arguments env es=Some out ->
 (argument_value_reads rho [] w out values reads <->argument_value_reads rho(map(denote rho)env)w es values reads).
Proof.
 induction es as[|e es IH]; intros env out rho w values reads Run; cbn in Run.
 - inversion Run; subst; split; intro Trace; inversion Trace; constructor.
 - destruct(prepare_bound_read env e)as[ee|]eqn:E; [|discriminate].
   destruct(prepare_read_arguments env es)as[rest|]eqn:Es; inversion Run; subst out.
   split; intro Trace; inversion Trace; subst; constructor.
   + apply(@prepared_bound_value_trace e env ee rho w _ _ E); assumption.
   + apply(IH env rest rho w _ _ Es); assumption.
   + apply(@prepared_bound_value_trace e env ee rho w _ _ E); assumption.
   + apply(IH env rest rho w _ _ Es); assumption.
Qed.
Theorem argument_value_trace_agree rho env w es values reads :argument_value_reads rho env w es values reads ->
 forall rho',agree_on(arguments_vars es)rho rho' ->argument_value_reads rho' env w es values reads.
Proof.
 intro Trace; induction Trace; intros rho' Agree; [constructor|].
 apply agree_app in Agree as[A B]; constructor.
 - eapply bound_value_reads_agree; eassumption.
 - apply IHTrace,B.
Qed.
Theorem argument_trace_environment_equivalent es rho1 rho2 env1 env2 w values reads :
 arguments_scoped(length env1)es ->arguments_scoped(length env2)es ->
 terms_denote rho1 env1=terms_denote rho2 env2 ->agree_on(arguments_vars es)rho1 rho2 ->
 (argument_reads rho1 env1 w es values reads <->argument_reads rho2 env2 w es values reads).
Proof.
 intros Scope1 Scope2 Env Agree.
 rewrite (@argument_reads_value_environment es rho1 env1 w values reads Scope1),
   (@argument_reads_value_environment es rho2 env2 w values reads Scope2).
 change (argument_value_reads rho1 (terms_denote rho1 env1) w es values reads <->
   argument_value_reads rho2 (terms_denote rho2 env2) w es values reads).
 rewrite Env; split; intro Trace.
 - eapply argument_value_trace_agree; eassumption.
 - eapply argument_value_trace_agree; [exact Trace|intros x Member; symmetry; apply Agree,Member].
Qed.
Lemma literal_parameters_denote rho values :terms_denote rho(map Lit values)=values.
Proof. unfold terms_denote; induction values; cbn; [reflexivity|rewrite IHvalues; reflexivity]. Qed.
Theorem closed_argument_trace_literalization es rho canonical args w values reads :
 arguments_scoped(length args)es ->below 0(arguments_vars es) ->
 (argument_reads rho args w es values reads <->
 argument_reads canonical(map Lit(terms_denote rho args))w es values reads).
Proof.
 intros Scope Closed; apply argument_trace_environment_equivalent.
 - exact Scope.
 - rewrite length_map; unfold terms_denote; rewrite length_map; exact Scope.
 - rewrite literal_parameters_denote; reflexivity.
 - intros x Member; specialize(Closed x Member); lia.
Qed.
