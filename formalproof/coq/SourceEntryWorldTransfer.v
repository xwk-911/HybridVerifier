From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 QuantifiedAssertions QuantifiedSupport BoundReadExpressions ReadArguments ReadSourceAssertions MemoryFrame
 ReadSourceWorldExtension NLFootprintSupport.
Import ListNotations.
Set Implicit Arguments.
Fixpoint bound_local_names e :list nat :=match e with
 |BValue _=>[]|BLocal x _=>[x]|BRead e _|BUnary _ e=>bound_local_names e
 |BBinary _ a b=>bound_local_names a++bound_local_names b
 |BIf g a b=>bound_local_names g++bound_local_names a++bound_local_names b end.
Definition argument_local_names es :=flat_map bound_local_names es.
Fixpoint source_local_names f :=match f with
 |ReadAtom _ args=>argument_local_names args
 |ReadNL _ args body=>argument_local_names args++source_local_names body
 |ReadSep a b|ReadOr a b=>source_local_names a++source_local_names b
 |ReadExists body=>source_local_names body
 |ReadIf g a b=>bound_local_names g++source_local_names a++source_local_names b end.
Definition source_world_extension_on names w w' :=
 subperm(wperm w)(wperm w') /\memory_agrees(wperm w)(wmem w)(wmem w') /\
 forall x,In x names ->forall a,wenv w x=Some a ->wenv w' x=Some a.
Lemma source_world_extension_subset names larger w w' :incl names larger ->source_world_extension_on larger w w' ->source_world_extension_on names w w'.
Proof. intros Include[Sub[Mem Env]]; split; [exact Sub|]. split; [exact Mem|]. intros x Member; apply Env,Include,Member. Qed.
Lemma bound_evaluation_extension_on rho env w e value :bound_evaluates rho env w e value ->
 forall w',source_world_extension_on(bound_local_names e)w w' ->bound_evaluates rho env w' e value.
Proof.
 intro Eval; induction Eval; intros w' Ext; pose proof Ext as[Sub[Mem Loc]].
 - constructor; assumption.
 - apply BE_local; inversion H; subst; eapply Eval_local.
   + apply Loc; [left; reflexivity|eassumption].
   + apply Sub; eassumption.
   + eassumption.
   + rewrite <-Mem; eassumption.
 - eapply BE_read; [apply IHEval,Ext|apply Sub; exact H|exact H0|rewrite <-Mem; assumption].
 - constructor; apply IHEval,Ext.
 - constructor; [apply IHEval1|apply IHEval2]; eapply source_world_extension_subset; [|exact Ext| |exact Ext];
   intros x Member; cbn; apply in_or_app; auto.
 - eapply BE_true; [apply IHEval1|exact H|apply IHEval2]; eapply source_world_extension_subset;
   [|exact Ext| |exact Ext]; intros x Member; cbn; repeat rewrite in_app_iff; auto.
 - eapply BE_false; [apply IHEval1|apply IHEval2]; eapply source_world_extension_subset;
   [|exact Ext| |exact Ext]; intros x Member; cbn; repeat rewrite in_app_iff; auto.
Qed.
Lemma arguments_extension_on rho env w es values :arguments_evaluate rho env w es values ->
 forall w',source_world_extension_on(argument_local_names es)w w' ->arguments_evaluate rho env w' es values.
Proof.
 intro Eval; induction Eval as[|e v es vs Head Tail IH]; intros w' Ext; constructor.
 - eapply bound_evaluation_extension_on; [exact Head|]. eapply source_world_extension_subset; [|exact Ext].
   intros z Member; change(In z(bound_local_names e++argument_local_names es)); apply in_or_app; auto.
 - apply IH; eapply source_world_extension_subset; [|exact Ext].
   intros z Member; change(In z(bound_local_names e++argument_local_names es)); apply in_or_app; auto.
Qed.
Theorem read_source_world_transfer_on f :forall pred nl nl' rho env w w' p,
 predicates_local pred ->source_world_extension_on(source_local_names f)w w' ->
 (forall id args,nl id args w ->nl' id args w') ->subperm p(wperm w) ->
 read_source_meaning pred nl rho env w f p ->read_source_meaning pred nl' rho env w' f p.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl nl' rho env w w' p Local Ext NL Sub Meaning; cbn in Meaning|-*.
 - destruct Meaning as[values[Eval Atom]]; exists values; split.
   + eapply arguments_extension_on; eassumption.
   + eapply read_atom_memory_frame; [exact Local|intros x Own; apply(proj1(proj2 Ext)),Sub,Own|exact Atom].
 - destruct Meaning as[values[Eval[Condition Body]]]; exists values; split.
   + eapply arguments_extension_on; [exact Eval|]. eapply source_world_extension_subset; [|exact Ext].
     intros x Member; cbn; apply in_or_app; auto.
   + split; [apply NL,Condition|]. eapply IH; try eassumption.
     eapply source_world_extension_subset; [|exact Ext]. intros x Member; cbn; apply in_or_app; auto.
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split.
   + eapply IHa; [exact Local| |exact NL|intros x Own; apply Sub,J; left; exact Own|exact A].
     eapply source_world_extension_subset; [|exact Ext]. intros x Member; cbn; apply in_or_app; auto.
   + eapply IHb; [exact Local| |exact NL|intros x Own; apply Sub,J; right; exact Own|exact B].
     eapply source_world_extension_subset; [|exact Ext]. intros x Member; cbn; apply in_or_app; auto.
 - destruct Meaning as[A|B].
   + left; eapply IHa; try eassumption; eapply source_world_extension_subset; [|exact Ext]. intros x Member; cbn; apply in_or_app; auto.
   + right; eapply IHb; try eassumption; eapply source_world_extension_subset; [|exact Ext]. intros x Member; cbn; apply in_or_app; auto.
 - destruct Meaning as[value Body]; exists value; eapply IH; eassumption.
 - destruct Meaning as[value[Eval Body]]; exists value; split.
   + eapply bound_evaluation_extension_on; [exact Eval|]. eapply source_world_extension_subset; [|exact Ext].
     intros x Member; cbn; repeat rewrite in_app_iff; auto.
   + destruct(Nat.eqb value 0).
     * eapply IHb; try eassumption. eapply source_world_extension_subset; [|exact Ext].
       intros x Member; cbn; repeat rewrite in_app_iff; auto.
     * eapply IHa; try eassumption. eapply source_world_extension_subset; [|exact Ext].
       intros x Member; cbn; repeat rewrite in_app_iff; auto.
Qed.
Theorem supported_source_world_transfer f pred nl demand rho env w w' p :
 predicates_local pred ->nl_demand_sound nl demand ->source_world_extension_on(source_local_names f)w w' ->subperm p(wperm w) ->
 read_source_meaning pred(supported_nl nl demand(wperm w))rho env w f p ->read_source_meaning pred nl rho env w' f p.
Proof.
 intros Local Demand Ext Sub Meaning; eapply read_source_world_transfer_on; [exact Local|exact Ext| |exact Sub|exact Meaning].
 intros id args[Condition Support]; apply(Demand id args w w'); [exact Support| | |exact Condition].
 - eapply Forall_impl; [|exact Support]. intros a Own; apply(proj1 Ext),Own.
 - intros a Member; apply(proj1(proj2 Ext)); apply Forall_forall with(x:=a)in Support; assumption.
Qed.
