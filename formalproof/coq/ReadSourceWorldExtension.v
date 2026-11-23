From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions MemoryFrame
 PredicateFormulaLocality RecursiveReadPredicates ReadPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
(* Existing bindings and owned cells are preserved; new bindings and permissions
   may be added. No condition is imposed on previously inaccessible memory. *)
Definition read_world_extension w w' :=
 subperm (wperm w) (wperm w') /\ memory_agrees (wperm w) (wmem w) (wmem w') /\
 (forall x a,wenv w x=Some a ->wenv w' x=Some a).
Lemma bound_evaluation_world_extension rho env w e v :bound_evaluates rho env w e v ->
 forall w',read_world_extension w w' ->bound_evaluates rho env w' e v.
Proof.
 intro Eval; induction Eval; intros w' Ext; destruct Ext as[Sub[Mem Loc]].
 - constructor; exact H.
 - apply BE_local; inversion H; subst.
   eapply Eval_local; [apply Loc; eassumption|apply Sub; eassumption|eassumption|].
   rewrite <-Mem; eassumption.
 - eapply BE_read; [apply IHEval; repeat split; assumption|apply Sub; exact H|exact H0|].
   rewrite <-Mem; assumption.
 - constructor; apply IHEval; repeat split; assumption.
 - constructor; [apply IHEval1|apply IHEval2]; repeat split; assumption.
 - eapply BE_true; [apply IHEval1; repeat split; assumption|exact H|apply IHEval2; repeat split; assumption].
 - eapply BE_false; [apply IHEval1|apply IHEval2]; repeat split; assumption.
Qed.
Lemma arguments_world_extension rho env w es vs :arguments_evaluate rho env w es vs ->
 forall w',read_world_extension w w' ->arguments_evaluate rho env w' es vs.
Proof.
 intro Eval; induction Eval; intros w' Ext; constructor.
 - eapply bound_evaluation_world_extension; eassumption.
 - apply IHEval,Ext.
Qed.
Lemma read_atom_memory_frame pred kind values w w' p :predicates_local pred ->
 memory_agrees p(wmem w)(wmem w') ->read_atom_meaning pred kind values w p ->read_atom_meaning pred kind values w' p.
Proof.
 intros Local Agree; destruct kind; cbn; try tauto.
 - destruct values as[|a[|v[|extra rest]]]; cbn; try tauto.
   apply data_at_local,Agree.
 - destruct values as[|a[|extra rest]]; cbn; try tauto.
   apply undef_data_at_local,Agree.
 - apply Local,Agree.
Qed.
Theorem read_source_world_extension f :forall pred nl rho env w w' p,
 predicates_local pred ->read_world_extension w w' ->nl_world_preserved nl w w' ->subperm p(wperm w) ->
 read_source_meaning pred nl rho env w f p ->read_source_meaning pred nl rho env w' f p.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl rho env w w' p Local Ext NL Sub Meaning; cbn in *.
 - destruct Meaning as[values[Eval Atom]]; exists values; split.
   + eapply arguments_world_extension; eassumption.
   + eapply read_atom_memory_frame; [exact Local|intros x Own; apply(proj1(proj2 Ext)),Sub,Own|exact Atom].
 - destruct Meaning as[values[Eval[Condition Body]]]; exists values; split.
   + eapply arguments_world_extension; eassumption.
   + split; [apply NL,Condition|eapply IH; eassumption].
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split.
   + eapply IHa; [exact Local|exact Ext|exact NL|intros x Own; apply Sub,J; left; exact Own|exact A].
   + eapply IHb; [exact Local|exact Ext|exact NL|intros x Own; apply Sub,J; right; exact Own|exact B].
 - destruct Meaning as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Meaning as[v Body]; exists v; eapply IH; eassumption.
 - destruct Meaning as[v[Eval Body]]; exists v; split.
   + eapply bound_evaluation_world_extension; eassumption.
   + destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption.
Qed.
Theorem recursive_read_predicate_ambient check table nl id args w p :
 symcheck_sound check ->below 0(read_formula_vars(read_predicate_body(table id))) ->
 nl_footprint_local nl ->subperm p(wperm w) ->
 nl_world_preserved nl(World(wmem w)p(fun _=>None))w ->
 recursive_read_predicates check table nl id args(wmem w)p ->
 length args=read_predicate_arity(table id) /\exists logical_owned,subperm logical_owned p /\
 read_source_meaning(recursive_read_predicates check table nl)nl predicate_zero_valuation args w
 (read_predicate_body(table id))logical_owned.
Proof.
 intros Sound Vars NLlocal Sub NL Model.
 destruct(@recursive_read_predicate_source check table nl id args(wmem w)p Sound Vars Model)as[Arity[q[Included Source]]].
 split; [exact Arity|]. exists q; split; [exact Included|].
 eapply read_source_world_extension; [apply recursive_read_predicates_local,NLlocal| |exact NL|exact Included|exact Source].
 split; [exact Sub|]. split; [intros a Own; reflexivity|intros x a F; discriminate].
Qed.
