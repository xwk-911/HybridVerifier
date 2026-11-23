From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 MemoryFrame MixedAssertions ReadSourceAssertions AutomaticSeededSource ReadPredicateDeclarations
 PredicateFormulaContinuity PredicateFormulaLocality.
Import ListNotations.
Set Implicit Arguments.
Definition read_predicate_table :=nat->read_predicate_declaration.
Definition owned_predicate_context :=State(Snapshot true[][][][][])[] .
Definition predicate_zero_valuation :valuation :=fun _=>0.
Definition recursive_body_formula check(table:read_predicate_table)id args :=
 if Nat.eqb(length args)(read_predicate_arity(table id))
 then compile_seeded_source check owned_predicate_context(map Lit args)(read_predicate_body(table id))0
 else HPhi(QAtom(QRelation(fun _=>False)[])).
Definition recursive_predicate_step check table nl(pred:pred_interpretation) :pred_interpretation :=fun id args=>
 owned_formula pred nl predicate_zero_valuation[](recursive_body_formula check table id args).
Fixpoint recursive_predicate_approx check table nl depth :pred_interpretation :=match depth with
 |0=>fun _ _ _ _=>False
 |S depth=>recursive_predicate_step check table nl(recursive_predicate_approx check table nl depth)end.
Definition recursive_read_predicates check table nl :=predicate_union(recursive_predicate_approx check table nl).
Lemma recursive_step_monotone check table nl pred pred' :predicate_inclusion pred pred' ->
 predicate_inclusion(recursive_predicate_step check table nl pred)(recursive_predicate_step check table nl pred').
Proof. intros Incl id args m p Meaning; eapply mixed_predicate_monotone; [exact Incl|exact Meaning]. Qed.
Lemma recursive_approx_successor check table nl n :predicate_inclusion(recursive_predicate_approx check table nl n)(recursive_predicate_approx check table nl(S n)).
Proof. induction n; [intros id args m p F; contradiction|apply recursive_step_monotone,IHn]. Qed.
Lemma recursive_approximants_chain check table nl :predicate_chain(recursive_predicate_approx check table nl).
Proof.
 intros i j Le; induction Le; [intros id args m p H; exact H|].
 intros id args memory owned H; apply recursive_approx_successor,IHLe,H.
Qed.
Lemma recursive_approx_included check table nl n :predicate_inclusion(recursive_predicate_approx check table nl n)(recursive_read_predicates check table nl).
Proof. intros id args m p H; exists n; exact H. Qed.
Theorem recursive_read_predicate_unfold check table nl id args m p :
 recursive_read_predicates check table nl id args m p <->
 recursive_predicate_step check table nl(recursive_read_predicates check table nl)id args m p.
Proof.
 split.
 - intros[n H]; destruct n; [contradiction|].
   eapply recursive_step_monotone; [apply recursive_approx_included|exact H].
 - intro H; destruct(@mixed_predicate_finite(recursive_body_formula check table id args)
   (recursive_predicate_approx check table nl)nl predicate_zero_valuation[](World m p(fun _=>None))p
   (recursive_approximants_chain check table nl)H)as[n Hn].
   exists(S n); exact Hn.
Qed.
Theorem recursive_read_predicate_least check table nl pred :
 predicate_inclusion(recursive_predicate_step check table nl pred)pred ->predicate_inclusion(recursive_read_predicates check table nl)pred.
Proof.
 intros Closed id args m p[n H]; revert id args m p H; induction n; intros id args m p H; [contradiction|].
 apply Closed; eapply recursive_step_monotone; [intros fn values memory owned Body; apply IHn,Body|exact H].
Qed.
Theorem recursive_approximants_local check table nl :nl_footprint_local nl ->forall n,predicates_local(recursive_predicate_approx check table nl n).
Proof.
 intros NL n; induction n; intros id args.
 - intros m m' p Agree F; contradiction.
 - apply owned_formula_local; assumption.
Qed.
Theorem recursive_read_predicates_local check table nl :nl_footprint_local nl ->predicates_local(recursive_read_predicates check table nl).
Proof.
 intros NL id args m m' p Agree[n Meaning]; exists n.
 apply(@recursive_approximants_local check table nl NL n id args m m' p Agree); exact Meaning.
Qed.
Lemma literal_arguments_bounded args :below 0(terms_vars(map Lit args)).
Proof. induction args; cbn; [intros x F; contradiction|exact IHargs]. Qed.
Lemma literal_arguments_values rho args :map(denote rho)(map Lit args)=args.
Proof. induction args; cbn; congruence. Qed.
Lemma owned_predicate_context_model pred nl rho w :models pred nl rho owned_predicate_context w.
Proof.
 split; [exists(fun _=>False); split; intros a F; contradiction|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem recursive_read_predicate_source check table nl id args m p :
 symcheck_sound check ->below 0(read_formula_vars(read_predicate_body(table id))) ->
 recursive_read_predicates check table nl id args m p ->
 length args=read_predicate_arity(table id) /\exists logical_owned,subperm logical_owned p /\
 read_source_meaning(recursive_read_predicates check table nl)nl predicate_zero_valuation args
 (World m p(fun _=>None))(read_predicate_body(table id))logical_owned.
Proof.
 intros Sound Vars Meaning; apply recursive_read_predicate_unfold in Meaning.
 unfold recursive_predicate_step,owned_formula,recursive_body_formula in Meaning.
 destruct(Nat.eqb(length args)(read_predicate_arity(table id)))eqn:Arity; [apply Nat.eqb_eq in Arity|destruct Meaning as[F Empty]; contradiction].
 split; [exact Arity|].
 destruct(@compiled_seeded_source_reflection(recursive_read_predicates check table nl)nl predicate_zero_valuation check owned_predicate_context
 (World m p(fun _=>None))(map Lit args)(read_predicate_body(table id))0 p Sound(owned_predicate_context_model _ _ _ _)
 ltac:(intros x F; contradiction)(literal_arguments_bounded args)Vars Meaning ltac:(intros a H; exact H))
 as(logical_owned & transferred & retained & Source & Included & Private & Apart & Join & Sub & Keep).
 exists logical_owned; split; [exact Sub|]. rewrite literal_arguments_values in Source; exact Source.
Qed.
