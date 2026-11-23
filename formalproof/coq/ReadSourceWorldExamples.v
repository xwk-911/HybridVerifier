From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions MemoryFrame
 PredicateFormulaLocality RecursiveReadPredicates ReadPredicateDeclarations ReadPredicateExamples
 RecursiveReadPredicateExamples ReadSourceWorldExtension SourceExamples RefiningLoadExamples.
Import ListNotations.
Lemma read_nl_world_extension w w' :read_world_extension w w' ->nl_world_preserved read_nl w w'.
Proof.
 intros[Sub[Mem Loc]]id args; unfold read_nl; destruct args as[|a[|extra rest]]; try tauto.
 intros[Own[Nonzero[v Cell]]]; split; [apply Sub,Own|]. split; [exact Nonzero|]. exists v; rewrite <-Mem; assumption.
Qed.
Lemma read_nl_owned_local :nl_footprint_local read_nl.
Proof.
 intros m m' p locals Mem; apply read_nl_world_extension.
 split; [intros a Own; exact Own|]. split; [exact Mem|intros x a H; exact H].
Qed.
Definition extended_read_world :=World m_entry(fun a=>a=1 \/a=2)(fun _=>Some 2).
Theorem implicit_read_predicate_in_ambient_world :exists q,subperm q(fun a=>a=1) /\
 read_source_meaning example_recursive_pred no_description predicate_zero_valuation[]extended_read_world borrowed_read_body q.
Proof.
 destruct(@recursive_read_predicate_ambient no_solver example_recursive_table no_description 1[]extended_read_world(fun a=>a=1)
 no_solver_sound ltac:(intros x F; cbn in F; contradiction)empty_nl_footprint_local
 ltac:(intros a H; left; exact H)ltac:(intros id args F; contradiction)implicit_read_predicate_owns_cell)as[Arity Body].
 exact Body.
Qed.
Definition empty_permission_nl :nl_interpretation :=fun _ _ w=>empty(wperm w).
Lemma empty_permission_nl_local :nl_footprint_local empty_permission_nl.
Proof. intros m m' p locals Mem id args H; exact H. Qed.
Definition empty_owned_world :=World m_entry(fun _=>False)(fun _=>None).
Lemma empty_world_extends :read_world_extension empty_owned_world extended_read_world.
Proof. split; [intros a F; contradiction|]. split; [intros a F; contradiction|intros x a F; discriminate]. Qed.
Theorem local_nl_need_not_survive_permission_extension :
 nl_footprint_local empty_permission_nl /\read_world_extension empty_owned_world extended_read_world /\
 ~nl_world_preserved empty_permission_nl empty_owned_world extended_read_world.
Proof.
 split; [apply empty_permission_nl_local|]. split; [apply empty_world_extends|].
 intro Preserved; assert(empty_permission_nl 0[]empty_owned_world)as H by(intros a F; contradiction).
 pose proof(Preserved 0[]H)as Bad; apply(Bad 1); left; reflexivity.
Qed.
Definition empty_permission_source :=ReadNL 0[](ReadAtom ReadEmp[]).
Theorem source_extension_requires_nl_preservation :
 read_source_meaning no_pred empty_permission_nl predicate_zero_valuation[]empty_owned_world empty_permission_source(fun _=>False) /\
 ~read_source_meaning no_pred empty_permission_nl predicate_zero_valuation[]extended_read_world empty_permission_source(fun _=>False).
Proof.
 split.
 - exists[]; split; [constructor|]. split; [intros a F; contradiction|].
   exists[]; split; [constructor|]. split; [reflexivity|intros a F; contradiction].
 - intros[vs[Eval[NL Body]]]; apply(NL 1); left; reflexivity.
Qed.

From HybridQCP Require Import Control BranchCPS PredicateConsume MixedAssertions MixedProduction RecursiveReadPredicateCPS.
Definition body_pass :continuation :=fun _ log=>(true,log).
Definition implicit_body_production :=produce_recursive_body no_solver example_recursive_table no_description
 owned_predicate_context 1[]0[](fun _=>body_pass).
Example implicit_body_production_success :implicit_body_production=(true,[]).
Proof. reflexivity. Qed.
Theorem implicit_body_production_model :exists rho' next out pout ll lf,
 agrees_below 0 predicate_zero_valuation rho' /\0<=next /\bounded_state next out /\
 models example_recursive_pred no_description rho' out initialized_unknown_world /\heap_wf(freeze out) /\
 heap_meaning example_recursive_pred rho'(h(freeze out))m_entry pout /\joins(fun _=>False)(fun a=>a=1)pout /\
 body_pass out ll=(true,lf) /\log_valid example_recursive_pred no_description ll /\log_valid example_recursive_pred no_description lf.
Proof.
 eapply(@produce_recursive_body_sound no_solver example_recursive_table no_description predicate_zero_valuation
 owned_predicate_context initialized_unknown_world 1[]0(fun _=>False)(fun a=>a=1)[](fun _=>body_pass)[]).
 - apply no_solver_sound.
 - apply empty_nl_footprint_local.
 - apply owned_predicate_context_model.
 - split; constructor.
 - intros x F; contradiction.
 - intros a F; contradiction.
 - intros a F; contradiction.
 - exact implicit_read_predicate_owns_cell.
 - intros a Own; exact Own.
 - intros a Own F; contradiction.
 - intros id args F; contradiction.
 - intros next s log vc Member; exact Member.
 - exact implicit_body_production_success.
 - constructor.
Qed.
Theorem implicit_body_folds_with_read_ownership :example_recursive_pred 1[]m_entry(fun a=>a=1).
Proof.
 eapply(@recursive_body_from_world no_solver example_recursive_table no_description 1[]predicate_zero_valuation
 initialized_unknown_world(fun a=>a=1)); [apply empty_nl_footprint_local|intros id args F; contradiction|].
 apply borrowed_owned_formula.
Qed.
