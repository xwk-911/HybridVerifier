From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions BoundReadExpressions ReadArguments
 ReadSourceAssertions MixedAssertions AutomaticSeededSource ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations SupportedDeclarationExamples
 ReadDeclarationSyntax CertifiedPredicateEnvironment SourceExamples RefiningLoadExamples ReadSourceWorldExamples.
Import ListNotations.
Example owned_declaration_syntax_accepted :read_declaration_syntaxb(owned_nl_table 0)=true.
Proof. reflexivity. Qed.
Example owned_scoped_verification_runs :verify_scoped_declaration_raw no_solver owned_nl_table read_nl read_nl_demand 0[]=
 (true,owned_nl_verification_log).
Proof. exact(proj1 owned_nl_verification_runs). Qed.
Theorem owned_scoped_verification_certifies :read_predicate_scoped(owned_nl_table 0) /\below 0(read_formula_vars owned_nl_body) /\
 read_predicate_id(owned_nl_table 0)=0 /\declaration_supported no_solver owned_nl_table read_nl read_nl_demand 0.
Proof. eapply verify_scoped_declaration_raw_sound; [exact owned_scoped_verification_runs|exact owned_nl_verification_valid]. Qed.
Definition bad_bound_table id :=ReadPredicateDeclaration id 1(ReadAtom(ReadPure(fun _=>True))[BValue(QBound 1)]).
Definition free_symbol_table id :=ReadPredicateDeclaration id 1(ReadExists(ReadAtom(ReadPure(fun _=>True))[BValue(QFree(Sym 0))])).
Example bad_bound_declaration_rejected :verify_scoped_declaration_raw no_solver bad_bound_table read_nl read_nl_demand 0[]=(false,[]).
Proof. reflexivity. Qed.
Example free_symbol_declaration_rejected :verify_scoped_declaration_raw no_solver free_symbol_table read_nl read_nl_demand 0[]=(false,[]).
Proof. reflexivity. Qed.
Definition binder_example :=ReadPredicateDeclaration 0 1
 (ReadExists(ReadIf(BValue(QBound 0))(ReadAtom(ReadPure(fun _=>True))[BValue(QBound 1)])(ReadAtom ReadEmp[]))).
Example local_binder_extends_scope :read_declaration_syntaxb binder_example=true.
Proof. reflexivity. Qed.
Example local_storage_is_not_a_free_symbol :read_declaration_syntaxb
 (ReadPredicateDeclaration 0 0(ReadAtom(ReadPure(fun _=>True))[BRead(BLocal 3 0)0]))=true.
Proof. reflexivity. Qed.
Lemma owned_nl_original_model pred :read_source_meaning pred read_nl predicate_zero_valuation[1]initialized_unknown_world owned_nl_body(fun a=>a=1).
Proof.
 exists[1]; split; [constructor; [constructor; reflexivity|constructor]|].
 split; [split; [reflexivity|split; [discriminate|exists 7; reflexivity]]|].
 exists[1;7]; split; [repeat constructor|]. split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Theorem owned_decl_has_recursive_model :exists p,subperm p(fun a=>a=1) /\
 recursive_read_predicates no_solver owned_nl_table read_nl 0[1]m_entry p.
Proof.
 destruct(@source_seeded_compilation(recursive_read_predicates no_solver owned_nl_table read_nl)read_nl predicate_zero_valuation no_solver
 owned_predicate_context initialized_unknown_world[Lit 1]owned_nl_body 0(fun a=>a=1)(fun _=>False)
 no_solver_sound(owned_predicate_context_model _ _ _ _)ltac:(intros x F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(repeat constructor)ltac:(constructor)ltac:(repeat constructor; intros resolved E; inversion E; constructor)(owned_nl_original_model _)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)ltac:(intros a H; exact H)ltac:(intros a H F; contradiction))as[p[Body Sub]].
 exists p; split; [exact Sub|]. exact(@owned_nl_verified_fold predicate_zero_valuation initialized_unknown_world 1 p Sub Body).
Qed.
Theorem scoped_declaration_in_larger_environment rho :exists p q,
 subperm p(fun a=>a=1) /\subperm q p /\recursive_read_predicates no_solver owned_nl_table read_nl 0[1]m_entry p /\
 read_source_meaning(recursive_read_predicates no_solver owned_nl_table read_nl)read_nl rho[1]extended_read_world owned_nl_body q.
Proof.
 destruct owned_decl_has_recursive_model as[p[Sub Block]].
 destruct owned_scoped_verification_certifies as[Scope[Vars[Id Certified]]].
 destruct(@certified_recursive_source no_solver owned_nl_table read_nl read_nl_demand 0[1]rho extended_read_world p
 no_solver_sound Vars read_nl_owned_local read_nl_demand_sound Certified ltac:(intros a H; left; apply Sub,H)Block)
 as[Arity[q[Included Source]]].
 exists p,q; repeat split; assumption.
Qed.
