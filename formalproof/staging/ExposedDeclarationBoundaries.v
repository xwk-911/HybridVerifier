From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ReadSourceAssertions
 ReadPredicateDeclarations RecursiveReadPredicates ReadDeclarationSyntax SourceExposureCoverage NLFootprintSupport
 SourceExamples ArgumentReadFootprint ExposedSeededFootprint ReadCaseArguments ReadSourceCases ReadSeedParameters.
From HybridQCPWork Require Import DeclarationExposureBoundary ExposedPredicateDeclarationCheck.
Import ListNotations.
Set Implicit Arguments.
Theorem unbound_local_exposed_declaration_rejected nl demand checker :
 checker_sound(recursive_read_predicates no_solver unbound_local_declaration_table nl)nl checker ->
 verify_exposed_declaration no_solver unbound_local_declaration_table nl demand 0 checker=false.
Proof.
 intro Checker; destruct(verify_exposed_declaration no_solver unbound_local_declaration_table nl demand 0 checker)eqn:Checked; [|reflexivity].
 exfalso; apply(@old_unbound_local_declaration_lacks_coverage(recursive_read_predicates no_solver unbound_local_declaration_table nl)nl).
 eapply(@verify_exposed_declaration_coverage no_solver unbound_local_declaration_table nl demand 0 checker Checker Checked[]0);
 [reflexivity|intros x H; contradiction].
Qed.
Theorem opaque_atom_exposure_has_no_storage_or_precision_requirement pred nl id origin :
 source_exposure_coverage pred nl owned_predicate_context[](ReadAtom(ReadPredicate id)[])origin.
Proof.
 cbn; constructor; [split|constructor].
 - intros rho w logical private values reads Bound Trace Meaning Frame.
   inversion Trace; subst. unfold seeded_case_trace_exposed; cbn.
   intros a Empty; contradiction.
 - constructor.
Qed.
Definition opaque_atom_declaration_table id :=ReadPredicateDeclaration id 0(ReadAtom(ReadPredicate id)[]).
Theorem opaque_declaration_exposure_goal_valid check nl id :
 vc_valid(recursive_read_predicates check opaque_atom_declaration_table nl)nl
 (declaration_exposure_vc check opaque_atom_declaration_table nl id).
Proof.
 intros rho w Model args origin Arity Bound; destruct args; [|discriminate].
 apply opaque_atom_exposure_has_no_storage_or_precision_requirement.
Qed.
