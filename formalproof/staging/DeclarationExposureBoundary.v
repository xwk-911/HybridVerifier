From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 QuantifiedAssertions QuantifiedSupport ProductionBinders BoundReadExpressions ReadArguments MixedAssertions AutomaticSeededSource
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax
 SourceExposureCoverage AutomaticReadSourceCases ReadSourceCases ReadCaseArguments ArgumentCoverage SourceExamples.
Import ListNotations.
Set Implicit Arguments.
Definition unbound_local_declaration_body :=ReadAtom(ReadPure(fun _=>True))[BLocal 3 0].
Definition unbound_local_declaration_table id :=ReadPredicateDeclaration id 0 unbound_local_declaration_body.
Definition unbound_local_declaration_log nl demand :=
 [HVC 0(freeze owned_predicate_context)(declaration_support_goal no_solver unbound_local_declaration_table nl demand 0)].
Theorem old_unbound_local_declaration_runs nl demand :
 verify_scoped_declaration_raw no_solver unbound_local_declaration_table nl demand 0[]=
 (true,unbound_local_declaration_log nl demand).
Proof. reflexivity. Qed.
Theorem old_unbound_local_declaration_log_valid nl demand :
 log_valid(recursive_read_predicates no_solver unbound_local_declaration_table nl)nl(unbound_local_declaration_log nl demand).
Proof.
 constructor; [|constructor]. intros rho w Model args Arity p Sub Body.
 destruct args as[|a args]; [|discriminate].
 vm_compute in Body; tauto.
Qed.
Theorem old_unbound_local_declaration_lacks_coverage pred nl :
 ~source_exposure_coverage pred nl owned_predicate_context[]unbound_local_declaration_body 0.
Proof.
 intro Coverage; cbn in Coverage.
 inversion Coverage as[|c cs[Exposure Locals]Rest]; subst.
 inversion Locals as[|e es First Tail]; subst.
 specialize(First(CAtom(ELocal 3 0))eq_refl); cbn in First; destruct First as[a Impossible]; discriminate.
Qed.
