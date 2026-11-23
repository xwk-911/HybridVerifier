From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ReadSourceAssertions
 ReadPredicateDeclarations RecursiveReadPredicates ReadDeclarationSyntax SourceExposureCoverage NLFootprintSupport.
Import ListNotations.
Set Implicit Arguments.
(* A local representation certificate for this declaration's normalized cases,
   argument traces and seed heap. No program runs, function returns, safety or
   soundness conclusion occurs in this VC. The ordinary body check runs first;
   the additional certificate cannot justify its own assumptions. *)
Definition declaration_exposure_goal check table nl id :valuation->world->Prop :=fun _ _=>
 forall args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin.
Definition declaration_exposure_vc check table nl id :=HVC 0(freeze owned_predicate_context)(declaration_exposure_goal check table nl id).
Definition verify_exposed_declaration_raw check table nl demand id log :=
 let '(ok,logs):=verify_scoped_declaration_raw check table nl demand id log in
 (ok,declaration_exposure_vc check table nl id::logs).
Definition verify_exposed_declaration check table nl demand id checker :=
 let '(ok,log):=verify_exposed_declaration_raw check table nl demand id[]in ok&&forallb checker log.
Theorem verify_exposed_declaration_raw_old_check check table nl demand id log final :
 verify_exposed_declaration_raw check table nl demand id log=(true,final) ->
 exists old,verify_scoped_declaration_raw check table nl demand id log=(true,old) /\
 final=declaration_exposure_vc check table nl id::old.
Proof.
 unfold verify_exposed_declaration_raw; destruct(verify_scoped_declaration_raw check table nl demand id log)as[ok old]eqn:Run.
 intro Equal; inversion Equal; subst; exists old; auto.
Qed.
Theorem verify_exposed_declaration_old_accepted check table nl demand id checker :
 verify_exposed_declaration check table nl demand id checker=true ->verify_scoped_declaration check table nl demand id checker=true.
Proof.
 unfold verify_exposed_declaration,verify_exposed_declaration_raw,verify_scoped_declaration.
 destruct(verify_scoped_declaration_raw check table nl demand id[])as[ok old]eqn:Run.
 cbn; repeat rewrite andb_true_iff; tauto.
Qed.
Theorem verify_exposed_declaration_coverage check table nl demand id checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->
 verify_exposed_declaration check table nl demand id checker=true ->
 forall args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin.
Proof.
 intros Checker Accepted.
 unfold verify_exposed_declaration,verify_exposed_declaration_raw in Accepted.
 destruct(verify_scoped_declaration_raw check table nl demand id[])as[ok old]eqn:Run.
 cbn in Accepted; repeat rewrite andb_true_iff in Accepted; destruct Accepted as[Ok[Certificate Rest]].
 pose proof(Checker _ Certificate)as Valid.
 exact(Valid(fun _=>0)(World(fun _=>None)(fun _=>False)(fun _=>None))(owned_predicate_context_model _ _ _ _)).
Qed.
Theorem verify_exposed_declarations_interfaces check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->
 (forall id,verify_exposed_declaration check table nl demand id checker=true) ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) /\
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin).
Proof.
 intros Checker Checked; split.
 - intro id; apply verify_exposed_declaration_old_accepted,Checked.
 - intros id; eapply verify_exposed_declaration_coverage; [exact Checker|apply Checked].
Qed.
