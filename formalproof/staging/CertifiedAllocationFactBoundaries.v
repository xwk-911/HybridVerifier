From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions AllocationFacts BorrowedAccessWrite HybridCallBoundary
 SupportedObservedFreshCall OpenProcedureSignatures SourceFunctionDispatch.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CheckedAllocationEvidenceCall OpenPrimitiveAllocationEvidence.
Import ListNotations.
Set Implicit Arguments.
Definition certified_ten_post :=ReadAtom(ReadPure(fun values=>values=[10]))[BValue(QBound 0)].
Theorem post_certificate_known_and_unknown_regions pred nl original retained result rho before :
 observed_post_facts_goal pred nl original retained[result]certified_ten_post
 (allocation_facts result 2[AllocationRegion(Lit 2)(Some 3);AllocationRegion(Lit 7)None])rho before.
Proof.
 intros owned seen remaining after returned Original Retained Effect[values[Arguments[Pure Empty]]]Sub Separate.
 subst values; inversion Arguments as[|e v es vs First Tail]; subst.
 assert(denote rho result=10)as Value by(inversion First; subst; cbn in *; congruence).
 constructor; [cbn; rewrite Value; lia|].
 constructor; [cbn; rewrite Value; right; right; lia|].
 constructor; [cbn; rewrite Value; lia|constructor].
Qed.
Lemma empty_access_for_fact_certificate pred rho before :
 tagged_access_model pred rho before[](fun _=>False)(fun _=>False).
Proof.
 unfold tagged_access_model; cbn; split; [intros a H; exact H|].
 split; [intros a H; exact H|]. split; [intros a H; contradiction|].
 intros a[H|H]; contradiction.
Qed.
Lemma empty_frame_for_fact_certificate before :
 protected_call_effect before(fun a=>False \/False)before.
Proof. constructor; [intros a H; reflexivity|intros a[H|H]; contradiction|reflexivity]. Qed.
Theorem nullable_return_does_not_certify_nonnull pred nl rho before :
 ~observed_post_facts_goal pred nl[][][Lit 0](ReadAtom ReadEmp[])(allocation_facts(Lit 0)1[])rho before.
Proof.
 intro Certificate.
 assert(read_source_meaning pred nl rho[0]before(ReadAtom ReadEmp[])(fun _=>False))as Post.
 { exists[]; split; [constructor|split; [reflexivity|intros a H; exact H]]. }
 pose proof(Certificate(fun _=>False)(fun _=>False)(fun _=>False)before(fun _=>False)
 (empty_access_for_fact_certificate pred rho before)(empty_access_for_fact_certificate pred rho before)
 (empty_frame_for_fact_certificate before)Post ltac:(intros a H; contradiction)ltac:(intros a H; contradiction))as Facts.
 inversion Facts as[|P ps Nonzero Tail]; cbn in Nonzero; contradiction.
Qed.
Theorem aliased_return_does_not_certify_separation pred nl rho before :
 ~observed_post_facts_goal pred nl[][][Lit 2](ReadAtom ReadEmp[])
 (allocation_facts(Lit 2)1[AllocationRegion(Lit 2)None])rho before.
Proof.
 intro Certificate.
 assert(read_source_meaning pred nl rho[2]before(ReadAtom ReadEmp[])(fun _=>False))as Post.
 { exists[]; split; [constructor|split; [reflexivity|intros a H; exact H]]. }
 pose proof(Certificate(fun _=>False)(fun _=>False)(fun _=>False)before(fun _=>False)
 (empty_access_for_fact_certificate pred rho before)(empty_access_for_fact_certificate pred rho before)
 (empty_frame_for_fact_certificate before)Post ltac:(intros a H; contradiction)ltac:(intros a H; contradiction))as Facts.
 inversion Facts as[|P ps Nonzero Tail]; subst.
 inversion Tail as[|P' ps' Apart Rest]; cbn in Apart; contradiction.
Qed.
Theorem internal_classified_allocator_remains_checked functions flags (allocation:nat->option(list nat)) fn f types :
 functions fn=Some f ->allocation fn=Some types ->
 (allocation fn=Some types /\foreign_allocator_enabled functions flags fn=false).
Proof. intros Found Classified; split; [exact Classified|eapply internal_allocator_uses_certificate; exact Found]. Qed.
