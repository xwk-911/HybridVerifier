From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
From HybridQCP Require Import LoopBackedge WellFormedCPS PartitionedSourceProgram.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes
 SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import BorrowedCallPartition BorrowedCallResume BorrowedSourceExit BorrowedLoopCutpoints.

(* Guard checks use the original resource context. The supported invariant
   ownership VC is frozen BEFORE source consumption and heap restoration. *)
Definition borrowed_consume_loop_entry demand fuel canonical check table nl cert keep select tags s invariant guard n log Q :=
 ceval Executing check s guard n log(fun answer=>
 let context:=checks_only s(output_state answer)in
 let '(_,logs):=addcheck context 0(borrowed_exit_goal(recursive_read_predicates canonical table nl)nl demand tags[]invariant)(output_log answer)in
 resume_owned_call_pre fuel canonical check table nl cert keep select tags context[]invariant(next_symbol answer)0 logs Q).
Lemma borrowed_consume_loop_entry_keeps demand fuel canonical check table nl cert keep select tags s invariant guard n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(borrowed_consume_loop_entry demand fuel canonical check table nl cert keep select tags s invariant guard n log Q)).
Proof.
 intros Keep; apply ceval_keeps_log; intros answer v H; apply resume_owned_call_pre_keeps; [exact Keep|right; exact H].
Qed.

Theorem borrowed_consume_loop_entry_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho tags s w invariant guard n cert keep select owned borrowed log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->map snd tags=h(freeze s) ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 borrowed_consume_loop_entry demand fuel canonical check table nl cert keep select tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w borrowed /\
 exists logical remaining reads rho' next out ll lf,
 subperm logical owned /\subperm remaining owned /\disjoint logical(union_perm remaining borrowed) /\
 source_value_trace(recursive_read_predicates canonical table nl)nl rho[]w invariant logical reads /\
 agrees_below n rho rho' /\n<=next /\bounded_state next out /\heap_wf(freeze out) /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\
 map snd(retained_call_tags select tags)=h(freeze out) /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho' w(retained_call_tags select tags)remaining borrowed /\
 Q(retained_call_tags select tags)next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho tags s w invariant guard n cert keep select owned borrowed log Q final
 Policy Model Wf Bound Bi Bg Shape Access Keep Run Valid.
 set(K:=fun answer=>let context:=checks_only s(output_state answer)in
 let '(_,logs):=addcheck context 0(borrowed_exit_goal(recursive_read_predicates canonical table nl)nl demand tags[]invariant)(output_log answer)in
 resume_owned_call_pre fuel canonical check table nl cert keep select tags context[]invariant(next_symbol answer)0 logs Q)in *.
 assert(kont_keeps_log K)as KK.
 { intros answer v H; unfold K; cbn[addcheck]; apply resume_owned_call_pre_keeps; [exact Keep|right; exact H]. }
 destruct(@ceval_sound_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
 Sound Model Wf Bound Bg ltac:(discriminate)KK Run Valid)
 as(rho1 & answer & done & A1 & Le1 & B1 & ValueBound & M1 & W1 & Eval & Next & Vf1).
 set(context:=checks_only s(output_state answer))in *.
 assert(models(recursive_read_predicates canonical table nl)nl rho1 context w)as Original.
 { apply(@snapshot_agree _ _ rho rho1(freeze s)w(bounded_agreement Bound A1)),Model. }
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed)as Access1.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact A1|exact Access]. }
 set(vc:=HVC 0(freeze context)(borrowed_exit_goal(recursive_read_predicates canonical table nl)nl demand tags[]invariant)).
 change(resume_owned_call_pre fuel canonical check table nl cert keep select tags context[]invariant(next_symbol answer)0
 (vc::output_log answer)Q=(true,done))in Next.
 assert(vc_valid(recursive_read_predicates canonical table nl)nl vc)as Vc.
 { pose proof(@resume_owned_call_pre_keeps fuel canonical check table nl cert keep select tags context[]invariant(next_symbol answer)0
 (vc::output_log answer)Q Keep vc(or_introl eq_refl))as Kept.
   rewrite Next in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Vf1; [exact Vf1|exact Kept]. }
 destruct(Vc rho1 w Original)as[support[Supported Inside]].
 assert(subperm support owned)as SupportOwned by(apply Inside; exact(proj1 Access1)).
 split.
 - split; [exists(denote rho1(output_value answer)); exact Eval|].
   exists support; split.
   + intros a H; apply(proj2(proj2(proj2 Access))); left; apply SupportOwned,H.
   + split; [intros a H B; apply(proj1(proj2(proj2 Access))a); [apply SupportOwned,H|exact B]|].
     apply(@read_source_agree invariant _ _ rho rho1[]w support(bounded_agreement Bi A1)); exact Supported.
 - destruct(@resume_owned_call_pre_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1 context w tags owned borrowed[]invariant(next_symbol answer)cert keep select 0(vc::output_log answer)Q done
 Policy Original Wf(@below_mono n _ _ Le1 Bound)ltac:(intros x F; contradiction)(@below_mono n _ _ Le1 Bi)
 Shape Access1 Keep Next Vf1)
 as(logical & remaining & reads & rho2 & next & out & ll & lf & Included & Remaining & Apart & Trace & A2 & Le2 & B2 & W2 & Shape2 & After & End & Vl & Vf).
 assert(protected_call_effect w(union_perm remaining borrowed)w)as Identity.
 { constructor; [intros a H; reflexivity| |reflexivity].
   intros a[Own|Read]; apply(proj2(proj2(proj2 Access))); [left; apply Remaining,Own|right; exact Read]. }
 destruct(After w Identity)as[M2 Access2].
 exists logical,remaining,reads,rho2,next,out,ll,lf.
 split; [exact Included|]. split; [exact Remaining|]. split; [exact Apart|]. split.
 + eapply source_value_trace_agree; [intros x H; apply A1,Bi,H|exact Trace].
 + split; [intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt)|]. split; [lia|].
   split; [exact B2|]. split; [exact W2|]. split; [exact M2|]. split; [exact Shape2|]. split; [exact Access2|].
   split; [exact End|]. split; assumption.
Qed.
