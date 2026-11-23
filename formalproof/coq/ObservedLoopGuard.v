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
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound ObservedReadPartition ObservedSourceProduction.
Definition observed_produce_guarded fuel canonical check table nl tags s invariant guard n log Q :=
 produce_observed_source fuel canonical check table nl tags s[]invariant n 0 log(fun out_tags next out ll=>
 ceval Producing check out guard next ll(fun answer=>
 Q out_tags(next_symbol answer)(assume(output_state answer)(truthy(output_value answer)))(output_log answer))).
Lemma observed_produce_guarded_keeps fuel canonical check table nl tags s invariant guard n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(observed_produce_guarded fuel canonical check table nl tags s invariant guard n log Q)).
Proof.
 intros Keep; apply produce_observed_source_keeps; intros out_tags next out ll v H.
 apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H].
Qed.
Theorem observed_produce_guarded_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho tags s w invariant guard value n remaining borrowed logical log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags remaining borrowed ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 cevaluates rho w guard value ->value<>0 ->(forall tags next,preserves_log(Q tags next)) ->
 observed_produce_guarded fuel canonical check table nl tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out out_tags observed ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\tagged_access_model(recursive_read_predicates canonical table nl)rho' w out_tags(union_perm logical remaining)observed /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Declarations Coverage rho tags s w invariant guard value n remaining borrowed logical log Q final
 Model Wf Bs Bi Bg Shape Access Inv Subc D Eval Nonzero Keep Run Valid.
 set(Tail:=fun out_tags next out ll=>ceval Producing check out guard next ll(fun answer=>
 Q out_tags(next_symbol answer)(assume(output_state answer)(truthy(output_value answer)))(output_log answer))).
 assert(forall out_tags next,preserves_log(Tail out_tags next))as KT.
 { intros out_tags next out ll v H; apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H]. }
 destruct(@produce_observed_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho s w tags[]invariant n logical remaining borrowed 0 log Tail final Model Wf Bs ltac:(intros x F; contradiction)Bi Inv Shape Access Subc D KT Run Valid)
 as(reads & rho1 & n1 & s1 & ltags & l1 & f1 & Trace & A1 & Le1 & B1 & M1 & W1 & Sh1 & Ac1 & Tb1 & Next & Vl1 & Vf1).
 assert(cevaluates rho1 w guard value)as Eval1.
 { eapply cevaluates_agree; [exact(bounded_agreement Bg A1)|exact Eval]. }
 set(K:=fun answer=>Q ltags(next_symbol answer)(assume(output_state answer)(truthy(output_value answer)))(output_log answer)).
 assert(kont_keeps_log K)as KK by(intros answer vc H; apply Keep,H).
 destruct(@ceval_sound_same_heap_wf guard(recursive_read_predicates canonical table nl)nl rho1 Producing check s1 w n1 l1 K f1
 Sound M1 W1 B1(@below_mono n n1 _ Le1 Bg)ltac:(intros _; exists value; exact Eval1)KK Next Vf1)
 as(rho2 & out & lf & A2 & Le2 & Bo & Bt & Mo & Wo & Guard & End & Vf & HeapGuard).
 assert(denote rho2(output_value out)=value)as Value by(eapply cevaluates_deterministic; eauto).
 assert(models(recursive_read_predicates canonical table nl)nl rho2(assume(output_state out)(truthy(output_value out)))w)as Ma.
 { apply assume_models; split; [exact Mo|]; cbn; rewrite Value; exact Nonzero. }
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho2 w ltags
 (union_perm logical remaining)(observed_read_permission borrowed(union_perm logical(union_perm remaining borrowed))reads))as Ac2
 by(eapply tagged_access_agrees; [exact Tb1|exact A2|exact Ac1]).
 exists rho2,(next_symbol out),(assume(output_state out)(truthy(output_value out))),ltags,
 (observed_read_permission borrowed(union_perm logical(union_perm remaining borrowed))reads),(output_log out),lf.
 split; [intros x H; rewrite A2; [apply A1,H|lia]|]; split; [lia|]; split.
 - apply assume_bounded; [exact Bo|apply truthy_bounded,Bt].
 - split; [exact Ma|]; split; [exact Wo|]; split; [cbn; congruence|]; split; [exact Ac2|]; split; [exact End|]; split; [|exact Vf].
   eapply valid_sublog; [|exact Vf]; intros vc H; pose proof(KK out vc H)as Kept; rewrite End in Kept; exact Kept.
Qed.
