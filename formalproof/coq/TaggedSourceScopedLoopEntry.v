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
From HybridQCP Require Import TaggedSourceLoopEntry TaggedSourceTree TaggedSourceTreeAnalysis TaggedSourceTreeFootprints TaggedSourceArgumentScope TaggedSourceProtectionAgreement EffectAnalysis.
From HybridQCP Require Import TaggedSourcePartitionScope TaggedSourceScopedContinuation.
Theorem tagged_consume_loop_entry_scoped fuel canonical check table nl demand checker specs scope_check source scope_env body :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w invariant guard n cert keep select log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n(tagged_tree_vars specs body) ->
 (forall private,heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates canonical table nl)nl specs rho scope_env body(h(freeze(selected_private_context select s)))(wmem w)private) ->
 (forall next,preserves_log(Q next)) ->
 tagged_consume_loop_entry fuel canonical check table nl cert keep select s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (exists value,cevaluates rho w guard value) /\exists logical private reads,
 subperm logical(wperm w) /\source_value_trace(recursive_read_predicates canonical table nl)nl rho[]w invariant logical reads /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical /\
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private /\
 disjoint logical private /\resuming_scoped_tagged_source_transfer(recursive_read_predicates canonical table nl)nl specs(select_havoc scope_check source(tagged_tree_write_hints body))scope_env body rho w n logical private reads Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage rho s w invariant guard n cert keep select log Q final
 Policy Model Wf Bs Bi Bg BodyVars PrivateScope Keep Run Valid.
 set(K:=fun answer=>consume_partitioned_tagged_source fuel canonical check table nl cert keep select(checks_only s(output_state answer))[]invariant(next_symbol answer)0
 (output_log answer)(fun out ll=>Q(tagged_continuation_bound(next_symbol answer)out)out ll)).
 assert(kont_keeps_log K)as KK.
 { intros answer v H; apply consume_partitioned_tagged_source_keeps; [intros out ll; apply Keep|exact H]. }
 destruct(@ceval_sound_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
 Solver Model Wf Bs Bg ltac:(discriminate)KK Run Valid)
 as(rho1 & answer & done & A1 & Le1 & Ba & Bt & Ma & Wa & Eval & Next & Vdone).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(checks_only s(output_state answer))w)as Original.
 { apply(@snapshot_agree(recursive_read_predicates canonical table nl)nl rho rho1(freeze s)w(bounded_agreement Bs A1)); exact Model. }
 assert(forall private,heap_meaning(recursive_read_predicates canonical table nl)rho1(h(freeze(selected_private_context select s)))(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates canonical table nl)nl specs rho1 scope_env body(h(freeze(selected_private_context select s)))(wmem w)private)as Scope1.
 { intros p Heap; eapply tagged_scoped_heap_valuation.
   - exact(bounded_agreement(bound_h(selected_private_context_bounded select Bs))A1).
   - intros q Calls a Own; eapply tagged_tree_call_protection_agree; [exact(bounded_agreement BodyVars A1)|apply Calls,Own].
   - apply PrivateScope. apply(@heap_agree(recursive_read_predicates canonical table nl)rho rho1(h(freeze(selected_private_context select s)))
       (bounded_agreement(bound_h(selected_private_context_bounded select Bs))A1)); exact Heap. }
 destruct(@consume_partitioned_tagged_source_scoped fuel canonical check table nl demand checker specs scope_check source scope_env body Checker Canonical Solver Local Demand Declarations Coverage
 rho1(checks_only s(output_state answer))w[]invariant(next_symbol answer)cert keep select 0(output_log answer)
 (fun out ll=>Q(tagged_continuation_bound(next_symbol answer)out)out ll)done Policy Original Wf
 (@below_mono n(next_symbol answer)_ Le1 Bs)ltac:(intros x F; contradiction)(@below_mono n(next_symbol answer)_ Le1 Bi)
 (@below_mono n(next_symbol answer)_ Le1 BodyVars)Scope1 ltac:(intros out ll; apply Keep)Next Vdone)
 as(owned & logical & private & reads & Formula & Sub & Trace & Meaning & Private & Apart & Transfer).
 pose proof(@scoped_tagged_source_transfer_resumes(recursive_read_predicates canonical table nl)nl specs(select_havoc scope_check source(tagged_tree_write_hints body))scope_env body rho1 w(next_symbol answer)logical private reads Q Transfer)
 as(rho2 & next & out & ll & lf & A2 & Le2 & Bound & SubTarget & Out & Wout & Cache & Hprivate & Retained & End & VL & VF & OutScope).
 split; [exists(denote rho1(output_value answer)); exact Eval|].
 exists logical,private,reads; split; [intros x Own; apply SubTarget; right; exact Own|]; split.
 - eapply source_value_trace_agree; [intros x H; apply A1,Bi,H|exact Trace].
 - split.
   + apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)nl rho rho1[]w logical(bounded_agreement Bi A1)); exact Meaning.
   + split.
     * apply(@heap_agree(recursive_read_predicates canonical table nl)rho rho1(h(freeze(selected_private_context select s)))
       (bounded_agreement(bound_h(selected_private_context_bounded select Bs))A1)); exact Private.
     * split; [exact Apart|]. exists rho2,next,out,ll,lf.
       split; [intros x H; rewrite(A2 x ltac:(lia)); apply A1,H|]; split; [lia|]; split; [exact Bound|]; split; [exact SubTarget|];
       split; [exact Out|]; split; [exact Wout|]; split; [exact Cache|]; split; [exact Hprivate|]; split; [exact Retained|];
       split; [exact End|]; split; [exact VL|]; split; assumption.
Qed.
