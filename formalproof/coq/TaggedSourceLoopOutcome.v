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

From HybridQCP Require Import LoopBodyInterface DeclarationCPS RecursiveLoopPrefixes.
From HybridQCP Require Import TaggedSourceLoopGuard.
From HybridQCP Require Import FiniteExecution.
From HybridQCP Require Import TaggedSourceLoopBody.
From HybridQCP Require Import TaggedSourceLoopPrefixes LoopControl Havoc.
From HybridQCP Require Import TaggedSourceLoopEntry.
From HybridQCP Require Import HavocExit.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceLoopExit.
Import ListNotations.
Set Implicit Arguments.
Definition exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q :=
 tagged_loop_entry_attempts fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log
 (fun next out ll=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out invariant guard next ll Q).
Definition tagged_exit_resource_scope pred nl rho0 rho1 check selected residual invariant after :=
 forall logical,subperm logical(wperm after) ->read_source_meaning pred nl rho0[]after invariant logical ->
 exists private,models pred nl rho1(havoc_exit_base check selected residual)after /\
 havoc_heap_meaning selected pred rho1(h(freeze residual))(wmem after)private /\
 subperm private(wperm after) /\disjoint logical private.
Lemma exec_tagged_loop_with_keeps fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q :
 body_keeps_log run ->(forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q)).
Proof.
 intros Body Keep; apply tagged_loop_entry_attempts_keeps; [exact Body|].
 intros next out ll v H; apply tagged_reconstruct_loop_exit_keeps; assumption.
Qed.
Theorem tagged_loop_with_outcome fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho cert kb kc selected select loc run vars safe runs s w invariant guard n log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run vars safe runs ->body_agrees vars safe runs ->
 (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n vars ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 (forall count reached,body_prefix runs rho guard w count reached ->
 seed_realizes(recursive_read_predicates canonical table nl)nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix runs rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached) /\
 exists rho1 next consumed residual,
 agrees_below n rho rho1 /\n<=next /\subperm consumed(wperm w) /\
 symbolic_models(recursive_read_predicates canonical table nl)rho1(freeze residual)(transfer w consumed) /\
 heap_wf(freeze residual) /\bounded_state next residual /\hopt(freeze residual)=[] /\
 forall count after,body_prefix runs rho guard w count after ->cevaluates rho after guard 0 ->
 tagged_exit_resource_scope(recursive_read_predicates canonical table nl)nl rho rho1 check selected residual invariant after ->
 program_post(recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage rho cert kb kc selected select loc run vars safe runs s w invariant guard n log Q final
 Policy Keep Body Agree Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Seeds Run Valid.
 assert(forall next,preserves_log(fun out ll=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out invariant guard next ll Q))as ExitKeep.
 { intros next out ll v H; apply tagged_reconstruct_loop_exit_keeps; assumption. }
 pose proof(@tagged_source_prefixes_with fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho cert kb kc selected select loc run vars safe runs s w invariant guard n log _ final Policy Keep Body Agree Finite Model Wf Bound Fin
 Bvars Bi Bg ExitKeep Seeds Run Valid)as Prefixes.
 split; [exact Prefixes|].
 unfold exec_tagged_loop_with,tagged_loop_entry_attempts in Run; destruct(loop_seed kb selected s n)as[seed ns].
 destruct(@loop_checks_sound(recursive_read_predicates canonical table nl)nl rho s w loc guard
 (fun ll=>tagged_check_framed_with fuel canonical check table nl cert kc run seed invariant guard ns ll)
 (fun ll=>tagged_consume_loop_entry fuel canonical check table nl cert kc select s invariant guard n ll
 (fun next out logs=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out invariant guard next logs Q))log final
 Model ltac:(intros ll v H; apply tagged_consume_loop_entry_keeps; assumption)Run Valid)
 as(rb & lb & la & Checked & After & Vb & Va & Recovery & Static).
 destruct(@tagged_consume_loop_entry_sound fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho s w invariant guard n cert kc select lb _ la Policy Model Wf Bound Bi Bg ExitKeep After Va)
 as[Guard[logical[private[reads[SubLogical[Trace[Inv[Heap[Apart Transfer]]]]]]]]].
 destruct Transfer as(rho1 & next & residual & ll & lf & A & Le & B & Sub & M & W & Cache & Private & Retained & Exit & VL & VF).
 exists rho1,next,(read_logical_permission logical(union_perm logical private)reads),residual.
 split; [exact A|]; split; [exact Le|]; split; [exact Sub|]; split; [exact M|]; split; [exact W|]; split; [exact B|]; split; [exact Cache|].
 intros count after Prefix FalseGuard Scope.
 destruct(proj1(Prefixes count after Prefix))as[FinAfter[GuardAfter[pc[Subc InvAfter]]]].
 destruct(Scope pc Subc InvAfter)as[po[Base[Shape[Subo D]]]].
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]after invariant pc)as Inv1.
 { apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)nl rho1 rho[]after pc).
 - intros x H; apply A,Bi,H.
 - exact InvAfter. }
 assert(cevaluates rho1 after guard 0)as Guard1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg A)|exact FalseGuard]).
 apply(@program_post_weaken(recursive_read_predicates canonical table nl)nl rho rho1 n next after Q A Le).
 eapply tagged_reconstruct_loop_exit_sound; try eassumption;
 [exact(@below_mono n next _ Le Bi)|exact(@below_mono n next _ Le Bg)].
Qed.
