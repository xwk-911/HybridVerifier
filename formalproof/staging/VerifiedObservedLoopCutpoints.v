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

From HybridQCP Require Import BorrowedLoopCutpoints ObservedReadPartition ObservedProgramFrameSound.
From HybridQCP Require Import ObservedLoopGuard ObservedLoopBody.
From HybridQCP Require Import ObservedLoopCutpoints.
From HybridQCPWork Require Import VerifiedObservedLoopBody.
Section Checkpoints.
Variable fuel:nat.
Variable canonical check:symcheck.
Variable table:nat->read_predicate_declaration.
Variable nl:nl_interpretation.
Variable demand:nl_demand.
Variable checker:hybrid_vc->bool.
Hypothesis Checker:checker_sound(recursive_read_predicates canonical table nl)nl checker.
Hypothesis Canonical:symcheck_sound canonical.
Hypothesis Sound:symcheck_sound check.
Hypothesis Local:nl_footprint_local nl.
Hypothesis Demand:nl_demand_sound nl demand.
Hypothesis Accepted:forall id,verify_scoped_declaration canonical table nl demand id checker=true.
Hypothesis Coverage:forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin.
Variable cert:precision_policy.
Variable keep:resource->bool.
Variable run:access_tree_executor.
Variable runs:valuation->world->world->Prop.
Variable vars:list nat.
Hypothesis RunKeep:access_tree_keeps run.
Hypothesis RunAgree:forall rho rho' w after,agree_on vars rho rho' ->runs rho w after ->runs rho' w after.
Hypothesis RunSound:forall rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 runs rho w after ->observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.

Variable effects:valuation->world->world->list memory_event->Prop.
Hypothesis EffectsAgree:forall rho rho' before after events,agree_on vars rho rho' ->
 effects rho before after events ->effects rho' before after events.
Hypothesis RunEffects:forall rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 runs rho w after ->exists events,effects rho w after events.
Hypothesis EffectsSound:forall rho before after events,effects rho before after events ->
 traced_frame events before after /\traced_storage events before after.
Theorem verified_observed_cutpoint_effects rho n seed w retained borrowed protected invariant guard value log final after :
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed w retained borrowed ->
 disjoint retained protected ->subperm protected(wperm w) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w protected ->
 cevaluates rho w guard value ->value<>0 ->
 observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->runs rho w after ->
 exists events,effects rho w after events.
Proof.
 intros[rho1[A[Le[M[W[B[Shape Access]]]]]]]RetainedProtected ProtectedSub Bi Bg Bvars[_[logical[Sub[Apart Inv]]]]Eval Nonzero Checked Valid Actual.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical)as Plain.
 { eapply supported_source_world_transfer; [apply recursive_read_predicates_local,Local|exact Demand| |exact Sub|exact Inv].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding]. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Plain1.
 { apply(@read_source_agree invariant _ _ rho1 rho[]w logical ltac:(intros x H; apply A,Bi,H)); exact Plain. }
 assert(cevaluates rho1 w guard value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg A)|exact Eval]).
 assert(runs rho1 w after)as Actual1 by(eapply RunAgree; [exact(bounded_agreement Bvars A)|exact Actual]).
 pose proof(@observed_loop_frame_reflects demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log final rho1 w RunKeep M Checked Valid)as Frame.
 assert(disjoint logical(union_perm retained borrowed))as Separate.
 { apply(Frame logical(union_perm retained borrowed)Sub Plain1).
   rewrite <-Shape; apply tagged_access_full_heap,Access. }
 unfold observed_check_framed_loop_body,tagged_check_local_frame in Checked; cbn[addcheck]in Checked.
 destruct(@observed_check_loop_body_effects fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run runs vars effects EffectsAgree RunKeep RunAgree RunEffects rho1(borrowed_seed_tags seed)(borrowed_seed_state seed)w invariant guard value(borrowed_seed_next seed)
 retained borrowed protected logical _ final after M W B(@below_mono n _ _ Le Bi)(@below_mono n _ _ Le Bg)(@below_mono n _ _ Le Bvars)
 Shape Access Plain1 Sub Separate Apart RetainedProtected ProtectedSub Eval1 Nonzero Checked Valid Actual1)as[events E].
 exists events; eapply EffectsAgree; [|exact E]. intros z H; apply A,Bvars,H.
Qed.
Theorem verified_observed_prefixes_from_effects rho n tags s initial owned retained borrowed protected invariant guard kb selected log final :
 models(recursive_read_predicates canonical table nl)nl rho s initial ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned borrowed ->
 subperm retained owned ->subperm borrowed protected ->disjoint owned protected ->subperm protected(wperm initial) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard initial protected ->
 (forall count reached events,borrowed_effect_prefix runs effects rho guard initial count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho events
 (filter kb(partition_side true tags))(wmem initial)retained) ->
 observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags(borrowed_loop_seed kb selected tags s n))
 (borrowed_seed_state(borrowed_loop_seed kb selected tags s n))invariant guard
 (borrowed_seed_next(borrowed_loop_seed kb selected tags s n))log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix runs rho guard initial count reached ->
 protected_call_effect initial protected reached /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached protected /\
 exists events,borrowed_effect_prefix runs effects rho guard initial count reached events.
Proof.
 intros Model Bound Shape Access Included BorrowProtected OwnedProtected ProtectedSub Bi Bg Bvars Initial Scope Checked Valid count reached Prefix.
 destruct Access as[Owned[Borrow[Apart Sub]]].
 assert(subperm borrowed(wperm initial))as BorrowSub by(intros a H; apply Sub; right; exact H).
 assert(subperm retained(wperm initial))as RetainedSub by(intros a H; apply Sub; left; apply Included,H).
 assert(disjoint retained borrowed)as RetainedApart by(intros a H B; apply(Apart a); [apply Included,H|exact B]).
 induction Prefix.
 - split; [constructor; [intros a H; reflexivity|exact ProtectedSub|reflexivity]|].
   split; [exact Initial|exists[]; constructor].
 - destruct IHPrefix as[Effect[Cut[events Prior]]].
   destruct(@borrowed_prefix_effects_preserve runs effects rho guard initial count before events EffectsSound Prior)as[Frame Storage].
   pose proof(@borrowed_seed_from_effects kb selected(recursive_read_predicates canonical table nl)nl rho tags s n initial before retained borrowed events
    (@recursive_read_predicates_local canonical table nl Local)Model Bound Shape Borrow RetainedApart RetainedSub Frame Storage(Scope _ _ _ Prior)ltac:(eapply protected_effect_restrict; [exact BorrowProtected|exact Effect]))as Seed.
   destruct(@observed_framed_cutpoint fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run runs vars RunKeep RunAgree RunSound rho n(borrowed_loop_seed kb selected tags s n)before retained borrowed protected invariant guard value log final after
    Seed ltac:(intros x Own; apply OwnedProtected,Included,Own)(protected_permission Effect)Bi Bg Bvars Cut H H0 Checked Valid H1)as[Step After].
   split; [eapply protected_effect_compose; eassumption|]. split; [exact After|].
   destruct(@verified_observed_cutpoint_effects rho n(borrowed_loop_seed kb selected tags s n)before retained borrowed protected invariant guard value log final after
    Seed ltac:(intros x Own; apply OwnedProtected,Included,Own)(protected_permission Effect)Bi Bg Bvars Cut H H0 Checked Valid H1)as[more More]. exists(events++more); eapply BEP_step; eassumption.
Qed.
End Checkpoints.
