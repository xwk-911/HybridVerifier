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

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS BorrowedWellFormedGuard BorrowedLoopExecutor.

From HybridQCP Require Import BorrowedLoopSafety ObservedReadPartition ObservedProgramFrameSound.
From HybridQCP Require Import ObservedWellFormedGuard ObservedLoopBody ObservedLoopCutpoints ObservedLoopExecutor.
From HybridQCPWork Require Import VerifiedObservedLoopExecutor.
Section Safety.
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


Variable safe:valuation->world->Prop.
Hypothesis SafeAgree:forall rho rho' w,agree_on vars rho rho' ->safe rho w ->safe rho' w.
Hypothesis RunSafe:forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->safe rho w.

Theorem verified_observed_framed_cutpoint_safe rho n seed w retained borrowed protected invariant guard value log final :
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed w retained borrowed ->
 disjoint retained protected ->subperm protected(wperm w) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->finite_world w ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w protected ->
 cevaluates rho w guard value ->value<>0 ->
 observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->safe rho w.
Proof.
 intros[rho1[A[Le[M[W[B[Shape Access]]]]]]]RetainedProtected ProtectedSub Bi Bg Bvars Fin[_[logical[Sub[Apart Inv]]]]Eval Nonzero Checked Valid.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical)as Plain.
 { eapply supported_source_world_transfer; [apply recursive_read_predicates_local,Local|exact Demand| |exact Sub|exact Inv].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding]. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Plain1.
 { apply(@read_source_agree invariant _ _ rho1 rho[]w logical ltac:(intros x H; apply A,Bi,H)),Plain. }
 assert(cevaluates rho1 w guard value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg A)|exact Eval]).
 pose proof(@observed_loop_frame_reflects demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log final rho1 w RunKeep M Checked Valid)as Frame.
 assert(disjoint logical(union_perm retained borrowed))as Separate.
 { apply(Frame logical(union_perm retained borrowed)Sub Plain1); rewrite <-Shape; apply tagged_access_full_heap,Access. }
 set(Back:=fun after_tags last after logs=>borrowed_check_backedge fuel canonical check table nl demand after_tags cert keep after invariant guard last logs).
 assert(forall ts next,preserves_log(Back ts next))as BackKeep by(intros ts next st ll; apply borrowed_check_backedge_keeps).
 unfold observed_check_framed_loop_body,tagged_check_local_frame in Checked; cbn[addcheck]in Checked.
 unfold observed_check_loop_body in Checked; fold Back in Checked.
 destruct(@observed_well_formed_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1(borrowed_seed_tags seed)(borrowed_seed_state seed)w invariant guard value(borrowed_seed_next seed)retained borrowed logical _
 (fun ts next st ll=>run ts st next ll Back)final M W B(@below_mono n _ _ Le Bi)(@below_mono n _ _ Le Bg)
 Shape Access Plain1 Sub Separate Eval1 Nonzero ltac:(intros ts next st ll; apply RunKeep,BackKeep)Checked Valid)
 as(rho2 & n2 & s2 & tags2 & seen2 & l2 & f2 & A2 & Le2 & B2 & M2 & W2 & Sh2 & Ac2 & BodyRun & Vl2 & Vf2).
 assert(observed_access_model(recursive_read_predicates canonical table nl)rho2 w tags2(union_perm logical retained)protected)as Observed.
 { exists seen2; split; [exact Ac2|]. split; [intros x[L|R]; [apply Apart,L|apply RetainedProtected,R]|exact ProtectedSub]. }
 eapply(@SafeAgree rho2 rho w).
 - intros x H; transitivity(rho1 x).
   + apply A2; specialize(Bvars x H); lia.
   + exact(A x(Bvars x H)).
 - eapply RunSafe; [exact M2|exact W2|exact B2|exact(@below_mono n n2 _ ltac:(lia)Bvars)|exact Fin|
   exact Sh2|exact Observed|exact BackKeep|exact BodyRun|exact Vf2].
Qed.

Theorem exec_verified_observed_loop_prefix_safe rho n tags s initial owned borrowed protected invariant guard kb selected select loc log Q final :
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned borrowed ->
 subperm borrowed protected ->disjoint owned protected ->subperm protected(wperm initial) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 (exists retained,subperm retained owned /\
 forall count reached events,borrowed_effect_prefix runs effects rho guard initial count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho events
 (filter kb(partition_side true tags))(wmem initial)retained) ->
 (forall rhoE next residual remaining,
 agrees_below n rho rhoE ->n<=next ->bounded_state next residual ->
 map snd(retained_call_tags select tags)=h(freeze residual) ->
 models(recursive_read_predicates canonical table nl)nl rhoE residual initial ->
 tagged_access_model(recursive_read_predicates canonical table nl)rhoE initial(retained_call_tags select tags)remaining borrowed ->
 forall count reached events,borrowed_effect_prefix runs effects rho guard initial count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rhoE events
 (filter(fun _=>true)(partition_side true(retained_call_tags select tags)))(wmem initial)remaining) ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_observed_loop demand fuel canonical check table nl cert kb keep selected select loc run tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 finite_world initial ->
 (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
 forall count reached,body_prefix runs rho guard initial count reached ->
 (exists value,cevaluates rho reached guard value) /\
 forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
 intros Policy Model Wf Bound Shape Access BorrowProtected OwnedProtected ProtectedSub Bi Bg Bvars[retained[Included BodyScope]]ExitScope Keep Checked Valid Fin FiniteRuns.
 destruct(@exec_verified_observed_loop_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run runs vars RunKeep RunAgree RunSound effects EffectsAgree RunEffects EffectsSound rho n tags s initial owned borrowed protected invariant guard kb selected select loc log Q final
 Policy Model Wf Bound Shape Access BorrowProtected OwnedProtected ProtectedSub Bi Bg Bvars ltac:(exists retained; auto)ExitScope Keep Checked Valid)as[Prefixes Post].
 set(seed:=borrowed_loop_seed kb selected tags s n)in *.
 set(Exit:=observed_loop_exit_cont fuel canonical check table nl selected invariant guard Q)in *.
 assert(forall tags next,preserves_log(Exit tags next))as ExitKeep by(apply observed_loop_exit_cont_keeps,Keep).
 unfold exec_observed_loop in Checked; fold seed Exit in Checked.
 destruct(@loop_checks_sound(recursive_read_predicates canonical table nl)nl rho s initial loc guard
 (fun ll=>observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)ll)
 (fun ll=>borrowed_consume_loop_entry demand fuel canonical check table nl cert keep select tags s invariant guard n ll Exit)log final
 Model ltac:(intros ll; apply borrowed_consume_loop_entry_keeps,ExitKeep)Checked Valid)
 as(rb & lb & la & BodyChecked & AfterChecked & BodyValid & AfterValid & Recovery & Static).
 assert(forall count reached,body_prefix runs rho guard initial count reached ->finite_world reached)as Finites.
 { intros count reached Prefix; induction Prefix; [exact Fin|eapply FiniteRuns; eassumption]. }
 intros count reached Prefix; destruct(Prefixes count reached Prefix)as[Effect[Cut[events Actual]]]; split; [exact(proj1 Cut)|].
 intros value Eval Nonzero.
 destruct rb.
 -    destruct(@borrowed_prefix_effects_preserve runs effects rho guard initial count reached events EffectsSound Actual)as[Frame Storage].
   assert(subperm retained(wperm initial))as Sub by(intros a H; apply(proj2(proj2(proj2 Access))); left; apply Included,H).
   assert(disjoint retained borrowed)as Apart by(intros a H B; apply(proj1(proj2(proj2 Access))a); [apply Included,H|exact B]).
   pose proof(@borrowed_seed_from_effects kb selected(recursive_read_predicates canonical table nl)nl rho tags s n initial reached retained borrowed events
   (@recursive_read_predicates_local canonical table nl Local)Model Bound Shape(proj1(proj2 Access))Apart Sub Frame Storage(BodyScope _ _ _ Actual)ltac:(eapply protected_effect_restrict; [exact BorrowProtected|exact Effect]))as Seed.
   exact(@verified_observed_framed_cutpoint_safe rho n seed reached retained borrowed protected invariant guard value log lb
   Seed ltac:(intros x Own; apply OwnedProtected,Included,Own)(protected_permission Effect)Bi Bg Bvars(Finites count reached Prefix)Cut Eval Nonzero BodyChecked BodyValid).
 - destruct(@false_guard_has_no_iteration runs rho guard initial count reached(Recovery eq_refl)Prefix)as[-> ->].
   exfalso; apply Nonzero; eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.
End Safety.
