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
From HybridQCPWork Require Import ObservedLoopGuard ObservedLoopBody.
Definition observed_check_framed_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log :=
 tagged_check_local_frame(recursive_read_predicates canonical table nl)nl s invariant log
 (fun _ ll=>observed_check_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n ll).
Lemma observed_check_framed_loop_body_keeps demand fuel canonical check table nl cert keep run tags s invariant guard n log :
 access_tree_keeps run ->forall v,In v log ->
 In v(snd(observed_check_framed_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log)).
Proof. intros Keep; apply tagged_check_local_frame_keeps_log; intros out ll; apply observed_check_loop_body_keeps,Keep. Qed.

Theorem observed_loop_frame_reflects demand fuel canonical check table nl cert keep run tags s invariant guard n log final rho w :
 access_tree_keeps run ->models(recursive_read_predicates canonical table nl)nl rho s w ->
 observed_check_framed_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl s invariant rho w.
Proof.
 intros Keep Model Run Valid; eapply tagged_check_local_frame_sound;
 [exact Model|intros out ll; apply observed_check_loop_body_keeps,Keep|exact Run|exact Valid].
Qed.

Definition observed_produce_framed_exit fuel canonical check table nl tags s invariant guard n log Q :=
 tagged_check_local_frame(recursive_read_predicates canonical table nl)nl s invariant log
 (fun _ ll=>observed_produce_guarded fuel canonical check table nl tags s invariant(negate_guard guard)n ll Q).
Lemma observed_produce_framed_exit_keeps fuel canonical check table nl tags s invariant guard n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(observed_produce_framed_exit fuel canonical check table nl tags s invariant guard n log Q)).
Proof. intros Keep; apply tagged_check_local_frame_keeps_log; intros out ll; apply observed_produce_guarded_keeps,Keep. Qed.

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

Theorem observed_framed_cutpoint rho n seed w retained borrowed protected invariant guard value log final after :
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed w retained borrowed ->
 disjoint retained protected ->subperm protected(wperm w) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w protected ->
 cevaluates rho w guard value ->value<>0 ->
 observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->runs rho w after ->
 protected_call_effect w protected after /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard after protected.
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
 destruct(@observed_check_loop_body_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run runs vars RunKeep RunAgree RunSound rho1(borrowed_seed_tags seed)(borrowed_seed_state seed)w invariant guard value(borrowed_seed_next seed)
 retained borrowed protected logical _ final after M W B(@below_mono n _ _ Le Bi)(@below_mono n _ _ Le Bg)(@below_mono n _ _ Le Bvars)
 Shape Access Plain1 Sub Separate Apart RetainedProtected ProtectedSub Eval1 Nonzero Checked Valid Actual1)as[Effect[[result Guard][returned[Inside[Disjoint Meaning]]]]].
 split; [exact Effect|]. split.
 - exists result; eapply cevaluates_agree; [|exact Guard]. intros x H; apply A,Bg,H.
 - exists returned; split; [exact Inside|]. split; [exact Disjoint|].
   apply(@read_source_agree invariant _ _ rho rho1[]after returned(bounded_agreement Bi A)); exact Meaning.
Qed.

Theorem observed_framed_prefixes rho n seed initial retained borrowed protected invariant guard log final :
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard initial protected ->
 (forall count reached,body_prefix runs rho guard initial count reached ->
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed reached retained borrowed) ->
 disjoint retained protected ->subperm protected(wperm initial) ->
 observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix runs rho guard initial count reached ->
 protected_call_effect initial protected reached /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached protected.
Proof.
 intros Bi Bg Bvars Initial Seeds RetainedProtected ProtectedSub Checked Valid count reached Prefix; induction Prefix.
 - split; [constructor; [intros a H; reflexivity|exact ProtectedSub|reflexivity]|exact Initial].
 - destruct IHPrefix as[Before Cut].
   destruct(@observed_framed_cutpoint rho n seed before retained borrowed protected invariant guard value log final after
   (Seeds count before Prefix)RetainedProtected(protected_permission Before)Bi Bg Bvars Cut H H0 Checked Valid H1)as[Step After].
   split; [eapply protected_effect_compose; eassumption|exact After].
Qed.
Theorem observed_framed_exit rho n seed w retained borrowed protected invariant guard log Q final :
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed w retained borrowed ->
 disjoint retained protected ->subperm protected(wperm w) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w protected ->
 cevaluates rho w guard 0 ->(forall tags next,preserves_log(Q tags next)) ->
 observed_produce_framed_exit fuel canonical check table nl(borrowed_seed_tags seed)(borrowed_seed_state seed)
 invariant guard(borrowed_seed_next seed)log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 observed_program_post(recursive_read_predicates canonical table nl)nl rho n w protected Q.
Proof.
 intros[rho1[A[Le[M[W[B[Shape Access]]]]]]]RetainedProtected ProtectedSub Bi Bg[_[logical[Sub[Apart Inv]]]]Eval Keep Checked Valid.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical)as Plain.
 { eapply supported_source_world_transfer; [apply recursive_read_predicates_local,Local|exact Demand| |exact Sub|exact Inv].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding]. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Plain1.
 { apply(@read_source_agree invariant _ _ rho1 rho[]w logical ltac:(intros x H; apply A,Bi,H)); exact Plain. }
 assert(cevaluates rho1 w guard 0)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg A)|exact Eval]).
 assert(tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl(borrowed_seed_state seed)invariant rho1 w)as Frame.
 { eapply(@tagged_check_local_frame_sound(recursive_read_predicates canonical table nl)nl rho1
    (borrowed_seed_state seed)w invariant log
    (fun _ ll=>observed_produce_guarded fuel canonical check table nl(borrowed_seed_tags seed)(borrowed_seed_state seed)
    invariant(negate_guard guard)(borrowed_seed_next seed)ll Q)final);
   [exact M|intros out ll; apply observed_produce_guarded_keeps,Keep|exact Checked|exact Valid]. }
 assert(disjoint logical(union_perm retained borrowed))as Separate.
 { apply(Frame logical(union_perm retained borrowed)Sub Plain1).
   rewrite <-Shape; apply tagged_access_full_heap,Access. }
 unfold observed_produce_framed_exit,tagged_check_local_frame in Checked; cbn[addcheck]in Checked.
 destruct(@observed_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1(borrowed_seed_tags seed)(borrowed_seed_state seed)w invariant(negate_guard guard)1(borrowed_seed_next seed)retained borrowed logical _ Q final
 M W B(@below_mono n _ _ Le Bi)(@below_mono n _ _ Le Bg)Shape Access Plain1 Sub Separate(negate_false_guard Eval1)ltac:(discriminate)
 Keep Checked Valid)as(rho2 & next & out & out_tags & observed & ll & lf & A2 & Le2 & B2 & M2 & W2 & Shape2 & Access2 & End & Vl & Vf).
 exists rho2,next,out,out_tags,(union_perm logical retained),ll,lf.
 split; [intros x Lt; rewrite(A2 x ltac:(lia)); exact(A x Lt)|]. split; [lia|].
 split; [exact M2|]. split; [exact W2|]. split; [exact B2|]. split; [exact Shape2|]. split.
 - exists observed; split; [exact Access2|]. split; [intros x[L|R]; [apply Apart,L|apply RetainedProtected,R]|exact ProtectedSub].
 -
 split; [exact End|]. split; assumption.
Qed.

Variable effects:valuation->world->world->list memory_event->Prop.

Hypothesis EffectsActual:forall rho before after,runs rho before after ->exists events,effects rho before after events.
Hypothesis EffectsSound:forall rho before after events,effects rho before after events ->
 traced_frame events before after /\traced_storage events before after.

(* This version eliminates the all-checkpoints seed-realization assumption.
   The remaining retained-frame scope obligation speaks only about actual
   effects and a fixed separating footprint, and is independent of the
   invariant-production and verifier-soundness conclusions. *)
Theorem observed_prefixes_from_effects rho n tags s initial owned retained borrowed protected invariant guard kb selected log final :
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
   destruct(@observed_framed_cutpoint rho n(borrowed_loop_seed kb selected tags s n)before retained borrowed protected invariant guard value log final after
    Seed ltac:(intros x Own; apply OwnedProtected,Included,Own)(protected_permission Effect)Bi Bg Bvars Cut H H0 Checked Valid H1)as[Step After].
   split; [eapply protected_effect_compose; eassumption|]. split; [exact After|].
   destruct(@EffectsActual rho before after H1)as[more More]. exists(events++more); eapply BEP_step; eassumption.
Qed.
End Checkpoints.
