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

(* Checkpoints carry the SAME retained/borrowed permission witnesses. *)
Definition borrowed_seed_realizes pred nl rho n (seed:borrowed_seed) w retained borrowed :=
 exists rho1, agrees_below n rho rho1 /\ n<=borrowed_seed_next seed /\
 models pred nl rho1(borrowed_seed_state seed)w /\
 heap_wf(freeze(borrowed_seed_state seed)) /\
 bounded_state(borrowed_seed_next seed)(borrowed_seed_state seed) /\
 map snd(borrowed_seed_tags seed)=h(freeze(borrowed_seed_state seed)) /\
 tagged_access_model pred rho1 w(borrowed_seed_tags seed)retained borrowed.

Lemma borrowed_loop_seed_shape keep selected tags s n :
 map snd(borrowed_seed_tags(borrowed_loop_seed keep selected tags s n))=
 h(freeze(borrowed_seed_state(borrowed_loop_seed keep selected tags s n))).
Proof. unfold borrowed_loop_seed; destruct(havoc_heap selected(filter keep(partition_side true tags))n); reflexivity. Qed.

Theorem borrowed_seed_from_effects keep selected pred nl rho tags s n initial after retained borrowed events :
 predicates_local pred ->models pred nl rho s initial ->bounded_state n s ->map snd tags=h(freeze s) ->
 heap_meaning pred rho(partition_side false tags)(wmem initial)borrowed ->
 disjoint retained borrowed ->subperm retained(wperm initial) ->
 traced_frame events initial after ->traced_storage events initial after ->
 trace_scoped_heap selected pred rho events(filter keep(partition_side true tags))(wmem initial)retained ->
 protected_call_effect initial borrowed after ->
 borrowed_seed_realizes pred nl rho n(borrowed_loop_seed keep selected tags s n)after retained borrowed.
Proof.
 intros Local Model Bound Shape Borrow Apart Sub Frame Storage Scope Effect.
 destruct(@trace_scoped_heap_preserved(filter keep(partition_side true tags))selected pred rho initial after events retained
 Local Frame Storage Sub Scope)as[SubAfter HeapAfter].
 assert(heap_meaning pred rho(partition_side false tags)(wmem after)borrowed)as BorrowAfter
 by(eapply heap_local; [exact Local|exact(protected_memory Effect)|exact Borrow]).
 destruct(@borrowed_loop_seed_sound keep selected pred nl rho tags s n after retained borrowed Bound Shape HeapAfter BorrowAfter Apart
 ltac:(intros a[Own|Read]; [apply SubAfter,Own|apply(protected_permission Effect),Read])
 ltac:(unfold env_matches; rewrite(traced_environment Frame); exact(proj1(proj2(proj2 Model))))
 (proj1(proj2(proj2(proj2 Model)))))as[rho1[A[Le[M[W[B Access]]]]]].
 exists rho1; split; [exact A|]. split; [exact Le|]. split; [exact M|]. split; [exact W|]. split; [exact B|].
 split; [apply borrowed_loop_seed_shape|exact Access].
Qed.

(* Reuse the original local-frame VC, with all heap footprint witnesses.
   addcheck adds its frozen obligation to the actual log. The modeled seed
   snapshot is unchanged, as are the original guarded/body/backedge rules. *)
Definition borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log :=
 tagged_check_local_frame(recursive_read_predicates canonical table nl)nl s invariant log
 (fun _ ll=>borrowed_check_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n ll).
Lemma borrowed_check_framed_loop_body_keeps demand fuel canonical check table nl cert keep run tags s invariant guard n log :
 access_tree_keeps run ->forall v,In v log ->
 In v(snd(borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log)).
Proof. intros Keep; apply tagged_check_local_frame_keeps_log; intros out ll; apply borrowed_check_loop_body_keeps,Keep. Qed.

Theorem borrowed_loop_frame_reflects demand fuel canonical check table nl cert keep run tags s invariant guard n log final rho w :
 access_tree_keeps run ->models(recursive_read_predicates canonical table nl)nl rho s w ->
 borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl s invariant rho w.
Proof.
 intros Keep Model Run Valid; eapply tagged_check_local_frame_sound;
 [exact Model|intros out ll; apply borrowed_check_loop_body_keeps,Keep|exact Run|exact Valid].
Qed.

Definition borrowed_loop_cutpoint pred nl demand rho invariant guard w borrowed :=
 (exists value,cevaluates rho w guard value) /\
 exists logical,subperm logical(wperm w) /\disjoint logical borrowed /\
 read_source_meaning pred(supported_nl nl demand(wperm w))rho[]w invariant logical.

(* An effect trace annotates the original body relation; it does not define
   reachability in terms of verifier acceptance. *)
Inductive borrowed_effect_prefix (runs:valuation->world->world->Prop)
 (effects:valuation->world->world->list memory_event->Prop) rho guard initial :nat->world->list memory_event->Prop :=
 | BEP_zero:borrowed_effect_prefix runs effects rho guard initial 0 initial []
 | BEP_step count before after value ea eb:
   borrowed_effect_prefix runs effects rho guard initial count before ea ->
   cevaluates rho before guard value ->value<>0 ->runs rho before after ->effects rho before after eb ->
   borrowed_effect_prefix runs effects rho guard initial(S count)after(ea++eb).
Lemma borrowed_prefix_effects_preserve runs effects rho guard initial count after events :
 (forall rho before after events,effects rho before after events ->traced_frame events before after /\traced_storage events before after) ->
 borrowed_effect_prefix runs effects rho guard initial count after events ->
 traced_frame events initial after /\traced_storage events initial after.
Proof.
 intros Sound Prefix; induction Prefix.
 - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
 - destruct IHPrefix as[Fa Sa]; destruct(Sound _ _ _ _ H2)as[Fb Sb]; split;
   [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
Qed.

(* Exit production carries the same ownership tags to the caller's actual
   continuation. It uses the original false-guard construction. *)
Definition borrowed_produce_framed_exit fuel canonical check table nl tags s invariant guard n log Q :=
 tagged_check_local_frame(recursive_read_predicates canonical table nl)nl s invariant log
 (fun _ ll=>borrowed_produce_guarded fuel canonical check table nl tags s invariant(negate_guard guard)n ll Q).
Lemma borrowed_produce_framed_exit_keeps fuel canonical check table nl tags s invariant guard n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(borrowed_produce_framed_exit fuel canonical check table nl tags s invariant guard n log Q)).
Proof. intros Keep; apply tagged_check_local_frame_keeps_log; intros out ll; apply borrowed_produce_guarded_keeps,Keep. Qed.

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
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 runs rho w after ->framed_access_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.

Theorem borrowed_framed_cutpoint rho n seed w retained borrowed invariant guard value log final after :
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed w retained borrowed ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w borrowed ->
 cevaluates rho w guard value ->value<>0 ->
 borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->runs rho w after ->
 protected_call_effect w borrowed after /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard after borrowed.
Proof.
 intros[rho1[A[Le[M[W[B[Shape Access]]]]]]]Bi Bg Bvars[_[logical[Sub[Apart Inv]]]]Eval Nonzero Checked Valid Actual.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical)as Plain.
 { eapply supported_source_world_transfer; [apply recursive_read_predicates_local,Local|exact Demand| |exact Sub|exact Inv].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding]. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Plain1.
 { apply(@read_source_agree invariant _ _ rho1 rho[]w logical ltac:(intros x H; apply A,Bi,H)); exact Plain. }
 assert(cevaluates rho1 w guard value)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg A)|exact Eval]).
 assert(runs rho1 w after)as Actual1 by(eapply RunAgree; [exact(bounded_agreement Bvars A)|exact Actual]).
 pose proof(@borrowed_loop_frame_reflects demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log final rho1 w RunKeep M Checked Valid)as Frame.
 assert(disjoint logical(union_perm retained borrowed))as Separate.
 { apply(Frame logical(union_perm retained borrowed)Sub Plain1).
   rewrite <-Shape; apply tagged_access_full_heap,Access. }
 unfold borrowed_check_framed_loop_body,tagged_check_local_frame in Checked; cbn[addcheck]in Checked.
 destruct(@borrowed_check_loop_body_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run runs vars RunKeep RunAgree RunSound rho1(borrowed_seed_tags seed)(borrowed_seed_state seed)w invariant guard value(borrowed_seed_next seed)
 retained borrowed logical _ final after M W B(@below_mono n _ _ Le Bi)(@below_mono n _ _ Le Bg)(@below_mono n _ _ Le Bvars)
 Shape Access Plain1 Sub Separate Eval1 Nonzero Checked Valid Actual1)as[Effect[[result Guard][returned[Inside[Disjoint Meaning]]]]].
 split; [exact Effect|]. split.
 - exists result; eapply cevaluates_agree; [|exact Guard]. intros x H; apply A,Bg,H.
 - exists returned; split; [exact Inside|]. split; [exact Disjoint|].
   apply(@read_source_agree invariant _ _ rho rho1[]after returned(bounded_agreement Bi A)); exact Meaning.
Qed.

(* Concrete finite prefixes are unbounded by predicate-unfolding fuel. *)
Theorem borrowed_framed_prefixes rho n seed initial retained borrowed invariant guard log final :
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard initial borrowed ->
 (forall count reached,body_prefix runs rho guard initial count reached ->
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed reached retained borrowed) ->
 subperm borrowed(wperm initial) ->
 borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix runs rho guard initial count reached ->
 protected_call_effect initial borrowed reached /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached borrowed.
Proof.
 intros Bi Bg Bvars Initial Seeds Borrowed Checked Valid count reached Prefix; induction Prefix.
 - split; [constructor; [intros a H; reflexivity|exact Borrowed|reflexivity]|exact Initial].
 - destruct IHPrefix as[Before Cut].
   destruct(@borrowed_framed_cutpoint rho n seed before retained borrowed invariant guard value log final after
   (Seeds count before Prefix)Bi Bg Bvars Cut H H0 Checked Valid H1)as[Step After].
   split; [eapply protected_effect_compose; eassumption|exact After].
Qed.
Theorem borrowed_framed_exit rho n seed w retained borrowed invariant guard log Q final :
 borrowed_seed_realizes(recursive_read_predicates canonical table nl)nl rho n seed w retained borrowed ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard w borrowed ->
 cevaluates rho w guard 0 ->(forall tags next,preserves_log(Q tags next)) ->
 borrowed_produce_framed_exit fuel canonical check table nl(borrowed_seed_tags seed)(borrowed_seed_state seed)
 invariant guard(borrowed_seed_next seed)log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 access_program_post(recursive_read_predicates canonical table nl)nl rho n w borrowed Q.
Proof.
 intros[rho1[A[Le[M[W[B[Shape Access]]]]]]]Bi Bg[_[logical[Sub[Apart Inv]]]]Eval Keep Checked Valid.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical)as Plain.
 { eapply supported_source_world_transfer; [apply recursive_read_predicates_local,Local|exact Demand| |exact Sub|exact Inv].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding]. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Plain1.
 { apply(@read_source_agree invariant _ _ rho1 rho[]w logical ltac:(intros x H; apply A,Bi,H)); exact Plain. }
 assert(cevaluates rho1 w guard 0)as Eval1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg A)|exact Eval]).
 assert(tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl(borrowed_seed_state seed)invariant rho1 w)as Frame.
 { eapply(@tagged_check_local_frame_sound(recursive_read_predicates canonical table nl)nl rho1
    (borrowed_seed_state seed)w invariant log
    (fun _ ll=>borrowed_produce_guarded fuel canonical check table nl(borrowed_seed_tags seed)(borrowed_seed_state seed)
    invariant(negate_guard guard)(borrowed_seed_next seed)ll Q)final);
   [exact M|intros out ll; apply borrowed_produce_guarded_keeps,Keep|exact Checked|exact Valid]. }
 assert(disjoint logical(union_perm retained borrowed))as Separate.
 { apply(Frame logical(union_perm retained borrowed)Sub Plain1).
   rewrite <-Shape; apply tagged_access_full_heap,Access. }
 unfold borrowed_produce_framed_exit,tagged_check_local_frame in Checked; cbn[addcheck]in Checked.
 destruct(@borrowed_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1(borrowed_seed_tags seed)(borrowed_seed_state seed)w invariant(negate_guard guard)1(borrowed_seed_next seed)retained borrowed logical _ Q final
 M W B(@below_mono n _ _ Le Bi)(@below_mono n _ _ Le Bg)Shape Access Plain1 Sub Separate(negate_false_guard Eval1)ltac:(discriminate)
 Keep Checked Valid)as(rho2 & next & out & out_tags & owned & ll & lf & A2 & Le2 & B2 & M2 & W2 & Shape2 & Access2 & End & Vl & Vf).
 exists rho2,next,out,out_tags,owned,ll,lf.
 split; [intros x Lt; rewrite(A2 x ltac:(lia)); exact(A x Lt)|]. split; [lia|].
 split; [exact M2|]. split; [exact W2|]. split; [exact B2|]. split; [exact Shape2|]. split; [exact Access2|].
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
Theorem borrowed_prefixes_from_effects rho n tags s initial owned retained borrowed invariant guard kb selected log final :
 models(recursive_read_predicates canonical table nl)nl rho s initial ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned borrowed ->
 subperm retained owned ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard initial borrowed ->
 (forall count reached events,borrowed_effect_prefix runs effects rho guard initial count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho events
 (filter kb(partition_side true tags))(wmem initial)retained) ->
 borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags(borrowed_loop_seed kb selected tags s n))
 (borrowed_seed_state(borrowed_loop_seed kb selected tags s n))invariant guard
 (borrowed_seed_next(borrowed_loop_seed kb selected tags s n))log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix runs rho guard initial count reached ->
 protected_call_effect initial borrowed reached /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached borrowed /\
 exists events,borrowed_effect_prefix runs effects rho guard initial count reached events.
Proof.
 intros Model Bound Shape Access Included Bi Bg Bvars Initial Scope Checked Valid count reached Prefix.
 destruct Access as[Owned[Borrow[Apart Sub]]].
 assert(subperm borrowed(wperm initial))as BorrowSub by(intros a H; apply Sub; right; exact H).
 assert(subperm retained(wperm initial))as RetainedSub by(intros a H; apply Sub; left; apply Included,H).
 assert(disjoint retained borrowed)as RetainedApart by(intros a H B; apply(Apart a); [apply Included,H|exact B]).
 induction Prefix.
 - split; [constructor; [intros a H; reflexivity|exact BorrowSub|reflexivity]|].
   split; [exact Initial|exists[]; constructor].
 - destruct IHPrefix as[Effect[Cut[events Prior]]].
   destruct(@borrowed_prefix_effects_preserve runs effects rho guard initial count before events EffectsSound Prior)as[Frame Storage].
   pose proof(@borrowed_seed_from_effects kb selected(recursive_read_predicates canonical table nl)nl rho tags s n initial before retained borrowed events
    (@recursive_read_predicates_local canonical table nl Local)Model Bound Shape Borrow RetainedApart RetainedSub Frame Storage(Scope _ _ _ Prior)Effect)as Seed.
   destruct(@borrowed_framed_cutpoint rho n(borrowed_loop_seed kb selected tags s n)before retained borrowed invariant guard value log final after
    Seed Bi Bg Bvars Cut H H0 Checked Valid H1)as[Step After].
   split; [eapply protected_effect_compose; eassumption|]. split; [exact After|].
   destruct(@EffectsActual rho before after H1)as[more More]. exists(events++more); eapply BEP_step; eassumption.
Qed.
(* Both the body seed and the exit seed may retain nonempty owned heaps.
   Separate selectors avoid replacing the exit frame with the body-local
   projection. Reconstruction runs the actual false-guard producer and Q. *)
Theorem borrowed_loop_post_from_effects rho n tags s initial owned retained exit_retained borrowed invariant guard kb kx selected log body_final exit_log Q exit_final :
 models(recursive_read_predicates canonical table nl)nl rho s initial ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned borrowed ->
 subperm retained owned ->subperm exit_retained owned ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard initial borrowed ->
 (forall count reached events,borrowed_effect_prefix runs effects rho guard initial count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho events
 (filter kb(partition_side true tags))(wmem initial)retained) ->
 (forall count reached events,borrowed_effect_prefix runs effects rho guard initial count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho events
 (filter kx(partition_side true tags))(wmem initial)exit_retained) ->
 borrowed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags(borrowed_loop_seed kb selected tags s n))
 (borrowed_seed_state(borrowed_loop_seed kb selected tags s n))invariant guard
 (borrowed_seed_next(borrowed_loop_seed kb selected tags s n))log=(true,body_final) ->
 log_valid(recursive_read_predicates canonical table nl)nl body_final ->
 (forall tags next,preserves_log(Q tags next)) ->
 borrowed_produce_framed_exit fuel canonical check table nl
 (borrowed_seed_tags(borrowed_loop_seed kx selected tags s n))
 (borrowed_seed_state(borrowed_loop_seed kx selected tags s n))invariant guard
 (borrowed_seed_next(borrowed_loop_seed kx selected tags s n))exit_log Q=(true,exit_final) ->
 log_valid(recursive_read_predicates canonical table nl)nl exit_final ->
 forall count reached,body_prefix runs rho guard initial count reached ->cevaluates rho reached guard 0 ->
 framed_access_post(recursive_read_predicates canonical table nl)nl rho n initial reached borrowed Q.
Proof.
 intros Model Bound Shape Access Included ExitIncluded Bi Bg Bvars Initial BodyScope ExitScope BodyChecked BodyValid QKeep ExitChecked ExitValid
 count reached Prefix Zero.
 destruct(@borrowed_prefixes_from_effects rho n tags s initial owned retained borrowed invariant guard kb selected log body_final
 Model Bound Shape Access Included Bi Bg Bvars Initial BodyScope BodyChecked BodyValid count reached Prefix)
 as[Effect[Cut[events Actual]]].
 destruct(@borrowed_prefix_effects_preserve runs effects rho guard initial count reached events EffectsSound Actual)as[Frame Storage].
 assert(disjoint exit_retained borrowed)as Apart.
 { intros a H B; apply(proj1(proj2(proj2 Access))a); [apply ExitIncluded,H|exact B]. }
 assert(subperm exit_retained(wperm initial))as Sub.
 { intros a H; apply(proj2(proj2(proj2 Access))); left; apply ExitIncluded,H. }
 pose proof(@borrowed_seed_from_effects kx selected(recursive_read_predicates canonical table nl)nl rho tags s n initial reached exit_retained borrowed events
 (@recursive_read_predicates_local canonical table nl Local)Model Bound Shape(proj1(proj2 Access))Apart Sub Frame Storage(ExitScope _ _ _ Actual)Effect)as Seed.
 split; [|exact Effect].
 exact(@borrowed_framed_exit rho n(borrowed_loop_seed kx selected tags s n)reached exit_retained borrowed invariant guard exit_log Q exit_final
 Seed Bi Bg Cut Zero QKeep ExitChecked ExitValid).
Qed.
End Checkpoints.

(* A counterexample to the missing inference, not a claim that an entire
   unsafe source program was accepted by the old checker. *)
Example borrowed_disjoint_is_not_retained_disjoint :
 exists logical retained borrowed:permission,
 disjoint logical borrowed /\~disjoint logical retained.
Proof.
 exists(fun a=>a=1),(fun a=>a=1),(fun _=>False).
 split; [intros a H F; exact F|intro Apart; exact(Apart 1 eq_refl eq_refl)].
Qed.


