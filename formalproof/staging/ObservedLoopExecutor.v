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
From HybridQCP Require Import BorrowedLoopEntry ObservedReadPartition ObservedProgramFrameSound.
From HybridQCPWork Require Import ObservedLoopCutpoints ObservedLoopEntry.

Definition observed_loop_exit_cont fuel canonical check table nl selected invariant guard (Q:access_continuation) :access_continuation :=
 fun tags next residual logs=>
 let seed:=borrowed_loop_seed(fun _=>true)selected tags residual next in
 observed_produce_framed_exit fuel canonical check table nl(borrowed_seed_tags seed)(borrowed_seed_state seed)
 invariant guard(borrowed_seed_next seed)logs Q.
Definition exec_observed_loop demand fuel canonical check table nl cert kb kc selected select loc run tags s invariant guard n log Q :=
 let seed:=borrowed_loop_seed kb selected tags s n in
 loop_checks s loc guard
 (fun ll=>observed_check_framed_loop_body demand fuel canonical check table nl cert kc run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)ll)
 (fun ll=>borrowed_consume_loop_entry demand fuel canonical check table nl cert kc select tags s invariant guard n ll
 (observed_loop_exit_cont fuel canonical check table nl selected invariant guard Q))log.
Lemma observed_loop_exit_cont_keeps fuel canonical check table nl selected invariant guard Q :
 (forall tags next,preserves_log(Q tags next)) ->forall tags next,
 preserves_log(observed_loop_exit_cont fuel canonical check table nl selected invariant guard Q tags next).
Proof. intros Keep tags next residual logs; apply observed_produce_framed_exit_keeps,Keep. Qed.
Lemma exec_observed_loop_keeps demand fuel canonical check table nl cert kb kc selected select loc run tags s invariant guard n log Q :
 access_tree_keeps run ->(forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_observed_loop demand fuel canonical check table nl cert kb kc selected select loc run tags s invariant guard n log Q)).
Proof.
 intros RunKeep Keep v Member; unfold exec_observed_loop; apply loop_checks_keeps_log.
 - intros ll; apply observed_check_framed_loop_body_keeps,RunKeep.
 - intros ll; apply borrowed_consume_loop_entry_keeps,observed_loop_exit_cont_keeps,Keep.
 - exact Member.
Qed.

Section Loop.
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

Hypothesis EffectsActual:forall rho before after,runs rho before after ->exists events,effects rho before after events.
Hypothesis EffectsSound:forall rho before after events,effects rho before after events ->
 traced_frame events before after /\traced_storage events before after.


Theorem exec_observed_loop_preserves rho n tags s initial owned borrowed protected invariant guard kb selected select loc log Q final :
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
 (forall count reached,body_prefix runs rho guard initial count reached ->
 protected_call_effect initial protected reached /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached protected) /\
 forall count reached,body_prefix runs rho guard initial count reached ->cevaluates rho reached guard 0 ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n initial reached protected Q.
Proof.
 intros Policy Model Wf Bound Shape Access BorrowProtected OwnedProtected ProtectedSub Bi Bg Bvars[retained[Included BodyScope]]ExitScope Keep Run Valid.
 set(seed:=borrowed_loop_seed kb selected tags s n)in *.
 set(Exit:=observed_loop_exit_cont fuel canonical check table nl selected invariant guard Q)in *.
 assert(forall tags next,preserves_log(Exit tags next))as ExitKeep by(apply observed_loop_exit_cont_keeps,Keep).
 unfold exec_observed_loop in Run; fold seed Exit in Run.
 destruct(@loop_checks_sound(recursive_read_predicates canonical table nl)nl rho s initial loc guard
 (fun ll=>observed_check_framed_loop_body demand fuel canonical check table nl cert keep run
 (borrowed_seed_tags seed)(borrowed_seed_state seed)invariant guard(borrowed_seed_next seed)ll)
 (fun ll=>borrowed_consume_loop_entry demand fuel canonical check table nl cert keep select tags s invariant guard n ll Exit)log final
 Model ltac:(intros ll; apply borrowed_consume_loop_entry_keeps,ExitKeep)Run Valid)
 as(rb & lb & la & BodyChecked & AfterChecked & BodyValid & AfterValid & Recovery & Static).
 destruct(@observed_consume_loop_entry_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho tags s initial invariant guard n cert keep select owned borrowed protected lb Exit la Policy Model Wf Bound Bi Bg Shape Access OwnedProtected ProtectedSub ExitKeep AfterChecked AfterValid)
 as[Initial(logical & remaining & reads & rhoE & nextE & residual & logs & done & LogicalOwned & RemainingOwned & Apart & Trace & Agree & Le & Bout & Wout & Mout & ShapeOut & AccessOut & ExitChecked & Vlogs & Vdone)].
 assert(forall count reached,body_prefix runs rho guard initial count reached ->
 protected_call_effect initial protected reached /\
 borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached protected /\
 exists events,borrowed_effect_prefix runs effects rho guard initial count reached events)as Prefixes.
 { destruct rb.
   - intros count reached Prefix.
     eapply(@observed_prefixes_from_effects fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
     cert keep run runs vars RunKeep RunAgree RunSound effects EffectsActual EffectsSound rho n tags s initial owned retained borrowed protected
     invariant guard kb selected log lb); eassumption.
   - intros count reached Prefix; destruct(@false_guard_has_no_iteration runs rho guard initial count reached(Recovery eq_refl)Prefix)as[-> ->].
     split.
     + constructor; [intros a H; reflexivity|exact ProtectedSub|reflexivity].
     + split; [exact Initial|exists[]; constructor]. }
 split.
 - intros count reached Prefix; destruct(Prefixes _ _ Prefix)as[Effect[Cut More]]; auto.
 - intros count reached Prefix Zero; destruct(Prefixes _ _ Prefix)as[Effect[Cut[events Actual]]].
   destruct(@borrowed_prefix_effects_preserve runs effects rho guard initial count reached events EffectsSound Actual)as[Frame Storage].
   assert(subperm remaining(wperm initial))as SubRemaining by(intros a H; apply(proj2(proj2(proj2 AccessOut))); left; exact H).
   pose proof(@borrowed_seed_from_effects(fun _=>true)selected(recursive_read_predicates canonical table nl)nl rhoE
   (retained_call_tags select tags)residual nextE initial reached remaining borrowed events
   (@recursive_read_predicates_local canonical table nl Local)Mout Bout ShapeOut(proj1(proj2 AccessOut))(proj1(proj2(proj2 AccessOut)))SubRemaining
   Frame Storage(ExitScope rhoE nextE residual remaining Agree Le Bout ShapeOut Mout AccessOut count reached events Actual)ltac:(eapply protected_effect_restrict; [exact BorrowProtected|exact Effect]))as ExitSeed.
   assert(borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rhoE invariant guard reached protected)as CutE.
   { destruct Cut as[[value Eval][permission[Sub[Separate Inv]]]]. split.
     - exists value; eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Eval].
     - exists permission; split; [exact Sub|]. split; [exact Separate|].
       apply(@read_source_agree invariant _ _ rhoE rho[]reached permission ltac:(intros x H; apply Agree,Bi,H)),Inv. }
   assert(cevaluates rhoE reached guard 0)as ZeroE by(eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Zero]).
   split; [|exact Effect]. eapply observed_program_post_weaken; [exact Agree|exact Le|].
   exact(@observed_framed_exit fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   rhoE nextE(borrowed_loop_seed(fun _=>true)selected(retained_call_tags select tags)residual nextE)reached remaining borrowed protected invariant guard logs Q done
   ExitSeed ltac:(intros x Own; apply OwnedProtected,RemainingOwned,Own)(protected_permission Effect)(@below_mono n nextE _ Le Bi)(@below_mono n nextE _ Le Bg)CutE ZeroE Keep ExitChecked Vdone).
Qed.
Variable impl:function_semantics.
Variable body:tagged_statement.
Hypothesis BodyRelation:runs=(fun rho before after=>tagged_tree_runs impl rho before body after).

Corollary exec_observed_while_preserves rho n tags s initial owned borrowed protected invariant guard kb selected select loc log Q final :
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
 forall reached,tagged_tree_runs impl rho initial(TWhile loc invariant guard body)reached ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n initial reached protected Q.
Proof.
 intros Policy Model Wf Bound Shape Access BorrowProtected OwnedProtected ProtectedSub Bi Bg Bvars BodyScope ExitScope Keep Checked Valid reached Actual.
 destruct(@exec_observed_loop_preserves rho n tags s initial owned borrowed protected invariant guard kb selected select loc log Q final
 Policy Model Wf Bound Shape Access BorrowProtected OwnedProtected ProtectedSub Bi Bg Bvars BodyScope ExitScope Keep Checked Valid)as[Prefixes All].
 destruct(@tagged_while_runs_has_prefix impl rho initial loc invariant guard body reached Actual)as[count[Prefix Zero]].
 rewrite <-BodyRelation in Prefix; exact(All count reached Prefix Zero).
Qed.
End Loop.

