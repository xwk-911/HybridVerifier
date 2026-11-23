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
From HybridQCP Require Import SourceCall TaggedSourceLoopOutcome DeclarationCPS ScopeExitCPS LexicalStack FreshCall FiniteExecution ResourceRewrite PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTree TaggedSourceLoopFrameOutcome.
From HybridQCP Require Import TaggedSourceTreeSoundness HavocFootprintWitness TaggedSourceLoopBody TaggedSourceLoopEntry TaggedSourceLoopExit TaggedSourceLoopOutcome LoopControl.
Import ListNotations.
Set Implicit Arguments.
Lemma tagged_framed_log_has_frame_vc fuel canonical check table nl cert keep run seed inv guard n log result final :
 body_keeps_log run ->tagged_check_framed_with fuel canonical check table nl cert keep run seed inv guard n log=(result,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 vc_valid(recursive_read_predicates canonical table nl)nl(HVC 0(freeze seed)(tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl seed inv)).
Proof.
 intros Keep Checked Valid.
 set(v:=HVC 0(freeze seed)(tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl seed inv)).
 assert(In v final)as Member.
 { unfold tagged_check_framed_with,tagged_check_local_frame in Checked; cbn[addcheck]in Checked.
   pose proof(@tagged_guarded_with_keeps_log fuel canonical check table nl cert keep run(State(freeze seed)(v::vcs seed))inv guard n(v::log)v Keep(or_introl eq_refl))as H.
   unfold v in H; rewrite Checked in H; exact H. }
 apply Forall_forall with(x:=v)in Valid; assumption.
Qed.
Theorem tagged_seed_frame_vc_separates pred nl rho s n keep selected inv w frame logical :
 bounded_state n s ->below n(read_formula_vars inv) ->subperm frame(wperm w) ->
 havoc_heap_meaning selected pred rho(filter keep(h(freeze s)))(wmem w)frame ->
 env_matches rho(gamma(freeze s))(wenv w) ->Forall(fun P=>prop_meaning P rho)(pi(freeze s)) ->
 vc_valid pred nl(HVC 0(freeze(fst(loop_seed keep selected s n)))(tagged_local_frame_goal pred nl(fst(loop_seed keep selected s n))inv)) ->
 subperm logical(wperm w) ->read_source_meaning pred nl rho[]w inv logical ->disjoint logical frame.
Proof.
 intros Bound Bi Sub Shape Env Path VC SubLogical Inv.
 destruct(@loop_seed_same_footprint keep selected pred nl rho s n w frame Bound Sub Shape Env Path)
 as(rho1 & A & Le & Model & Wf & B & Heap).
 apply(VC rho1 w Model logical frame SubLogical); [|exact Heap].
 apply(@read_source_agree inv pred nl rho1 rho[]w logical); [intros x H; apply A,Bi,H|exact Inv].
Qed.
Theorem tagged_loop_frame_vc_valid fuel canonical check table nl rho cert kb kc selected select loc run s w inv guard n log Q final :
 body_keeps_log run ->models(recursive_read_predicates canonical table nl)nl rho s w ->
 (forall next,preserves_log(Q next)) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc run s inv guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 vc_valid(recursive_read_predicates canonical table nl)nl(HVC 0(freeze(fst(loop_seed kb selected s n)))
 (tagged_local_frame_goal(recursive_read_predicates canonical table nl)nl(fst(loop_seed kb selected s n))inv)).
Proof.
 intros Keep Model Qkeep Run Valid.
 unfold exec_tagged_loop_with,tagged_loop_entry_attempts in Run; destruct(loop_seed kb selected s n)as[seed ns]; cbn.
 destruct(@loop_checks_sound(recursive_read_predicates canonical table nl)nl rho s w loc guard
 (fun ll=>tagged_check_framed_with fuel canonical check table nl cert kc run seed inv guard ns ll)
 (fun ll=>tagged_consume_loop_entry fuel canonical check table nl cert kc select s inv guard n ll
 (fun next out logs=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out inv guard next logs Q))log final Model
 ltac:(intros ll v H; apply tagged_consume_loop_entry_keeps; [intros next out logs u Hu; apply tagged_reconstruct_loop_exit_keeps; assumption|exact H])Run Valid)
 as(rb & lb & la & Checked & After & Vb & Va & Recovery & Static).
 eapply tagged_framed_log_has_frame_vc; eassumption.
Qed.
Lemma tagged_empty_cache_exit_base pred nl rho residual before consumed after check selected :
 symbolic_models pred rho(freeze residual)(transfer before consumed) ->hopt(freeze residual)=[] ->wenv after=wenv before ->
 models pred nl rho(havoc_exit_base check selected residual)after.
Proof.
 intros[Heap[Cache[Env Path]]]Empty Environment.
 split; [exists(fun _=>False); split; intros a F; contradiction|].
 split.
 - change(Forall(fun r=>holds_in(resource_meaning pred rho r)after)(filter(cache_away check(pi(freeze residual))(havoc_addresses selected(h(freeze residual))))(hopt(freeze residual)))).
   rewrite Empty; constructor.
 - split; [rewrite Environment; exact Env|]; split; [exact Path|constructor].
Qed.
