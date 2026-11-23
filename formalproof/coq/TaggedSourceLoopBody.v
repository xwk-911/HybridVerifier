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
Import ListNotations.
Set Implicit Arguments.
Definition tagged_local_frame_goal pred nl s invariant rho w :=
  forall pc po, subperm pc(wperm w) -> read_source_meaning pred nl rho [] w invariant pc ->
    heap_meaning pred rho(h(freeze s))(wmem w)po -> disjoint pc po.
Definition tagged_check_local_frame pred nl s invariant log (Q:continuation) :=
  let '(out,ll):=addcheck s 0(tagged_local_frame_goal pred nl s invariant)log in Q out ll.
Lemma tagged_check_local_frame_keeps_log pred nl s invariant log Q : preserves_log Q -> forall v,
  In v log -> In v(snd(tagged_check_local_frame pred nl s invariant log Q)).
Proof. intros Keep v H; apply Keep; right; exact H. Qed.
Theorem tagged_check_local_frame_sound pred nl rho s w invariant log Q final :
  models pred nl rho s w -> preserves_log Q -> tagged_check_local_frame pred nl s invariant log Q=(true,final) ->
  log_valid pred nl final -> tagged_local_frame_goal pred nl s invariant rho w.
Proof.
  intros Model Keep Run Valid.
  assert(log_valid pred nl (snd(addcheck s 0(tagged_local_frame_goal pred nl s invariant)log)))as VL.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    pose proof(Keep(fst(addcheck s 0(tagged_local_frame_goal pred nl s invariant)log))
      (snd(addcheck s 0(tagged_local_frame_goal pred nl s invariant)log))v H)as Retained.
    change(tagged_check_local_frame pred nl s invariant log Q=(true,final))in Run.
    unfold tagged_check_local_frame in Run; cbn in Run,Retained; rewrite Run in Retained; exact Retained. }
  exact(@addcheck_log_requires_frozen_goal pred nl s 0(tagged_local_frame_goal pred nl s invariant)log VL rho w Model).
Qed.
Lemma tagged_local_frame_empty_valid pred nl s invariant : h(freeze s)=[] ->
  vc_valid pred nl(HVC 0(freeze s)(tagged_local_frame_goal pred nl s invariant)).
Proof. intros Empty rho w Model pc po Sub Inv Heap; rewrite Empty in Heap; intros a Hc Ho; apply(Heap a Ho). Qed.

Definition tagged_check_body_with fuel canonical check table nl cert keep (run:body_executor) s invariant guard n log :=
  run s n log(fun next out ll=>tagged_check_backedge fuel canonical check table nl cert keep out invariant guard next ll).
Definition tagged_check_guarded_with fuel canonical check table nl cert keep run s invariant guard n log :=
  tagged_well_formed_guarded fuel canonical check table nl s invariant guard n log(fun next out ll=>
    tagged_check_body_with fuel canonical check table nl cert keep run out invariant guard next ll).
Definition tagged_check_framed_with fuel canonical check table nl cert keep run s invariant guard n log :=
  tagged_check_local_frame (recursive_read_predicates canonical table nl) nl s invariant log(fun seed ll=>
    tagged_check_guarded_with fuel canonical check table nl cert keep run seed invariant guard n ll).
Lemma tagged_body_with_keeps_log fuel canonical check table nl cert keep run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(tagged_check_body_with fuel canonical check table nl cert keep run s invariant guard n log)).
Proof. intros Keep H; apply Keep; [intros next out ll vc Member; apply tagged_check_backedge_keeps,Member|exact H]. Qed.
Lemma tagged_guarded_with_keeps_log fuel canonical check table nl cert keep run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(tagged_check_guarded_with fuel canonical check table nl cert keep run s invariant guard n log)).
Proof. intros Keep; apply tagged_well_formed_guarded_keeps; intros next out ll vc H; apply tagged_body_with_keeps_log; assumption. Qed.
Lemma tagged_framed_with_keeps_log fuel canonical check table nl cert keep run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(tagged_check_framed_with fuel canonical check table nl cert keep run s invariant guard n log)).
Proof. intros Keep; apply tagged_check_local_frame_keeps_log; intros seed ll vc H; apply tagged_guarded_with_keeps_log; assumption. Qed.
Theorem tagged_body_with_sound fuel canonical check table nl cert keep run vars safe runs s w rho invariant guard n log final :
  symcheck_sound canonical ->symcheck_sound check ->body_sound (recursive_read_predicates canonical table nl) nl run vars safe runs ->
  models (recursive_read_predicates canonical table nl) nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
  tagged_check_body_with fuel canonical check table nl cert keep run s invariant guard n log=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] after invariant pc.
Proof.
  intros Canonical Solver Body Model Wf Bound Bvars Fin Bi Bg Run Valid.
  destruct(Body s w rho n log(fun next out ll=>tagged_check_backedge fuel canonical check table nl cert keep out invariant guard next ll)final
    Model Wf Bound Bvars Fin ltac:(intros next out ll v H; apply tagged_check_backedge_keeps,H)Run Valid)as[Safe All].
  split; [exact Safe|]. intros after Actual.
  destruct(All after Actual)as[rho1[next[out[ll[lf[Agree[Le[Mo[Wo[Bo[Next[Vl Vf]]]]]]]]]]]].
  destruct(@tagged_check_backedge_sound fuel canonical check table nl cert keep rho1 out after invariant guard next ll lf
    Canonical Solver Mo Wo Bo(@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Next Vf)as[[value Guard][pc[Sub Inv]]].
  split.
  - exists value; eapply cevaluates_agree; [|exact Guard]. intros x H; apply Agree,Bg,H.
  - exists pc; split; [exact Sub|].
    apply(@read_source_agree invariant (recursive_read_predicates canonical table nl) nl rho rho1 [] after pc(bounded_agreement Bi Agree)); exact Inv.
Qed.
Theorem tagged_guarded_with_sound fuel canonical check table nl cert keep run vars safe runs s w rho invariant guard value n po pc log final demand checker :
  checker_sound(recursive_read_predicates canonical table nl)nl checker ->nl_footprint_local nl ->nl_demand_sound nl demand ->
  (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
  (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
  source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
  symcheck_sound canonical ->symcheck_sound check ->body_keeps_log run ->body_sound (recursive_read_predicates canonical table nl) nl run vars safe runs ->body_agrees vars safe runs ->
  models (recursive_read_predicates canonical table nl) nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
  heap_meaning (recursive_read_predicates canonical table nl) rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] w invariant pc ->subperm pc(wperm w) ->disjoint pc po ->
  cevaluates rho w guard value ->value<>0 ->
  tagged_check_guarded_with fuel canonical check table nl cert keep run s invariant guard n log=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] after invariant pc.
Proof.
  intros Checker Local Demand Declarations Coverage Canonical Solver Keep Body[SafeAgree RunsAgree]Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc D Guard NZ Run Valid.
  destruct(@tagged_well_formed_guarded_sound fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage rho s w invariant guard value n po pc log
    (fun next out ll=>tagged_check_body_with fuel canonical check table nl cert keep run out invariant guard next ll)final
    Model Wf Bound Bi Bg Heap Subo Inv Subc D Guard NZ
    ltac:(intros next out ll v H; apply tagged_body_with_keeps_log; assumption)Run Valid)
    as[rho1[next[out[ll[lf[Agree[Le[Bo[Mo[Wo[Next[Vl Vf]]]]]]]]]]]].
  destruct(@tagged_body_with_sound fuel canonical check table nl cert keep run vars safe runs out w rho1 invariant guard next ll lf
    Canonical Solver Body Mo Wo Bo(@below_mono n next _ Le Bvars)Fin
    (@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Next Vf)as[Safe All].
  split.
  - eapply SafeAgree; [intros x H; apply Agree,Bvars,H|exact Safe].
  - intros after Actual; assert(runs rho1 w after)as Actual1.
    { eapply RunsAgree; [exact(bounded_agreement Bvars Agree)|exact Actual]. }
    destruct(All after Actual1)as[[v Eval][p[Sub Target]]]; split.
    + exists v; eapply cevaluates_agree; [intros x H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sub|].
      apply(@read_source_agree invariant (recursive_read_predicates canonical table nl) nl rho rho1 [] after p(bounded_agreement Bi Agree)); exact Target.
Qed.
Theorem tagged_framed_with_sound fuel canonical check table nl cert keep run vars safe runs s w rho invariant guard value n po pc log final demand checker :
  checker_sound(recursive_read_predicates canonical table nl)nl checker ->nl_footprint_local nl ->nl_demand_sound nl demand ->
  (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
  (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
  source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
  symcheck_sound canonical ->symcheck_sound check ->body_keeps_log run ->body_sound (recursive_read_predicates canonical table nl) nl run vars safe runs ->body_agrees vars safe runs ->
  models (recursive_read_predicates canonical table nl) nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
  heap_meaning (recursive_read_predicates canonical table nl) rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] w invariant pc ->subperm pc(wperm w) ->
  cevaluates rho w guard value ->value<>0 ->
  tagged_check_framed_with fuel canonical check table nl cert keep run s invariant guard n log=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] after invariant pc.
Proof.
  intros Checker Local Demand Declarations Coverage Canonical Solver Keep Body Agree Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc Guard NZ Run Valid.
  assert(tagged_local_frame_goal (recursive_read_predicates canonical table nl) nl s invariant rho w)as Frame.
  { eapply(@tagged_check_local_frame_sound (recursive_read_predicates canonical table nl) nl rho s w invariant log
      (fun seed ll=>tagged_check_guarded_with fuel canonical check table nl cert keep run seed invariant guard n ll)final).
    - exact Model.
    - intros seed ll v H; apply tagged_guarded_with_keeps_log; assumption.
    - exact Run.
    - exact Valid. }
  unfold tagged_check_framed_with,tagged_check_local_frame in Run; cbn[addcheck]in Run.
  exact(@tagged_guarded_with_sound fuel canonical check table nl cert keep run vars safe runs
    (State(freeze s)(HVC 0(freeze s)(tagged_local_frame_goal (recursive_read_predicates canonical table nl) nl s invariant)::vcs s))w rho invariant guard value n po pc
    (HVC 0(freeze s)(tagged_local_frame_goal (recursive_read_predicates canonical table nl) nl s invariant)::log)final demand checker
    Checker Local Demand Declarations Coverage Canonical Solver Keep Body Agree Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc(Frame pc po Subc Inv Heap)Guard NZ Run Valid).
Qed.

