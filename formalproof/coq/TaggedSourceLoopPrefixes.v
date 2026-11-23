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
Import ListNotations.
Set Implicit Arguments.
Lemma partitioned_program_body_keeps fuel canonical check table nl cert wu cu specs code body :
 body_keeps_log(fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s body n log Q).
Proof. intros s n log Q Keep v H; apply exec_partitioned_program_keeps_log; assumption. Qed.
Lemma partitioned_program_body_sound fuel canonical check table nl cert wu cu specs code body demand checker impl :
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s body n log Q)
 (partitioned_program_vars specs body)(fun rho w=>program_safe impl rho w body)(fun rho w after=>program_runs impl rho w body after).
Proof.
 intros Interfaces s w rho n log Q final Model Wf Bound Vars Fin Keep Run Valid.
 eapply exec_partitioned_program_sound; eassumption.
Qed.
Lemma partitioned_program_body_agrees specs impl body :
 body_agrees(partitioned_program_vars specs body)(fun rho w=>program_safe impl rho w body)(fun rho w after=>program_runs impl rho w body after).
Proof.
 split.
 - intros rho rho' w Agree Safe; eapply partitioned_safe_agree; eassumption.
 - intros rho rho' w after Agree Run; eapply partitioned_runs_agree; eassumption.
Qed.
Definition tagged_cutpoint pred nl rho invariant guard w := finite_world w /\
  (exists value,cevaluates rho w guard value) /\exists pc,subperm pc(wperm w) /\read_source_meaning pred nl rho [] w invariant pc.

Theorem tagged_framed_cutpoint_with fuel canonical check table nl cert keep run vars safe runs seed ns rho n w invariant guard value pc log final demand checker :
  checker_sound(recursive_read_predicates canonical table nl)nl checker ->nl_footprint_local nl ->nl_demand_sound nl demand ->
  (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
  (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
  source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
  symcheck_sound canonical ->symcheck_sound check ->body_keeps_log run ->body_sound (recursive_read_predicates canonical table nl) nl run vars safe runs ->body_agrees vars safe runs ->
  below n vars ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->finite_world w ->
  seed_realizes (recursive_read_predicates canonical table nl) nl rho n seed ns w ->subperm pc(wperm w) ->read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] w invariant pc ->
  cevaluates rho w guard value ->value<>0 ->
  tagged_check_framed_with fuel canonical check table nl cert keep run seed invariant guard ns log=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] after invariant pc.
Proof.
  intros Checker Local Demand Declarations Coverage Canonical Solver Keep Body[SafeAgree RunsAgree]Bvars Bi Bg Fin[rho1[Agree[Le[Model[Wf Bound]]]]]Sub Inv Guard NZ Run Valid.
  pose proof Model as[[po[Subo Heap]]Rest].
  assert(read_source_meaning (recursive_read_predicates canonical table nl) nl rho1 [] w invariant pc)as I1.
  { apply(@read_source_agree invariant (recursive_read_predicates canonical table nl) nl rho1 rho [] w pc ltac:(intros x H; apply Agree,Bi,H)); exact Inv. }
  assert(cevaluates rho1 w guard value)as G1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
  destruct(@tagged_framed_with_sound fuel canonical check table nl cert keep run vars safe runs seed w rho1 invariant guard value ns po pc log final demand checker
    Checker Local Demand Declarations Coverage Canonical Solver Keep Body(conj SafeAgree RunsAgree)Model Wf Bound(@below_mono n ns _ Le Bvars)Fin
    (@below_mono n ns _ Le Bi)(@below_mono n ns _ Le Bg)Heap Subo I1 Sub G1 NZ Run Valid)as[Safe All].
  split.
  - eapply SafeAgree; [intros z H; apply Agree,Bvars,H|exact Safe].
  - intros after Actual; assert(runs rho1 w after)as A1 by(eapply RunsAgree; [exact(bounded_agreement Bvars Agree)|exact Actual]).
    destruct(All after A1)as[[v Eval][p[Sp Ip]]]; split.
    + exists v; eapply cevaluates_agree; [intros z H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sp|].
      apply(@read_source_agree invariant (recursive_read_predicates canonical table nl) nl rho rho1 [] after p(bounded_agreement Bi Agree)); exact Ip.
Qed.
Theorem tagged_framed_prefixes_with fuel canonical check table nl cert keep run vars safe runs seed ns rho n initial invariant guard log final demand checker :
  checker_sound(recursive_read_predicates canonical table nl)nl checker ->nl_footprint_local nl ->nl_demand_sound nl demand ->
  (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
  (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
  source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
  symcheck_sound canonical ->symcheck_sound check ->body_keeps_log run ->body_sound (recursive_read_predicates canonical table nl) nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  below n vars ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard initial ->
  (forall count reached,body_prefix runs rho guard initial count reached ->seed_realizes (recursive_read_predicates canonical table nl) nl rho n seed ns reached) ->
  tagged_check_framed_with fuel canonical check table nl cert keep run seed invariant guard ns log=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  forall count reached,body_prefix runs rho guard initial count reached ->
    tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard reached /\forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
  intros Checker Local Demand Declarations Coverage Canonical Solver Keep Body Agree Finite Bvars Bi Bg Initial Seeds Run Valid.
  assert(forall count reached,body_prefix runs rho guard initial count reached ->tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard reached ->
    forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached /\
      forall after,runs rho reached after ->(exists value,cevaluates rho after guard value) /\
      exists pc,subperm pc(wperm after) /\read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] after invariant pc)as Step.
  { intros count reached Prefix[Fin[Guard[pc[Sub Inv]]]]value Eval NZ.
    exact(@tagged_framed_cutpoint_with fuel canonical check table nl cert keep run vars safe runs seed ns rho n reached invariant guard value pc log final demand checker
      Checker Local Demand Declarations Coverage Canonical Solver Keep Body Agree Bvars Bi Bg Fin(Seeds count reached Prefix)Sub Inv Eval NZ Run Valid). }
  assert(forall count reached,body_prefix runs rho guard initial count reached ->tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard reached)as InvAll.
  { intros count reached Prefix; induction Prefix; [exact Initial|].
    destruct(Step count before Prefix IHPrefix value H H0)as[Safe All].
    destruct(All after H1)as[Eval Inv]; split; [eapply Finite; [exact(proj1 IHPrefix)|exact H1]|]; auto. }
  intros count reached Prefix; split; [exact(InvAll count reached Prefix)|].
  intros value Eval NZ; exact(proj1(Step count reached Prefix(InvAll count reached Prefix)value Eval NZ)).
Qed.

