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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedProduction.
From HybridQCP Require Import TaggedReadPartition TaggedRecursiveArguments TaggedPreparedConsume CheckedArgumentExposure TracedReadReflection ReadTraceDeterminism BoundReadExpressions ReadArguments ArgumentCoverage ExposedArgumentFootprint RefiningDelta.
From HybridQCPWork Require Import ObservedReadPartition.
Theorem refining_arguments_observed_partition pred nl rho rho' check s w tags env es n path values reads logical private total :
 symcheck_sound check ->map snd tags=h(freeze s) ->bounded_state n s ->agrees_below n rho rho' ->
 below n(terms_vars env) ->below n(arguments_vars es) ->argument_reads rho env w es values reads ->
 trace_addresses_exposed rho(h(freeze s))total reads ->
 In path(expand_refining_arguments check s env es n) ->refined_arguments_hold rho' path ->
 models pred nl rho'(refined_context path)w ->trace_addresses_visible rho'(h(freeze(refined_context path)))reads ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->disjoint logical private ->joins logical private total ->
 observed_path_partition pred rho' w logical private total reads s
 (path,read_result_tags tags(h(freeze(refined_context path)))).
Proof.
 intros Sound Shape Bound Agree Env Vars Trace Exposure Member Tests Model Seen L P D J.
 destruct(@refining_arguments_traced_reflect es pred nl rho' check s w env n path Sound Member Tests Model)as[actual[Actual Origin]].
 pose proof(@argument_reads_agree rho env w es values reads Trace n rho' Env Vars Agree)as Trace'.
 destruct(@argument_reads_deterministic rho' env w es values reads Trace' _ _ Actual)as[Value Equal]; subst actual.
 destruct(proj1 Model)as[observed[Sub Heap]].
 unfold observed_path_partition; rewrite observed_argument_tags_shape by exact Shape; cbn; rewrite <-Shape.
 eapply observed_read_partition; [rewrite Shape; exact Origin|rewrite Shape; eapply refining_arguments_delta_initialized; exact Member| |exact Seen| | |exact D|exact J|exact Heap].
 - rewrite Shape; intros x Read Own; eapply visible_address_agree; [apply bound_h,Bound|exact Agree|apply Exposure; assumption].
 - apply(@heap_agree pred rho rho' _ (bounded_agreement (@partition_side_bounded n tags true
     (eq_ind_r (fun hs=>below n(flat_map resource_vars hs))(bound_h Bound) Shape)) Agree)),L.
 - apply(@heap_agree pred rho rho' _ (bounded_agreement (@partition_side_bounded n tags false
     (eq_ind_r (fun hs=>below n(flat_map resource_vars hs))(bound_h Bound) Shape)) Agree)),P.
Qed.

Theorem checked_arguments_observed_partition pred nl rho check s w tags env es start logical private total values reads loc log Q final :
 symcheck_sound check ->models pred nl rho s w ->bounded_state start s ->map snd tags=h(freeze s) ->
 below start(terms_vars env) ->below start(arguments_vars es) ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->disjoint logical private ->joins logical private total ->
 subperm total(wperm w) ->argument_reads rho env w es values reads ->
 preserves_log Q ->check_argument_exposure pred s env es loc log Q=(true,final) ->log_valid pred nl final ->
 exists out ll rho' path,freeze out=freeze s /\Q out ll=(true,final) /\log_valid pred nl ll /\
 agrees_below start rho rho' /\In path(expand_refining_arguments check out env es start) /\
 tagged_argument_path_model pred nl rho' w values reads logical private total
 (path,read_result_tags tags(h(freeze(refined_context path)))) /\
 observed_path_partition pred rho' w logical private total reads out
 (path,read_result_tags tags(h(freeze(refined_context path)))).
Proof.
 intros Sound Model Bound Shape Env Vars L P D J Sub Trace Keep Run Valid.
 assert(heap_meaning pred rho(h(freeze s))(wmem w)total)as Heap by(rewrite <-Shape; eapply partition_heap_join; eassumption).
 destruct(@check_argument_exposure_sound pred nl rho s w env es loc log Q final Model Keep Run Valid)
 as[out[ll[Freeze[[Locals Coverage][Step Input]]]]].
 destruct(@exposed_arguments_fixed_partition es pred nl rho check out w tags env start values reads logical private total Sound
 ltac:(unfold models; rewrite Freeze; exact Model)ltac:(unfold bounded_state; rewrite Freeze; exact Bound)
 ltac:(rewrite Freeze; exact Shape)Env Vars
 ltac:(rewrite Freeze; exact(Coverage total values reads Heap Trace))ltac:(rewrite Freeze; exact Locals)Trace L P D J Sub)
 as[rho'[path[Agree[Member[Tests[Out[Values[Exact[Seen Rest]]]]]]]]].
 exists out,ll,rho',path; split; [exact Freeze|]. split; [exact Step|]. split; [exact Input|]. split; [exact Agree|]. split; [exact Member|]. split.
 - split; [exact Tests|]. split; [exact Out|]. split; [exact Values|]. split; [exact Exact|]. split; [exact Seen|exact Rest].
 - eapply refining_arguments_observed_partition;
   [exact Sound|rewrite Freeze; exact Shape|unfold bounded_state; rewrite Freeze; exact Bound|exact Agree|exact Env|exact Vars|exact Trace|
   rewrite Freeze; exact(Coverage total values reads Heap Trace)|exact Member|exact Tests|exact Out|exact Seen|exact L|exact P|exact D|exact J].
Qed.
