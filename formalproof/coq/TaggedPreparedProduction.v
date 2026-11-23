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
Import ListNotations.
Set Implicit Arguments.
Definition prepared_production_formula c origin (pair:tagged_path) :=open_seeded_path c(read_seed_parameters c origin)(fst pair).
Definition prepared_production_bound start c origin pair :=Nat.max start
 (S(fold_right Nat.max 0(snapshot_vars(freeze(refined_context(fst pair)))++hformula_vars(prepared_production_formula c origin pair)))).
Lemma prepared_production_bounds start c origin pair :
 start<=prepared_production_bound start c origin pair /\
 bounded_state(prepared_production_bound start c origin pair)(refined_context(fst pair)) /\
 below(prepared_production_bound start c origin pair)(hformula_vars(prepared_production_formula c origin pair)).
Proof.
 split; [apply Nat.le_max_l|].
 assert(forall x,In x(snapshot_vars(freeze(refined_context(fst pair)))++hformula_vars(prepared_production_formula c origin pair)) ->
 x<prepared_production_bound start c origin pair)as Bound.
 { intros x Member; pose proof(symbol_below_maximum _ _ Member).
   unfold prepared_production_bound; pose proof(Nat.le_max_r start(S(fold_right Nat.max 0
   (snapshot_vars(freeze(refined_context(fst pair)))++hformula_vars(prepared_production_formula c origin pair))))); lia. }
 split; intros x Member; apply Bound,in_or_app; auto.
Qed.
Definition produce_prepared_tagged_path check start c origin pair log Q :=
 produce_mixed check(clear_ordinary_context(refined_context(fst pair)))(prepared_production_formula c origin pair)
 (prepared_production_bound start c origin pair)log Q.
Lemma produce_prepared_tagged_path_keeps check start c origin pair log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(produce_prepared_tagged_path check start c origin pair log Q)).
Proof. apply produce_mixed_keeps_log. Qed.
Theorem produce_prepared_tagged_path_sound pred nl rho check start c origin pair log Q final w values reads logical private total :
 symcheck_sound check ->tagged_argument_path_model pred nl rho w values reads logical private total pair ->
 heap_wf(freeze(refined_context(fst pair))) ->seeded_case_checks nl rho w c origin(fst pair) ->
 subperm total(wperm w) ->(forall next,preserves_log(Q next)) ->
 produce_prepared_tagged_path check start c origin pair log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)(trace_footprint total reads) /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Result Wf Tests Sub Keep Run Valid.
 destruct pair as[path tags]; cbn in Result.
 destruct Result as(PathTests & Model & Values & Heap & Seen & Shape & Logical & Private & Apart & Join).
 destruct(@prepared_production_bounds start c origin(path,tags))as[Le[State FormulaBound]].
 assert(subperm(trace_footprint total reads)(wperm w))as Owned by(eapply visible_trace_subperm; eassumption).
 assert(mixed_meaning pred nl rho[]w(prepared_production_formula c origin(path,tags))(trace_footprint total reads))as Formula.
 { apply open_seeded_path_meaning; split; [exact Heap|exact Tests]. }
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context(refined_context path))w
 (prepared_production_formula c origin(path,tags))(prepared_production_bound start c origin(path,tags))
 (fun _=>False)(trace_footprint total reads)log Q final Sound(clear_ordinary_context_model Model)Wf
 (clear_ordinary_context_bounded State)FormulaBound ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 Formula Owned ltac:(intros x H F; contradiction)Keep Run Valid)
 as(rho' & next & out & pout & ll & lf & Agree & Next & Bound & Out & OutWf & OutHeap & OutJoin & QRun & VL & VF).
 exists rho',next,out,ll,lf; split; [intros x Lt; apply Agree; lia|]; split; [lia|]; split; [exact Bound|];
 split; [exact Out|]; split; [exact OutWf|]; split.
 - eapply heap_footprint_equivalent; [|exact OutHeap]. intro x; specialize(OutJoin x); tauto.
 - split; [exact QRun|]; split; assumption.
Qed.
