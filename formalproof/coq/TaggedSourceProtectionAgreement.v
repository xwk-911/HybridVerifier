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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceCall.

From HybridQCP Require Import PartitionedSourceProgram PartitionedSourceEffectAnalysis TaggedSourceTree TaggedSourceTreeAnalysis EffectAnalysis AssignmentCPS.
Lemma partitioned_call_hint_vars p :forall specs fn es z,
 In(CallSite fn es)(effect_hints p) ->
 In z(flat_map cexpr_vars es++read_formula_vars(ps_requires(specs fn))) ->
 In z(partitioned_program_vars specs p).
Proof.
 induction p as[|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb]; intros specs f args z Site Vars; cbn in Site|-*.
 - contradiction.
 - destruct l; destruct Site as[Bad|[]]; discriminate.
 - destruct Site as[Eq|[Bad|[]]]; [inversion Eq; subst|discriminate].
   apply in_app_iff in Vars as[V|V]; repeat rewrite in_app_iff; auto.
 - apply in_app_iff in Site as[A|B]; apply in_or_app; [left; eapply IHa|right; eapply IHb]; eassumption.
 - apply in_app_iff in Site as[A|B]; apply in_or_app; right; apply in_or_app; [left; eapply IHa|right; eapply IHb]; eassumption.
Qed.
Theorem partitioned_owned_calls_protect_agree p pred nl specs rho rho1 env a :
 agree_on(partitioned_program_vars specs p)rho rho1 ->
 partitioned_owned_calls_protect pred nl specs rho env(effect_hints p)a ->
 partitioned_owned_calls_protect pred nl specs rho1 env(effect_hints p)a.
Proof.
 intros Agree Protect fn es values before consumed kind Site Env Args Sub[Kind Pre]Own.
 assert(agree_on(flat_map cexpr_vars es++read_formula_vars(ps_requires(specs fn)))rho rho1)as A.
 { intros z Member; apply Agree; eapply partitioned_call_hint_vars; eassumption. }
 eapply Protect; [exact Site|exact Env| |exact Sub| |exact Own].
 - eapply arguments_evaluate_agree; [|exact Args]. intros z Member; symmetry; apply A,in_or_app; auto.
 - split; [exact Kind|]. apply(@read_source_agree(ps_requires(specs fn))pred nl rho rho1 values before consumed); [|exact Pre].
   intros z Member; apply A,in_or_app; auto.
Qed.
Theorem tagged_tree_call_protection_agree body :forall pred nl specs rho rho1 env a,
 agree_on(tagged_tree_vars specs body)rho rho1 ->
 tagged_tree_call_protection pred nl specs rho env a body ->tagged_tree_call_protection pred nl specs rho1 env a body.
Proof.
 induction body as[p|b IHb c IHc|g b IHb c IHc|loc x T b IH|loc inv g b IH|loc lhs rhs select upd];
 intros pred nl specs rho rho1 env a Agree Protect; cbn in Agree,Protect|-*.
 - eapply partitioned_owned_calls_protect_agree; eassumption.
 - destruct Protect as[B C]; split; [eapply IHb|eapply IHc]; try eassumption; intros z Member; apply Agree,in_or_app; auto.
 - destruct Protect as[B C]; split; [eapply IHb|eapply IHc]; try eassumption; intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
 - intros address Different; eapply IH; [exact Agree|apply Protect,Different].
 - eapply IH; [|exact Protect]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
 - exact I.
Qed.
