From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import AutomaticSeededProduction.
Import ListNotations.
Set Implicit Arguments.
(* Function exit discards the residual proof heap. The certificate is frozen
   BEFORE clearing it; preparation uses a disposable, empty ordinary context. *)
From HybridQCP Require Import CertifiedTaggedSourceExit ReadSourceWorldExtension PredicateFormulaLocality MemoryFrame.
Definition world_without_permission w(frame:permission) :=World(wmem w)(fun a=>wperm w a /\~frame a)(wenv w).
Lemma without_permission_extension w frame :read_world_extension(world_without_permission w frame)w.
Proof. split; [intros a[Own Outside]; exact Own|]. split; [intros a Own; reflexivity|intros x a Binding; exact Binding]. Qed.
Theorem consume_tagged_source_exit_separated fuel check table nl cert keep context env f start loc log Q final rho w frame :
 symcheck_sound check ->predicates_local(recursive_read_predicates check table nl) ->
 models(recursive_read_predicates check table nl)nl rho context(world_without_permission w frame) ->
 nl_world_preserved nl(world_without_permission w frame)w ->
 bounded_state start context ->below start(terms_vars env) ->below start(read_formula_vars f) ->preserves_log Q ->
 consume_tagged_source_exit fuel check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical(wperm w) /\disjoint logical frame /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical.
Proof.
 intros Sound Local Model NL State Env Vars Keep Run Valid.
 destruct(@consume_tagged_source_exit_reflects fuel check table nl cert keep context env f start loc log Q final rho(world_without_permission w frame)
 Sound Model State Env Vars Keep Run Valid)as[logical[Sub Meaning]].
 exists logical; split; [intros a Own; exact(proj1(Sub a Own))|]. split.
 - intros a Own Frame; exact(proj2(Sub a Own)Frame).
 - eapply read_source_world_extension; [exact Local|apply without_permission_extension|exact NL|exact Sub|exact Meaning].
Qed.
