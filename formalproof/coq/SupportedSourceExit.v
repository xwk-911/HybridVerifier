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
From HybridQCP Require Import CertifiedTaggedSourceExit SourceEntryWorldTransfer MemoryFrame.
From HybridQCP Require Import SeparatedSourceExit.
Definition supported_exit_goal pred nl demand env f :valuation->world->Prop :=fun rho w=>
 exists logical,subperm logical(wperm w) /\
 read_source_meaning pred(supported_nl nl demand(wperm w))rho(terms_denote rho env)w f logical.
Definition consume_supported_source_exit fuel check table nl demand cert keep context env f start loc log Q :=
 let '(_,logs):=addcheck context loc(supported_exit_goal(recursive_read_predicates check table nl)nl demand env f)log in
 consume_tagged_source_exit fuel check table nl cert keep context env f start loc logs Q.
Lemma consume_supported_source_exit_keeps fuel check table nl demand cert keep context env f start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_supported_source_exit fuel check table nl demand cert keep context env f start loc log Q)).
Proof. intros Keep v Member; apply consume_tagged_source_exit_keeps; [exact Keep|right; exact Member]. Qed.
Theorem supported_source_exit_reflects fuel check table nl demand cert keep context env f start loc log Q final rho w :
 models(recursive_read_predicates check table nl)nl rho context w ->preserves_log Q ->
 consume_supported_source_exit fuel check table nl demand cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->supported_exit_goal(recursive_read_predicates check table nl)nl demand env f rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates check table nl)nl demand env f)).
 change(consume_tagged_source_exit fuel check table nl cert keep context env f start loc(vc::log)Q=(true,final))in Run.
 pose proof(@consume_tagged_source_exit_keeps fuel check table nl cert keep context env f start loc(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept].
 exact(Valid rho w Model).
Qed.
Theorem supported_source_exit_separated fuel check table nl demand cert keep context env f start loc log Q final rho w frame :
 predicates_local(recursive_read_predicates check table nl) ->nl_demand_sound nl demand ->
 models(recursive_read_predicates check table nl)nl rho context(world_without_permission w frame) ->preserves_log Q ->
 consume_supported_source_exit fuel check table nl demand cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical(wperm w) /\disjoint logical frame /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(terms_denote rho env)w f logical.
Proof.
 intros Local Demand Model Keep Run Valid.
 destruct(@supported_source_exit_reflects fuel check table nl demand cert keep context env f start loc log Q final rho(world_without_permission w frame)
 Model Keep Run Valid)as[logical[Sub Meaning]].
 exists logical; split; [intros a Own; exact(proj1(Sub a Own))|]. split.
 - intros a Own Frame; exact(proj2(Sub a Own)Frame).
 - eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Meaning].
   split; [intros a[Own Outside]; exact Own|]. split; [intros a Own; reflexivity|].
   intros x Member a Binding; exact Binding.
Qed.
