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
From HybridQCP Require Import BorrowedAccessWrite.
Definition borrowed_exit_goal pred nl demand tags env f :valuation->world->Prop :=fun rho w=>
 exists logical,read_source_meaning pred(supported_nl nl demand(wperm w))rho(terms_denote rho env)w f logical /\
 forall owned,heap_meaning pred rho(partition_side true tags)(wmem w)owned ->subperm logical owned.
Definition consume_borrowed_source_exit fuel check table nl demand tags cert keep context env f start loc log Q :=
 let '(_,logs):=addcheck context loc(borrowed_exit_goal(recursive_read_predicates check table nl)nl demand tags env f)log in
 consume_tagged_source_exit fuel check table nl cert keep context env f start loc logs Q.
Lemma consume_borrowed_source_exit_keeps fuel check table nl demand tags cert keep context env f start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_borrowed_source_exit fuel check table nl demand tags cert keep context env f start loc log Q)).
Proof. intros Keep v Member; apply consume_tagged_source_exit_keeps; [exact Keep|right; exact Member]. Qed.
Theorem borrowed_source_exit_reflects fuel check table nl demand tags cert keep context env f start loc log Q final rho w :
 models(recursive_read_predicates check table nl)nl rho context w ->preserves_log Q ->
 consume_borrowed_source_exit fuel check table nl demand tags cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->borrowed_exit_goal(recursive_read_predicates check table nl)nl demand tags env f rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze context)(borrowed_exit_goal(recursive_read_predicates check table nl)nl demand tags env f)).
 change(consume_tagged_source_exit fuel check table nl cert keep context env f start loc(vc::log)Q=(true,final))in Run.
 pose proof(@consume_tagged_source_exit_keeps fuel check table nl cert keep context env f start loc(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept]. exact(Valid rho w Model).
Qed.
Theorem borrowed_source_exit_separated fuel check table nl demand tags cert keep context env f start loc log Q final rho w owned borrowed :
 models(recursive_read_predicates check table nl)nl rho context w ->
 tagged_access_model(recursive_read_predicates check table nl)rho w tags owned borrowed ->preserves_log Q ->
 consume_borrowed_source_exit fuel check table nl demand tags cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical owned /\subperm logical(wperm w) /\disjoint logical borrowed /\
 read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm w))rho(terms_denote rho env)w f logical.
Proof.
 intros Model[Owned[Borrowed[Apart Sub]]]Keep Run Valid.
 destruct(@borrowed_source_exit_reflects fuel check table nl demand tags cert keep context env f start loc log Q final rho w Model Keep Run Valid)
 as[logical[Meaning Included]].
 pose proof(Included owned Owned)as Inside.
 exists logical; split; [exact Inside|]. split.
 - intros a Own; apply Sub; left; apply Inside,Own.
 - split; [intros a Own; apply Apart,Inside,Own|exact Meaning].
Qed.
