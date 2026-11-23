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
From HybridQCP Require Import BorrowedCallPartition BorrowedCallResume MemoryFrame WriteBounds HybridCallBoundary PartitionedTaggedSource.
From HybridQCP Require Import BorrowedSourceProduction.
From HybridQCP Require Import ReturnCall TemplateCall CallBounds Expressions.
From HybridQCP Require Import BorrowedContractCall BorrowedPreparedReturnWrite.
From HybridQCP Require Import FreshCall.
From HybridQCP Require Import BorrowedSourceReturnCall.
From HybridQCP Require Import CallArguments SupportedSourceExit ConditionalEval.
From HybridQCP Require Import BorrowedArguments BorrowedFreshSourceCall BorrowedSourceCallSound SourceEntryWorldTransfer.
From HybridQCP Require Import ObservedFreshCall.

(* The logical footprint and its supported NL branch are the SAME witness.
   A call must produce this certificate for its actual retained frame. *)
Definition observed_supported_partial_contract pred nl demand(impl:function_semantics)fn pre post :=
 forall rho values before logical private value middle,
 subperm logical(wperm before) ->subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical ->
 impl fn values before value middle ->
 protected_call_effect before private middle /\exists returned,
 read_source_meaning pred nl rho(value::values)middle post returned /\subperm returned(wperm middle) /\disjoint returned private.
Lemma borrowed_contract_implies_supported_contract pred nl demand impl fn pre post :
 predicates_local pred ->nl_demand_sound nl demand ->borrowed_source_partial_contract pred nl demand impl fn pre post ->
 observed_supported_partial_contract pred nl demand impl fn pre post.
Proof.
 intros Local Demand Contract rho values before logical private value middle LogicalSub PrivateSub Apart Supported Actual.
 assert(read_source_meaning pred nl rho values before pre logical)as Plain.
 { eapply supported_source_world_transfer; [exact Local|exact Demand| |exact LogicalSub|exact Supported].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding]. }
 eapply Contract; [exact LogicalSub|exact PrivateSub|exact Apart|exact Plain|exists logical; auto|exact Actual].
Qed.
Definition observed_call_frame_goal pred nl demand original retained env pre :valuation->world->Prop :=fun rho w=>
 forall owned seen remaining,
 tagged_access_model pred rho w original owned seen ->tagged_access_model pred rho w retained remaining seen ->
 exists logical,subperm logical owned /\disjoint logical(union_perm remaining seen) /\
 read_source_meaning pred(supported_nl nl demand(wperm w))rho(terms_denote rho env)w pre logical.
Definition check_observed_call_frame pred nl demand original retained before env pre loc log(Q:continuation) :=
 let '(checked,logs):=addcheck before loc(observed_call_frame_goal pred nl demand original retained env pre)log in Q checked logs.
Lemma check_observed_call_frame_keeps pred nl demand original retained before env pre loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(check_observed_call_frame pred nl demand original retained before env pre loc log Q)).
Proof. intros Keep v Member; apply Keep; right; exact Member. Qed.
Lemma check_observed_call_frame_certifies pred nl demand original retained before env pre loc log Q final rho w :
 models pred nl rho before w ->preserves_log Q ->
 check_observed_call_frame pred nl demand original retained before env pre loc log Q=(true,final) ->log_valid pred nl final ->
 observed_call_frame_goal pred nl demand original retained env pre rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze before)(observed_call_frame_goal pred nl demand original retained env pre)).
 change(Q(State(freeze before)(vc::vcs before))(vc::log)=(true,final))in Run.
 pose proof(Keep(State(freeze before)(vc::vcs before))(vc::log)vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member; apply Forall_forall with(x:=vc)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem supported_call_frame_contract pred nl demand impl fn pre post rho before after values original retained owned seen remaining protected value post_values :
 observed_supported_partial_contract pred nl demand impl fn pre post ->
 tagged_access_model pred rho before original owned seen ->tagged_access_model pred rho before retained remaining seen ->
 disjoint owned protected ->subperm protected(wperm before) ->
 observed_call_frame_goal pred nl demand original retained(map Lit values)pre rho before ->
 impl fn values before value after ->post_values=value::values ->
 protected_call_effect before(union_perm(union_perm remaining seen)protected)after /\
 exists returned,read_source_meaning pred nl rho post_values after post returned /\
 subperm returned(wperm after) /\disjoint returned(union_perm(union_perm remaining seen)protected).
Proof.
 intros Contract Original Retained Apart ProtectedSub Goal Actual Values; subst post_values.
 destruct(Goal owned seen remaining Original Retained)as[logical[Inside[Separate Supported]]].
 assert(terms_denote rho(map Lit values)=values)as Arguments by(unfold terms_denote; rewrite map_map; cbn; apply map_id).
 rewrite Arguments in Supported.
 eapply Contract; [| | |exact Supported|exact Actual].
 - intros x Own; apply(proj2(proj2(proj2 Original))); left; apply Inside,Own.
 - intros x[Frame|Private]; [apply(proj2(proj2(proj2 Retained))),Frame|apply ProtectedSub,Private].
 - intros x Own[Frame|Private]; [exact(Separate x Own Frame)|exact(Apart x(Inside x Own)Private)].
Qed.
