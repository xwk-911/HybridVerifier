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
Import ListNotations.
Set Implicit Arguments.
(* Original well-formed rule: restart from the original resource state,
   carrying only the first production's path conditions and fresh supply. *)
Definition well_formed_tagged_source fuel canonical check table nl s env f n loc log (Q:nat->continuation) :=
 produce_tagged_source fuel canonical check table nl s env f n loc log(fun next out ll=>
 produce_tagged_source fuel canonical check table nl(with_pi s(pi(freeze out)))env f next loc ll Q).
Lemma well_formed_tagged_source_keeps fuel canonical check table nl s env f n loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(well_formed_tagged_source fuel canonical check table nl s env f n loc log Q)).
Proof.
 intros Keep; apply produce_tagged_source_keeps; intros next out ll; apply produce_tagged_source_keeps,Keep.
Qed.
Theorem well_formed_tagged_source_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w env f n logical private loc log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(terms_vars env) ->below n(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(map(denote rho)env)w f logical ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem w)private ->subperm private(wperm w) ->
 subperm logical(wperm w) ->disjoint logical private ->
 (forall next,preserves_log(Q next)) ->
 well_formed_tagged_source fuel canonical check table nl s env f n loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\heap_wf(freeze out) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Declarations Coverage rho s w env f n logical private loc log Q final
 Model Wf Bs Be Bf Meaning Heap Subo Subc D Keep Run Valid.
 set(Tail:=fun next out ll=>produce_tagged_source fuel canonical check table nl(with_pi s(pi(freeze out)))env f next loc ll Q).
 assert(forall next,preserves_log(Tail next))as KT.
 { intros next out ll; apply produce_tagged_source_keeps,Keep. }
 destruct(@produce_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho s w env f n logical private loc log Tail final Model Wf Bs Be Bf Meaning Heap Subo Subc D KT Run Valid)
 as(reads & rho1 & n1 & s1 & l1 & f1 & Trace & A1 & Le1 & B1 & M1 & W1 & H1 & Next & Vl1 & Vf1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(with_pi s(pi(freeze s1)))w)as Restart.
 { apply replace_pi_models.
 - apply(@snapshot_agree(recursive_read_predicates canonical table nl)nl rho rho1(freeze s)w(bounded_agreement Bs A1)); exact Model.
 - exact(proj1(proj2(proj2(proj2 M1)))). }
 assert(bounded_state n1(with_pi s(pi(freeze s1))))as Br.
 { apply replace_pi_from_bounded; [exact(@below_mono n n1 _ Le1 Bs)|exact B1]. }
 assert(heap_meaning(recursive_read_predicates canonical table nl)rho1(h(freeze s))(wmem w)private)as Hr.
 { apply(@heap_agree(recursive_read_predicates canonical table nl)rho rho1(h(freeze s))(bounded_agreement(bound_h Bs)A1)); exact Heap. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(map(denote rho1)env)w f logical)as Ir.
 { change(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(terms_denote rho1 env)w f logical).
 rewrite <-(@terms_agree rho rho1 env(bounded_agreement Be A1)).
 apply(@read_source_agree f(recursive_read_predicates canonical table nl)nl rho1 rho(terms_denote rho env)w logical).
 - intros x H; apply A1,Bf,H.
 - exact Meaning. }
 destruct(@produce_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho1(with_pi s(pi(freeze s1)))w env f n1 logical private loc l1 Q f1 Restart Wf Br
 (@below_mono n n1 _ Le1 Be)(@below_mono n n1 _ Le1 Bf)Ir Hr Subo Subc D Keep Next Vf1)
 as(reads2 & rho2 & n2 & s2 & l2 & f2 & Trace2 & A2 & Le2 & B2 & M2 & W2 & H2 & End & Vl2 & Vf2).
 exists rho2,n2,s2,l2,f2; split; [intros x H; rewrite A2; [apply A1,H|lia]|]; split; [lia|tauto].
Qed.
