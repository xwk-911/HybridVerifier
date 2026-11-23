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
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes
 SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedProgram.


From HybridQCP Require Import BoundReadExpressions.

From HybridQCP Require Import FunctionReturnCleanup ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry ParameterCleanupCPS ParameterSourcePrecondition SourceEntryWorldTransfer.
From HybridQCP Require Import BorrowedParameterEntry.

From HybridQCPWork Require Import ObservedReadPartition ObservedSourceProduction.
(* Original function Require well-formed rule: retain the caller-private
   false heap in BOTH passes, restart resources, inherit only pi and names. *)
Definition well_formed_observed_source fuel canonical check table nl tags s env f n loc log Q :=
 produce_observed_source fuel canonical check table nl tags s env f n loc log(fun _ next out ll=>
 produce_observed_source fuel canonical check table nl tags(with_pi s(pi(freeze out)))env f next loc ll Q).
Lemma well_formed_observed_source_keeps fuel canonical check table nl tags s env f n loc log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(well_formed_observed_source fuel canonical check table nl tags s env f n loc log Q)).
Proof.
 intros Keep; apply produce_observed_source_keeps; intros ignored next out ll; apply produce_observed_source_keeps,Keep.
Qed.
Theorem well_formed_observed_source_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho tags s w env f n remaining borrowed logical loc log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(terms_vars env) ->below n(read_formula_vars f) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags remaining borrowed ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho env)w f logical ->subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 (forall tags next,preserves_log(Q tags next)) ->
 well_formed_observed_source fuel canonical check table nl tags s env f n loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out out_tags observed ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\tagged_access_model(recursive_read_predicates canonical table nl)rho' w out_tags(union_perm logical remaining)observed /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho tags s w env f n remaining borrowed logical loc log Q final
 Model Wf Bound Be Bf Shape Access Meaning Sub Apart Keep Checked Valid.
 set(Tail:=fun(_ :tagged_resources)next out ll=>produce_observed_source fuel canonical check table nl tags(with_pi s(pi(freeze out)))env f next loc ll Q).
 assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply produce_observed_source_keeps,Keep).
 destruct(@produce_observed_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s w tags env f n logical remaining borrowed loc log Tail final Model Wf Bound Be Bf Meaning Shape Access Sub Apart TailKeep Checked Valid)
 as(reads1 & rho1 & n1 & s1 & tags1 & l1 & f1 & Trace1 & A1 & Le1 & B1 & M1 & W1 & Shape1 & Access1 & Tags1 & Next & Vl1 & Vf1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(with_pi s(pi(freeze s1)))w)as Restart.
 { apply replace_pi_models; [apply(@snapshot_agree _ _ rho rho1(freeze s)w(bounded_agreement Bound A1)),Model|exact(proj1(proj2(proj2(proj2 M1))))]. }
 assert(bounded_state n1(with_pi s(pi(freeze s1))))as Br by(apply replace_pi_from_bounded; [exact(@below_mono n n1 _ Le1 Bound)|exact B1]).
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags remaining borrowed)as Ar
 by(eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact A1|exact Access]).
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(terms_denote rho1 env)w f logical)as Mr
 by(eapply read_source_shift; [exact Be|exact Bf|exact A1|exact Meaning]).
 destruct(@produce_observed_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1(with_pi s(pi(freeze s1)))w tags env f n1 logical remaining borrowed loc l1 Q f1 Restart Wf Br
 (@below_mono n n1 _ Le1 Be)(@below_mono n n1 _ Le1 Bf)Mr Shape Ar Sub Apart Keep Next Vf1)
 as(reads2 & rho2 & n2 & s2 & tags2 & l2 & f2 & Trace2 & A2 & Le2 & B2 & M2 & W2 & Shape2 & Access2 & Tags2 & End & Vl2 & Vf2).
 exists rho2,n2,s2,tags2,(observed_read_permission borrowed(union_perm logical(union_perm remaining borrowed))reads2),l2,f2.
 split; [intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt)|]. split; [lia|].
 split; [exact B2|]. split; [exact M2|]. split; [exact W2|]. split; [exact Shape2|]. split; [exact Access2|].
 split; [exact End|]. split; assumption.
Qed.


(* This checker does not receive the caller-private heap. Its theorem protects
   ANY disjoint concrete permission frame, including cells absent from tags. *)
Definition prepare_observed_require fuel canonical check table nl bs env require n loc log Q :=
 well_formed_observed_source fuel canonical check table nl(borrowed_parameter_tags bs n[])(borrowed_parameter_entry bs n[])
 env require(n+length bs)loc log Q.
Lemma prepare_observed_require_keeps fuel canonical check table nl bs env require n loc log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(prepare_observed_require fuel canonical check table nl bs env require n loc log Q)).
Proof. apply well_formed_observed_source_keeps. Qed.
Theorem prepare_observed_require_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho before bs n entry addresses protected logical env require loc log Q final,
 below n(parameter_vars bs) ->below n(terms_vars env) ->below n(read_formula_vars require) ->
 parameters_run rho before bs entry addresses ->subperm protected(wperm before) ->
 (forall x,In x(source_local_names require) ->~In x(map parameter_name bs)) ->
 subperm logical(wperm before) ->disjoint logical protected ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho env)before require logical ->
 (forall tags next,preserves_log(Q tags next)) ->
 prepare_observed_require fuel canonical check table nl bs env require n loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out out_tags owned ll lf,agrees_below n rho rho' /\n+length bs<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out entry /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' entry out_tags owned protected /\
 cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho before bs n entry addresses protected logical env require loc log Q final
 Params Be Bf Actual ProtectedSub Locals LogicalSub Apart Pre Keep Checked Valid.
 pose proof(@recursive_read_predicates_local canonical table nl Local)as PredLocal.
 destruct(@borrowed_parameter_entry_setup(recursive_read_predicates canonical table nl)nl rho before bs n entry addresses[](fun _=>False)
 PredLocal Params ltac:(intros x F; contradiction)Actual ltac:(intros x F; contradiction)ltac:(intros x F; contradiction))
 as(rho1 & parameters & A1 & M1 & W1 & B1 & Access1 & TagsBound & Fresh & Slots).
 assert(disjoint logical(union_perm parameters(fun _=>False)))as Separate.
 { intros x Own[Param|F]; [exact(Fresh x(LogicalSub x Own)Param)|contradiction]. }
 destruct(@source_precondition_after_parameters(recursive_read_predicates canonical table nl)nl demand rho(terms_denote rho env)before bs entry addresses require logical
 PredLocal Demand Actual Locals LogicalSub Pre)as[Meaning Included].
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(terms_denote rho1 env)entry require logical)as Meaning1
 by(eapply read_source_shift; [exact Be|exact Bf|exact A1|exact Meaning]).
 destruct(@well_formed_observed_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1(borrowed_parameter_tags bs n[])(borrowed_parameter_entry bs n[])entry env require(n+length bs)parameters(fun _=>False)logical loc log Q final
 M1 W1 B1(@below_mono n(n+length bs)_ ltac:(lia)Be)(@below_mono n(n+length bs)_ ltac:(lia)Bf)
 (borrowed_parameter_entry_shape bs n[])Access1 Meaning1 Included Separate Keep Checked Valid)
 as(rho2 & next & out & out_tags & observed & ll & lf & A2 & Le2 & B2 & M2 & W2 & Shape2 & Access2 & End & Vl & Vf).
 exists rho2,next,out,out_tags,(union_perm logical parameters),ll,lf.
 split; [intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt)|]. split; [exact Le2|]. split; [exact B2|].
 split; [exact M2|]. split; [exact W2|]. split; [exact Shape2|]. split.
 - exists observed; split; [exact Access2|]. split.
   + intros x[Logical|Param]Private; [exact(Apart x Logical Private)|exact(Fresh x(ProtectedSub x Private)Param)].
   + intros x Own; apply(parameters_permissions Actual x); left; apply ProtectedSub,Own.
 - split.
   + rewrite <-Slots; apply cleanup_slot_values_agree; intros z Member; apply A2,symbolic_parameter_slots_bounded,Member.
   + split; [exact End|]. split; assumption.
Qed.
