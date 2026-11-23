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
From HybridQCPWork Require Import ObservedLoopGuard.

(* Original well-formed rule, including the guard: the second pass restarts
   from the ORIGINAL resource/tag state and inherits only path conditions and
   the fresh supply. First-pass resources are not duplicated or discarded
   from the global VC log. *)
Definition observed_well_formed_guarded fuel canonical check table nl tags s invariant guard n log Q :=
 observed_produce_guarded fuel canonical check table nl tags s invariant guard n log(fun _ next out ll=>
 observed_produce_guarded fuel canonical check table nl tags(with_pi s(pi(freeze out)))invariant guard next ll Q).
Lemma observed_well_formed_guarded_keeps fuel canonical check table nl tags s invariant guard n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(observed_well_formed_guarded fuel canonical check table nl tags s invariant guard n log Q)).
Proof.
 intros Keep; apply observed_produce_guarded_keeps; intros ignored next out ll; apply observed_produce_guarded_keeps,Keep.
Qed.
Theorem observed_well_formed_guarded_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho tags s w invariant guard value n remaining borrowed logical log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags remaining borrowed ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 cevaluates rho w guard value ->value<>0 ->(forall tags next,preserves_log(Q tags next)) ->
 observed_well_formed_guarded fuel canonical check table nl tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out out_tags observed ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\tagged_access_model(recursive_read_predicates canonical table nl)rho' w out_tags(union_perm logical remaining)observed /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho tags s w invariant guard value n remaining borrowed logical log Q final
 Model Wf Bound Bi Bg Shape Access Inv Sub Apart Eval Nonzero Keep Checked Valid.
 set(Tail:=fun (_:tagged_resources) next out ll=>observed_produce_guarded fuel canonical check table nl tags(with_pi s(pi(freeze out)))invariant guard next ll Q).
 assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply observed_produce_guarded_keeps,Keep).
 destruct(@observed_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho tags s w invariant guard value n remaining borrowed logical log Tail final Model Wf Bound Bi Bg Shape Access Inv Sub Apart Eval Nonzero TailKeep Checked Valid)
 as(rho1 & n1 & s1 & tags1 & owned1 & l1 & f1 & A1 & Le1 & B1 & M1 & W1 & Shape1 & Access1 & Next & Vl1 & Vf1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(with_pi s(pi(freeze s1)))w)as Restart.
 { apply replace_pi_models.
   - apply(@snapshot_agree _ _ rho rho1(freeze s)w(bounded_agreement Bound A1)),Model.
   - exact(proj1(proj2(proj2(proj2 M1)))). }
 assert(bounded_state n1(with_pi s(pi(freeze s1))))as Br.
 { apply replace_pi_from_bounded; [exact(@below_mono n n1 _ Le1 Bound)|exact B1]. }
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags remaining borrowed)as Ar.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact A1|exact Access]. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Ir.
 { apply(@read_source_agree invariant _ _ rho1 rho[]w logical ltac:(intros x H; apply A1,Bi,H)),Inv. }
 assert(cevaluates rho1 w guard value)as Er by(eapply cevaluates_agree; [exact(bounded_agreement Bg A1)|exact Eval]).
 destruct(@observed_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1 tags(with_pi s(pi(freeze s1)))w invariant guard value n1 remaining borrowed logical l1 Q f1
 Restart Wf Br(@below_mono n n1 _ Le1 Bi)(@below_mono n n1 _ Le1 Bg)Shape Ar Ir Sub Apart Er Nonzero Keep Next Vf1)
 as(rho2 & n2 & s2 & tags2 & owned2 & l2 & f2 & A2 & Le2 & B2 & M2 & W2 & Shape2 & Access2 & End & Vl2 & Vf2).
 exists rho2,n2,s2,tags2,owned2,l2,f2.
 split; [intros x H; rewrite(A2 x ltac:(lia)); exact(A1 x H)|]. split; [lia|].
 split; [exact B2|]. split; [exact M2|]. split; [exact W2|]. split; [exact Shape2|]. split; [exact Access2|].
 split; [exact End|]. split; assumption.
Qed.

(* Computational regression for the ORIGINAL restart rule: producing one
   concrete chunk twice must deliver one chunk to Q, not two. Checks generated
   by the primitive remain in the log; acceptance alone is not their validity. *)
Example observed_well_formed_does_not_duplicate_first_pass :
 fst(observed_well_formed_guarded 1(fun _ _=>false)(fun _ _=>false)
 (fun id=>ReadPredicateDeclaration id 0(ReadAtom ReadEmp[]))
 (fun _ _ _=>False)[] (State(Snapshot false[][][][][])[])
 (ReadAtom(ReadData 0)[BValue(QFree(Lit 1));BValue(QFree(Lit 7))])
 (CAtom(EValue(Lit 1)))0[]
 (fun tags _ out logs=>(Nat.eqb(length tags)1 && Nat.eqb(length(h(freeze out)))1,logs)))=true.
Proof. vm_compute; reflexivity. Qed.
