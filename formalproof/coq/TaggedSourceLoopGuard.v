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
Definition tagged_produce_guarded fuel canonical check table nl s invariant guard n log (Q:nat->continuation) :=
 produce_tagged_source fuel canonical check table nl s[]invariant n 0 log(fun next out ll=>
 ceval Producing check out guard next ll(fun answer=>
 Q(next_symbol answer)(assume(output_state answer)(truthy(output_value answer)))(output_log answer))).
Lemma tagged_produce_guarded_keeps fuel canonical check table nl s invariant guard n log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(tagged_produce_guarded fuel canonical check table nl s invariant guard n log Q)).
Proof.
 intros Keep; apply produce_tagged_source_keeps; intros next out ll v H.
 apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H].
Qed.
Theorem tagged_produce_guarded_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w invariant guard value n private logical log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical private ->
 cevaluates rho w guard value ->value<>0 ->(forall next,preserves_log(Q next)) ->
 tagged_produce_guarded fuel canonical check table nl s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\heap_wf(freeze out) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Declarations Coverage rho s w invariant guard value n private logical log Q final
 Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero Keep Run Valid.
 set(Tail:=fun next out ll=>ceval Producing check out guard next ll(fun answer=>
 Q(next_symbol answer)(assume(output_state answer)(truthy(output_value answer)))(output_log answer))).
 assert(forall next,preserves_log(Tail next))as KT.
 { intros next out ll v H; apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H]. }
 destruct(@produce_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho s w[]invariant n logical private 0 log Tail final Model Wf Bs ltac:(intros x F; contradiction)Bi Inv Heap Subo Subc D KT Run Valid)
 as(reads & rho1 & n1 & s1 & l1 & f1 & Trace & A1 & Le1 & B1 & M1 & W1 & H1 & Next & Vl1 & Vf1).
 assert(cevaluates rho1 w guard value)as Eval1.
 { eapply cevaluates_agree; [exact(bounded_agreement Bg A1)|exact Eval]. }
 set(K:=fun answer=>Q(next_symbol answer)(assume(output_state answer)(truthy(output_value answer)))(output_log answer)).
 assert(kont_keeps_log K)as KK by(intros answer vc H; apply Keep,H).
 destruct(@ceval_sound_wf guard(recursive_read_predicates canonical table nl)nl rho1 Producing check s1 w n1 l1 K f1
 Sound M1 W1 B1(@below_mono n n1 _ Le1 Bg)ltac:(intros _; exists value; exact Eval1)KK Next Vf1)
 as(rho2 & out & lf & A2 & Le2 & Bo & Bt & Mo & Wo & Guard & End & Vf).
 assert(denote rho2(output_value out)=value)as Value by(eapply cevaluates_deterministic; eauto).
 assert(models(recursive_read_predicates canonical table nl)nl rho2(assume(output_state out)(truthy(output_value out)))w)as Ma.
 { apply assume_models; split; [exact Mo|]; cbn; rewrite Value; exact Nonzero. }
 exists rho2,(next_symbol out),(assume(output_state out)(truthy(output_value out))),(output_log out),lf.
 split; [intros x H; rewrite A2; [apply A1,H|lia]|]; split; [lia|]; split.
 - apply assume_bounded; [exact Bo|apply truthy_bounded,Bt].
 - split; [exact Ma|]; split; [exact Wo|]; split; [exact End|]; split; [|exact Vf].
   eapply valid_sublog; [|exact Vf]; intros vc H; pose proof(KK out vc H)as Kept; rewrite End in Kept; exact Kept.
Qed.
(* The invariant certificate observes the original heap; temporary reads used
   to evaluate the guard cannot supply missing invariant resources. *)
Definition tagged_check_backedge fuel canonical check table nl cert keep s invariant guard n log :=
 ceval Executing check s guard n log(fun answer=>
 consume_tagged_source_exit fuel canonical table nl cert keep(checks_only s(output_state answer))[]invariant(next_symbol answer)0
 (output_log answer)(fun _ ll=>(true,ll))).
Lemma tagged_check_backedge_keeps fuel canonical check table nl cert keep s invariant guard n log v :
 In v log ->In v(snd(tagged_check_backedge fuel canonical check table nl cert keep s invariant guard n log)).
Proof.
 apply ceval_keeps_log; intros out vc Member; apply consume_tagged_source_exit_keeps;
 [intros st ll u H; exact H|exact Member].
Qed.
Theorem tagged_check_backedge_sound fuel canonical check table nl cert keep rho s w invariant guard n log final :
 symcheck_sound canonical ->symcheck_sound check ->models(recursive_read_predicates canonical table nl)nl rho s w ->
 heap_wf(freeze s) ->bounded_state n s ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 tagged_check_backedge fuel canonical check table nl cert keep s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (exists value,cevaluates rho w guard value) /\
 exists owned,subperm owned(wperm w) /\read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant owned.
Proof.
 intros Canonical Sound Model Wf Bs Bi Bg Run Valid.
 set(K:=fun answer=>consume_tagged_source_exit fuel canonical table nl cert keep(checks_only s(output_state answer))[]invariant(next_symbol answer)0
 (output_log answer)(fun _ ll=>(true,ll))).
 assert(kont_keeps_log K)as Keep.
 { intros out vc Member; apply consume_tagged_source_exit_keeps; [intros st ll u H; exact H|exact Member]. }
 destruct(@ceval_sound_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
 Sound Model Wf Bs Bg ltac:(discriminate)Keep Run Valid)
 as(rho1 & out & lf & Agree & Le & Bo & Bt & Mo & Wo & Guard & Next & Vf).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(checks_only s(output_state out))w)as Original.
 { apply(@snapshot_agree(recursive_read_predicates canonical table nl)nl rho rho1(freeze s)w(bounded_agreement Bs Agree)); exact Model. }
 destruct(@consume_tagged_source_exit_reflects fuel canonical table nl cert keep(checks_only s(output_state out))[]invariant(next_symbol out)0
 (output_log out)(fun _ ll=>(true,ll))lf rho1 w Canonical Original(@below_mono n(next_symbol out)_ Le Bs)
 ltac:(intros x F; contradiction)(@below_mono n(next_symbol out)_ Le Bi)ltac:(intros st ll v H; exact H)Next Vf)
 as(owned & Sub & Inv).
 split; [exists(denote rho1(output_value out)); exact Guard|]; exists owned; split; [exact Sub|].
 apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)nl rho rho1[]w owned(bounded_agreement Bi Agree)); exact Inv.
Qed.

Definition tagged_well_formed_guarded fuel canonical check table nl s invariant guard n log (Q:nat->continuation) :=
 tagged_produce_guarded fuel canonical check table nl s invariant guard n log(fun next out ll=>
 tagged_produce_guarded fuel canonical check table nl(with_pi s(pi(freeze out)))invariant guard next ll Q).
Lemma tagged_well_formed_guarded_keeps fuel canonical check table nl s invariant guard n log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(tagged_well_formed_guarded fuel canonical check table nl s invariant guard n log Q)).
Proof.
 intros Keep; apply tagged_produce_guarded_keeps; intros next out ll; apply tagged_produce_guarded_keeps,Keep.
Qed.
Theorem tagged_well_formed_guarded_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w invariant guard value n private logical log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical private ->
 cevaluates rho w guard value ->value<>0 ->(forall next,preserves_log(Q next)) ->
 tagged_well_formed_guarded fuel canonical check table nl s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out w /\heap_wf(freeze out) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Declarations Coverage rho s w invariant guard value n private logical log Q final
 Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero Keep Run Valid.
 set(Tail:=fun next out ll=>tagged_produce_guarded fuel canonical check table nl(with_pi s(pi(freeze out)))invariant guard next ll Q).
 assert(forall next,preserves_log(Tail next))as KT.
 { intros next out ll; apply tagged_produce_guarded_keeps,Keep. }
 destruct(@tagged_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho s w invariant guard value n private logical log Tail final Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero KT Run Valid)
 as(rho1 & n1 & s1 & l1 & f1 & A1 & Le1 & B1 & M1 & W1 & Next & Vl1 & Vf1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(with_pi s(pi(freeze s1)))w)as Restart.
 { apply replace_pi_models.
 - apply(@snapshot_agree(recursive_read_predicates canonical table nl)nl rho rho1(freeze s)w(bounded_agreement Bs A1)); exact Model.
 - exact(proj1(proj2(proj2(proj2 M1)))). }
 assert(bounded_state n1(with_pi s(pi(freeze s1))))as Br.
 { apply replace_pi_from_bounded; [exact(@below_mono n n1 _ Le1 Bs)|exact B1]. }
 assert(heap_meaning(recursive_read_predicates canonical table nl)rho1(h(freeze s))(wmem w)private)as Hr.
 { apply(@heap_agree(recursive_read_predicates canonical table nl)rho rho1(h(freeze s))(bounded_agreement(bound_h Bs)A1)); exact Heap. }
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]w invariant logical)as Ir.
 { apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)nl rho1 rho[]w logical).
 - intros x H; apply A1,Bi,H.
 - exact Inv. }
 assert(cevaluates rho1 w guard value)as Er.
 { eapply cevaluates_agree; [exact(bounded_agreement Bg A1)|exact Eval]. }
 destruct(@tagged_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho1(with_pi s(pi(freeze s1)))w invariant guard value n1 private logical l1 Q f1
 Restart Wf Br(@below_mono n n1 _ Le1 Bi)(@below_mono n n1 _ Le1 Bg)Hr Subo Ir Subc D Er Nonzero Keep Next Vf1)
 as(rho2 & n2 & s2 & l2 & f2 & A2 & Le2 & B2 & M2 & W2 & End & Vl2 & Vf2).
 exists rho2,n2,s2,l2,f2; split; [intros x H; rewrite A2; [apply A1,H|lia]|]; split; [lia|tauto].
Qed.

Definition tagged_check_program_body fuel canonical check table nl cert keep wu cu specs code s invariant guard body n log :=
 exec_partitioned_program fuel canonical table nl cert check wu cu specs code s body n log
 (fun next out ll=>tagged_check_backedge fuel canonical check table nl cert keep out invariant guard next ll).
Lemma tagged_check_program_body_keeps fuel canonical check table nl cert keep wu cu specs code s invariant guard body n log :
 forall v,In v log ->In v(snd(tagged_check_program_body fuel canonical check table nl cert keep wu cu specs code s invariant guard body n log)).
Proof.
 apply exec_partitioned_program_keeps_log; intros next out ll v H; apply tagged_check_backedge_keeps,H.
Qed.
Theorem tagged_checked_program_preserves_invariant fuel canonical check table nl cert keep wu cu specs code s invariant guard body n log final demand checker impl rho w :
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(partitioned_program_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 tagged_check_program_body fuel canonical check table nl cert keep wu cu specs code s invariant guard body n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 program_safe impl rho w body /\
 forall after,program_runs impl rho w body after ->
 (exists value,cevaluates rho after guard value) /\
 exists owned,subperm owned(wperm after) /\read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]after invariant owned.
Proof.
 intros Interfaces Model Wf Bound Bbody Bi Bg Run Valid.
 pose proof(@exec_partitioned_program_sound fuel canonical table body nl impl cert check wu cu specs code s w rho n log
 (fun next out ll=>tagged_check_backedge fuel canonical check table nl cert keep out invariant guard next ll)
 final demand checker Interfaces Model Wf Bound Bbody
 ltac:(intros next out ll v H; apply tagged_check_backedge_keeps,H)Run Valid)as[Safe All].
 split; [exact Safe|]; intros after Actual.
 destruct(All after Actual)as(rho1 & next & out & ll & lf & Agree & Le & Mout & Wout & Bout & Checked & VL & VF).
 destruct(@tagged_check_backedge_sound fuel canonical check table nl cert keep rho1 out after invariant guard next ll lf
 (source_program_canonical Interfaces)(source_program_solver Interfaces)Mout Wout Bout
 (@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Checked VF)as[[value Eval][owned[Sub Inv]]].
 split.
 - exists value; eapply cevaluates_agree; [intros x H; apply Agree,Bg,H|exact Eval].
 - exists owned; split; [exact Sub|].
   apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)nl rho rho1[]after owned(bounded_agreement Bi Agree)); exact Inv.
Qed.
