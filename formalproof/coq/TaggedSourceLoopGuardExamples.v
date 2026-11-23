From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval ProductionBounds
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations
 ResourceProduction CheckedArgumentExposure PartitionedTaggedSource PartitionedTaggedCall PartitionedTaggedSourceExamples
 PartitionedSourceContractExamples PartitionedSourceReturn PartitionedSourceTemplateCall PartitionedSourceCall
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples TaggedSourceConsumeExamples TaggedSourceInstantiationExamples
 ReturnCall CallBounds TemplateCall WriteCPS MemoryFrame RefiningExplicitExamples.
From HybridQCP Require Import PartitionedSourceCallExamples SeededReadCompilation AutomaticSeededSource MixedMatching RefiningContextNL.
From HybridQCP Require Import TaggedSourceLoopGuard TaggedSourceLoopBody.
Import ListNotations.
Definition source_null_guard :=CAtom(ERead(EValue(Lit 0))0).
Definition source_null_backedge :=tagged_check_backedge 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)source_call_state source_consume_data source_null_guard 17[].
Definition source_null_guard_vc :=HVC 0(freeze source_call_state)(read_access(Lit 0)0).
Example source_backedge_keeps_null_check :In source_null_guard_vc(snd source_null_backedge).
Proof. vm_compute; repeat(first[left; reflexivity|right]). Qed.
Theorem source_null_backedge_invalid :~log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd source_null_backedge).
Proof.
 intro Valid; apply Forall_forall with(x:=source_null_guard_vc)in Valid; [|exact source_backedge_keeps_null_check].
 destruct(Valid(fun _=>0)source_call_world(source_call_initial_model _ _ _))as[Own[Nonzero Rest]]; apply Nonzero; reflexivity.
Qed.
Definition source_backedge_original_certificate :=HVC 0(freeze source_call_state)
 (mixed_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (compile_seeded_source no_solver(clear_ordinary_context source_call_state)[]source_consume_data 18)).
Example source_backedge_certifies_original_snapshot :In source_backedge_original_certificate(snd source_null_backedge).
Proof. vm_compute; repeat(first[left; reflexivity|right]). Qed.

Definition overlapping_source_frame :=HVC 0(freeze source_call_state)
 (tagged_local_frame_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_call_state source_consume_data).
Lemma overlapping_source_frame_invalid :~vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl overlapping_source_frame.
Proof.
 intro Valid.
 pose proof(source_call_initial_model(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(fun _=>0))as Model.
 pose proof Model as[[total[Sub[logical[private[D[J[Cell Rest]]]]]]]Other].
 assert(subperm logical(wperm source_call_world))as SubLogical by(intros x Own; apply Sub,J; left; exact Own).
 assert(read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(fun _=>0)[]source_call_world source_consume_data logical)as Inv.
 { exists[1;7]; split; [repeat constructor|exact Cell]. }
 assert(heap_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)(fun _=>0)
 (h(freeze source_call_state))(wmem source_call_world)total)as Heap.
 { exists logical,private; split; [exact D|]; split; [exact J|]; split; assumption. }
 pose proof(Valid(fun _=>0)source_call_world Model logical total SubLogical Inv Heap)as Separate.
 assert(logical 1)as Own by(apply(proj2(proj2 Cell)); reflexivity).
 apply(Separate 1 Own); apply J; left; exact Own.
Qed.
Definition overlapping_source_body_attempt :=tagged_check_framed_with 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)(fun s n log Q=>Q n s log)source_call_state source_consume_data(CAtom(EValue(Lit 1)))17[].
Lemma overlapping_source_body_keeps_frame :In overlapping_source_frame(snd overlapping_source_body_attempt).
Proof.
 unfold overlapping_source_body_attempt,tagged_check_framed_with,tagged_check_local_frame; cbn[addcheck].
 apply tagged_guarded_with_keeps_log.
 - intros s n log Q Keep v H; apply Keep,H.
 - left; reflexivity.
Qed.
Theorem overlapping_source_body_not_accepted :~log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd overlapping_source_body_attempt).
Proof.
 intro Valid; apply overlapping_source_frame_invalid.
 apply Forall_forall with(x:=overlapping_source_frame)in Valid; [exact Valid|exact overlapping_source_body_keeps_frame].
Qed.
