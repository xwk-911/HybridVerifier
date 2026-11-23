From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions PredicateConsume SymbolicState ReadCPS EvalModes Expressions
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadCaseArguments RefiningArguments
 ReadSourceAssertions CheckedArgumentExposure GuardedResourceViews TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition
 SourceExamples RefiningPredicateExamples RefiningLoadExamples RefiningExplicitExamples ExposedFootprintExamples
 ExposedSeededExamples RecursiveArgumentPreparationExamples.
Import ListNotations.
Definition opaque_private_tags :=[(false,Predicate 0 [])].
Theorem opaque_read_keeps_private_partition (rho:valuation) :exists out rho' path,
 In path(expand_refining_arguments no_solver out[](read_case_arguments opaque_outside_case)0) /\
 refined_arguments_hold rho' path /\models opaque_pred nine_nl rho'(refined_context path)explicit_world /\
 terms_denote rho'(refined_arguments path)=[9] /\
 heap_meaning opaque_pred rho'(partition_side true(read_result_tags opaque_private_tags(h(freeze(refined_context path)))))(wmem explicit_world)(fun a=>a=2) /\
 heap_meaning opaque_pred rho'(partition_side false(read_result_tags opaque_private_tags(h(freeze(refined_context path)))))(wmem explicit_world)(fun a=>a=1).
Proof.
 destruct(@checked_arguments_fixed_partition opaque_pred nine_nl rho no_solver opaque_only_state explicit_world opaque_private_tags[]
 (read_case_arguments opaque_outside_case)0(fun _=>False)(fun a=>a=1)(fun a=>a=1)[9][2]76[](fun _ ll=>(true,ll))
 (snd opaque_outside_argument_check)no_solver_sound(opaque_only_model rho)
 ltac:(intros x F; contradiction)eq_refl ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(intros x F; contradiction)(opaque_only_heap rho)ltac:(intros x F; contradiction)
 ltac:(intro x; cbn; tauto)ltac:(intros x H; left; exact H)(opaque_outside_case_trace rho)
 ltac:(intros s ll v Member; exact Member)eq_refl opaque_outside_argument_check_valid)
 as[out[ll[rho'[path[Freeze[Step[Input[Agree[Member[Tests[Model[Values[Heap[Seen[Erasure[Logical[Private[Separate Join]]]]]]]]]]]]]]]]]].
 exists out,rho',path; split; [exact Member|]; split; [exact Tests|]; split; [exact Model|]; split; [exact Values|]; split; [|exact Private].
 eapply heap_footprint_equivalent; [|exact Logical].
 intro x; unfold read_logical_permission,read_added_permission,union_perm; cbn; intuition congruence.
Qed.
