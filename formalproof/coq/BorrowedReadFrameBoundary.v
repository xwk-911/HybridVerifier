From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions QuantifiedAssertions BoundReadExpressions ReadArguments
 ReadSourceAssertions ReadPredicateExamples RefiningLoadExamples SourceExamples SeparatedSourceExit NLFootprintSupport
 BoundValueReadTrace SourceValueReadTrace ExpressionReadFootprint TaggedReadPartition PredicateConsume.
Import ListNotations.
Set Implicit Arguments.
Definition borrowed_cell_frame :permission :=fun a=>a=1.
Theorem supported_logical_separation_does_not_allow_restriction pred nl demand rho :
 subperm borrowed_cell_frame(wperm initialized_unknown_world) /\
 disjoint(fun _=>False)borrowed_cell_frame /\
 read_source_meaning pred(supported_nl nl demand(wperm initialized_unknown_world))rho[]initialized_unknown_world borrowed_read_body(fun _=>False) /\
 ~read_source_meaning pred nl rho[](world_without_permission initialized_unknown_world borrowed_cell_frame)borrowed_read_body(fun _=>False).
Proof.
 split; [intros a Own; exact Own|]. split; [intros a Impossible; contradiction|].
 split; [apply borrowed_read_available|].
 intros[values[Eval Atom]]; inversion Eval as[|e v es rest Head Tail]; subst.
 inversion Head; subst.
 match goal with H:bound_evaluates _ _ _ (BValue _) _ |- _ =>inversion H; subst end.
 cbn in H0; inversion H0; subst.
 match goal with H:wperm(world_without_permission _ _)1 |- _ =>exact(proj2 H eq_refl)end.
Qed.
Theorem borrowed_trace_uses_private_cell pred nl rho :
 source_value_trace pred nl rho[]initialized_unknown_world borrowed_read_body(fun _=>False)[1].
Proof.
 exists[7]; split.
 - change(argument_value_reads rho[]initialized_unknown_world[BRead(BValue(QFree(Lit 1)))0][7]([]++[1]++[])).
   eapply AVR_cons with(head:=[1])(tail:=[]); [|constructor]. change(bound_value_reads rho[]initialized_unknown_world(BRead(BValue(QFree(Lit 1)))0)7([]++[1])). eapply BVR_read with(a:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
 - split; [reflexivity|intros a Impossible; contradiction].
Qed.
Theorem borrowed_read_production_and_transfer_differ :
 trace_footprint(fun _=>False)[1]1 /\
 ~read_logical_permission(fun _=>False)(union_perm(fun _=>False)borrowed_cell_frame)[1]1.
Proof.
 split; [right; left; reflexivity|].
 intros[[Read Away]|Impossible]; [apply Away; right; reflexivity|contradiction].
Qed.
