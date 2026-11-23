From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume ResourceProduction
 ProduceCPS ProductionPartition ResourceCaseAlgebra Consolidate SourceExamples RefiningLoadExamples
 RefiningExplicitExamples RefiningPredicateExamples ExposedFootprintExamples.
Import ListNotations.
Definition partition_new_cell :=Storage(Cell(Lit 2)1(Some(Lit 9))).
Example partition_actual_production :produce_cps no_solver opaque_only_state(ProdResource partition_new_cell)[]
 (fun _ ll=>(true,ll))=(true,[]).
Proof. reflexivity. Qed.
Theorem production_beside_opaque_predicate rho :exists out delta,
 h(freeze out)=delta++h(freeze opaque_only_state) /\
 heap_meaning opaque_pred rho delta(wmem explicit_world)(fun a=>a=2) /\
 heap_meaning opaque_pred rho(h(freeze opaque_only_state))(wmem explicit_world)(fun a=>a=1) /\
 models opaque_pred nine_nl rho out explicit_world.
Proof.
 destruct(@produce_cps_partition_sound(ProdResource partition_new_cell)opaque_pred nine_nl rho no_solver opaque_only_state explicit_world
 (fun a=>a=1)(fun a=>a=2)[](fun _ ll=>(true,ll))[]no_solver_sound(opaque_only_model rho)
 ltac:(split; [constructor|intros F; discriminate]) (opaque_only_heap rho)
 ltac:(intros a Own; left; exact Own)ltac:(split; [discriminate|]; split; [reflexivity|intro a; reflexivity])
 ltac:(intros a Own; right; exact Own)ltac:(intros a A B; congruence)ltac:(intros st ll v Member; exact Member)
 partition_actual_production ltac:(constructor))
 as(out & pout & delta & ll & lf & Model & Wf & Heap & Join & Shape & New & Step & Vl & Vf).
 exists out,delta; split; [exact Shape|]. split; [exact New|]. split; [apply opaque_only_heap|exact Model].
Qed.
Definition cancellation_memory :=fun a=>if Nat.eqb a 1 then Some(0,Some 7)else if Nat.eqb a 3 then Some(0,Some 8)else None.
Definition cancellation_new :=[Storage(Cell(Lit 1)0(Some(Lit 7)))].
Definition cancellation_old :=[Predicate 0[]].
Lemma cancellation_new_one rho :heap_meaning opaque_pred rho cancellation_new cancellation_memory(fun a=>a=1).
Proof.
 exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
Qed.
Lemma cancellation_old_one rho :heap_meaning opaque_pred rho cancellation_old cancellation_memory(fun a=>a=1).
Proof.
 exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split; [left; split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
Qed.
Lemma cancellation_old_three rho :heap_meaning opaque_pred rho cancellation_old cancellation_memory(fun a=>a=3).
Proof.
 exists(fun a=>a=3),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split; [right; split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
Qed.
Theorem nonprecise_frame_cancellation_invalid rho :
 heap_meaning opaque_pred rho(cancellation_new++cancellation_old)cancellation_memory(fun a=>a=1 \/a=3) /\
 heap_meaning opaque_pred rho cancellation_old cancellation_memory(fun a=>a=1) /\
 disjoint(fun a=>a=1)(fun a=>a=3) /\joins(fun a=>a=1)(fun a=>a=3)(fun a=>a=1 \/a=3) /\
 ~heap_meaning opaque_pred rho cancellation_new cancellation_memory(fun a=>a=3).
Proof.
 split.
 - apply resource_heap_append; exists(fun a=>a=1),(fun a=>a=3); split; [intros a A B; congruence|].
   split; [intro a; reflexivity|]. split; [apply cancellation_new_one|apply cancellation_old_three].
 - split; [apply cancellation_old_one|]. split; [intros a A B; congruence|]. split; [intro a; reflexivity|].
   intro Heap; pose proof(@heap_storage_footprint opaque_pred rho cancellation_new(Cell(Lit 1)0(Some(Lit 7)))cancellation_memory
    (fun a=>a=3)Heap ltac:(left; reflexivity))as Impossible; discriminate Impossible.
Qed.
