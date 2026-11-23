From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
  PredicateConsume ResourceProduction ConsumeSplit ConsumeFrame QuantifiedAssertions
  QuantifiedSupport ProduceCPS ProductionBinders ProductionBounds SourceExamples.
Import ListNotations.
Definition production_rho : valuation := fun x => if Nat.eq_dec x 0 then 7 else 0.
Definition production_memory : memory := fun a => if Nat.eq_dec a 1 then Some (0,Some 7)
  else if Nat.eq_dec a 2 then Some (0,Some 9) else None.
Definition production_world := World production_memory (fun a => a=1 \/ a=2) (fun _ => None).
Definition old_resource := Storage (Cell (Lit 1) 0 (Some (Sym 0))).
Definition cached_resource := Storage (Cell (Lit 2) 0 (Some (Lit 9))).
Definition production_entry := State (Snapshot true [] [old_resource] [cached_resource] [] []) [].
Definition produced_formula := QExists (QSep
  (QAtom (QData (QFree (Lit 2)) 0 (Some (QBound 0))))
  (QAtom (QRelation (fun vs => vs=[9]) [QBound 0]))).
Definition fresh_fact := sprop_relation (fun vs => vs=[9]) [Sym 1].
Definition produced_resource := Storage (Cell (Lit 2) 0 (Some (Sym 1))).
Definition produced_body := ProdSep (ProdResource produced_resource) (ProdPure fresh_fact).
Definition production_exit := State (Snapshot true [] [produced_resource;old_resource]
  [cached_resource] [] [fresh_fact]) [].
Example production_reserves_fresh : prepare_production [] produced_formula 1 = Some (produced_body,2).
Proof. reflexivity. Qed.
Example production_trace : produce_assertion no_solver production_entry produced_formula 1 []
  (fun next s log => (Nat.eqb next 2,log)) = (true,[]).
Proof. reflexivity. Qed.
Example production_exact_output (Q : continuation) :
  produce_cps no_solver production_entry produced_body [] Q = Q production_exit [].
Proof. reflexivity. Qed.
Lemma old_resource_holds : resource_meaning no_pred production_rho old_resource
  (wmem production_world) (fun a => a=1).
Proof. split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. Qed.
Lemma cached_resource_holds : resource_meaning no_pred production_rho cached_resource
  (wmem production_world) (fun a => a=2).
Proof. split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. Qed.
Lemma production_old_heap : heap_meaning no_pred production_rho (h (freeze production_entry))
  (wmem production_world) (fun a => a=1).
Proof.
  exists (fun a => a=1),(fun _ => False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split; [exact old_resource_holds|intros a F; contradiction].
Qed.
Lemma production_entry_models : models no_pred read_nl production_rho production_entry production_world.
Proof.
  split; [exists (fun a => a=1); split; [intros a H; left; exact H|exact production_old_heap]|].
  split.
  - constructor; [|constructor]. exists (fun a => a=2); split;
      [intros a H; right; exact H|exact cached_resource_holds].
  - split; [constructor|]. split; constructor.
Qed.
Lemma produced_target_holds : formula_meaning no_pred production_rho [] produced_formula
  (wmem production_world) (fun a => a=2).
Proof.
  exists 9; exists (fun a => a=2),(fun _ => False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split; [exact cached_resource_holds|].
  split; [reflexivity|intros a F; contradiction].
Qed.
Theorem existential_production_sound : exists rho' next out pout local_log after_log,
  agrees_below 1 production_rho rho' /\ 1 <= next /\ bounded_state next out /\
  models no_pred read_nl rho' out production_world /\ heap_wf (freeze out) /\
  heap_meaning no_pred rho' (h (freeze out)) (wmem production_world) pout /\
  joins (fun a => a=1) (fun a => a=2) pout /\
  (Nat.eqb next 2,local_log) = (true,after_log) /\
  log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl after_log.
Proof.
  eapply (@produce_assertion_sound no_pred read_nl production_rho no_solver production_entry production_world
    produced_formula 1 (fun a => a=1) (fun a => a=2) [] (fun next _ log => (Nat.eqb next 2,log)) []).
  - exact no_solver_sound.
  - exact production_entry_models.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; cbn in H; destruct H as [<-|[]]; lia.
  - intros x H; cbn in H; contradiction.
  - exact production_old_heap.
  - intros a H; left; exact H.
  - exact produced_target_holds.
  - intros a H; right; exact H.
  - intros a H2 H1; congruence.
  - intros next s log v H; exact H.
  - exact production_trace.
  - constructor.
Qed.

(* New ordinary ownership may overlap the optimistic cache; agreement of
   concrete values is required, an extra separation condition is not. *)
Example produced_and_optimistic_overlap :
  address (Cell (Lit 2) 0 (Some (Sym 1))) = address (Cell (Lit 2) 0 (Some (Lit 9))).
Proof. reflexivity. Qed.
Example sibling_existentials_get_distinct_symbols :
  prepare_production [] (QSep
    (QExists (QAtom (QData (QFree (Lit 2)) 0 (Some (QBound 0)))))
    (QExists (QAtom (QData (QFree (Lit 3)) 0 (Some (QBound 0)))))) 1 =
  Some (ProdSep (ProdResource (Storage (Cell (Lit 2) 0 (Some (Sym 1)))))
    (ProdResource (Storage (Cell (Lit 3) 0 (Some (Sym 2))))),3).
Proof. reflexivity. Qed.
