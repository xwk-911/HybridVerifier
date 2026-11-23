From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  QuantifiedAssertions QuantifiedSupport ProductionBinders WellFormedCPS SourceExamples ProductionExamples.
Import ListNotations.
Definition second_fact := sprop_relation (fun vs=>vs=[9]) [Sym 2].
Definition second_resource := Storage (Cell (Lit 2) 0 (Some (Sym 2))).
Definition well_formed_output := State (Snapshot true [] [second_resource;old_resource]
  [cached_resource] [] [second_fact;fresh_fact]) [].
Example double_production_exact_output (Q : nat -> continuation) :
  well_formed no_solver production_entry produced_formula 1 [] Q = Q 3 well_formed_output [].
Proof. reflexivity. Qed.
Example first_heap_is_discarded_but_first_path_is_retained :
  h (freeze well_formed_output)=[second_resource;old_resource] /\
  pi (freeze well_formed_output)=[second_fact;fresh_fact].
Proof. split; reflexivity. Qed.
Theorem well_formed_existential_production_sound : exists rho' next out pout local_log after_log,
  agrees_below 1 production_rho rho' /\ 1<=next /\ bounded_state next out /\
  models no_pred read_nl rho' out production_world /\ heap_wf (freeze out) /\
  heap_meaning no_pred rho' (h (freeze out)) (wmem production_world) pout /\
  joins (fun a=>a=1) (fun a=>a=2) pout /\
  (Nat.eqb next 3,local_log)=(true,after_log) /\
  log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl after_log.
Proof.
  eapply (@well_formed_sound no_pred read_nl production_rho no_solver production_entry production_world
    produced_formula 1 (fun a=>a=1) (fun a=>a=2) [] (fun next _ log=>(Nat.eqb next 3,log)) []).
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
  - reflexivity.
  - constructor.
Qed.
