From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  QuantifiedAssertions QuantifiedSupport ResourceProduction ProduceCPS ProductionBinders ProductionBounds
  MemoryFrame CallBoundary Instantiation ContractInstantiation SourceExamples CallBoundaryExamples.
Import ListNotations.

(* Declared Ensure: exists z. data_at(p,T,z) * [z=return+1].
   The external environment is [return,p], and exists prepends its bound z. *)
Definition stored_is_successor (vs : list nat) := match vs with [stored;ret] => stored=S ret | _ => False end.
Definition post_template := QExists (QSep
  (QAtom (QData (QBound 2) 0 (Some (QBound 0))))
  (QAtom (QRelation stored_is_successor [QBound 0;QBound 1]))).
Definition actual_terms := [Sym 0;Sym 1].
Definition post_instance := QExists (QSep
  (QAtom (QData (QFree (Sym 1)) 0 (Some (QBound 0))))
  (QAtom (QRelation stored_is_successor [QBound 0;QFree (Sym 0)]))).
Example actuals_are_not_captured : instantiate actual_terms post_template = Some post_instance.
Proof. reflexivity. Qed.
Definition template_rho i := if Nat.eq_dec i 0 then 41 else if Nat.eq_dec i 1 then 1 else 0.
Definition template_world := written_world call_before_world 1 0 42.
Definition template_fact := sprop_relation stored_is_successor [Sym 2;Sym 0].
Definition template_output := State (Snapshot true []
  [Storage (Cell (Sym 1) 0 (Some (Sym 2)))] [] [] [template_fact]) [].
Example quantified_call_post_output (Q : nat -> continuation) :
  produce_call_template no_solver stale_residual post_template actual_terms 2 [] Q = Q 3 template_output [].
Proof. reflexivity. Qed.
Lemma template_target_holds : formula_meaning no_pred template_rho (terms_denote template_rho actual_terms)
  post_template (wmem template_world) one_permission.
Proof.
  exists 42; exists one_permission,(fun _ => False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - split; [reflexivity|intros a F; contradiction].
Qed.
Lemma template_effect : call_frame_effect call_before_world one_permission template_world.
Proof. constructor; [intros a [H N]; contradiction|intros a [H N]; contradiction|reflexivity]. Qed.
Lemma template_residual : symbolic_models no_pred template_rho (freeze stale_residual)
  (transfer call_before_world one_permission).
Proof.
  split; [exists (fun _ => False); split; intros a H; contradiction|].
  split; [constructor|]. split; constructor.
Qed.
Theorem quantified_call_post_sound : exists rho' next out local_log after_log,
  agrees_below 2 template_rho rho' /\ 2<=next /\ bounded_state next out /\
  models no_pred old_value_nl rho' out template_world /\ heap_wf (freeze out) /\
  pass_arm out local_log = (true,after_log) /\ log_valid no_pred old_value_nl local_log /\ log_valid no_pred old_value_nl after_log.
Proof.
  eapply (@produce_call_template_sound no_pred old_value_nl template_rho no_solver stale_residual call_before_world
    one_permission template_world post_template actual_terms 2 one_permission [] (fun _ => pass_arm) []).
  - exact no_solver_sound.
  - intros id args; apply emp_local.
  - exact template_effect.
  - exact template_residual.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; cbn in H; destruct H as [<-|[<-|[]]]; lia.
  - intros x H; contradiction.
  - exact template_target_holds.
  - intros a H; exact H.
  - intros a H [Own N]; contradiction.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - constructor.
Qed.
Example existential_symbol_does_not_overwrite_return :
  denote (assign_symbol template_rho 2 42) (Sym 0) = 41 /\
  denote (assign_symbol template_rho 2 42) (Sym 1) = 1 /\
  denote (assign_symbol template_rho 2 42) (Sym 2) = 42.
Proof. repeat split; reflexivity. Qed.
Example missing_formal_argument_is_rejected : instantiate [] (QAtom (QData (QBound 0) 0 None)) = None.
Proof. reflexivity. Qed.
Example nested_binders_preserve_the_formal_index :
  instantiate [Sym 5] (QExists (QExists (QAtom (QRelation (fun _ => True) [QBound 0;QBound 1;QBound 2])))) =
  Some (QExists (QExists (QAtom (QRelation (fun _ => True) [QBound 0;QBound 1;QFree (Sym 5)])))).
Proof. reflexivity. Qed.
