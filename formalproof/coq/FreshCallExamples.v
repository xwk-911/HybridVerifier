From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedControl QuantifiedSupport
  ConsumeSplit ConsumeFrame ConditionalConsume StorageConsume ConsumeStorageCPS ResourceProduction ProduceCPS
  MemoryFrame WriteCPS CallBoundary ContractCall ReturnCall FreshCall SourceExamples CallBoundaryExamples.
Import ListNotations.

Definition result_nl : nl_interpretation := fun id args w =>
  match id,args with
  | 0,[] => wmem w 1 = Some (0,Some 7)
  | 1,[a;T;v] => wmem w a = Some (T,Some v)
  | _,_ => True end.
(* Depend on the original pre-call snapshot, then describe the actual final
   destination. Passing the cleared post-call snapshot would produce []. *)
Definition result_updater : call_updater := fun _ before event _ =>
  match eta (freeze before) with
  | [] => []
  | _ => [NLAtom 1 [call_destination event;Lit (call_destination_type event);call_result event]] end.
Lemma result_updater_sound step : call_updater_sound no_pred result_nl step result_updater.
Proof.
  intros code before event after rho w middle w' Before Step Writes After.
  unfold result_updater; destruct (eta (freeze before)); [constructor|].
  constructor; [|constructor]. inversion Writes; subst.
  cbn; unfold write; destruct (Nat.eq_dec (denote rho (call_destination event)) (denote rho (call_destination event))); congruence.
Qed.
Definition fresh_pre := QAtom (QData (QFree (Lit 1)) 0 None).
Definition fresh_post := ProdSep (ProdResource returned_cell) (ProdPure (sprop_eq (Sym 0) (Lit 42))).
Definition concrete_return42 w v middle := v=42 /\ concrete_write w 1 0 9 middle.
Lemma concrete_return42_contract : returning_contract no_pred result_nl concrete_return42 fresh_pre fresh_post 0.
Proof.
  intros rho w pc Sub Pre.
  change (undef_data_at 1 0 (wmem w) pc) in Pre.
  destruct Pre as [Nonzero [[old Value] Footprint]].
  assert (wperm w 1) as Own by (apply Sub,Footprint; reflexivity).
  split.
  - exists 42,(written_world w 1 0 9); split; [reflexivity|econstructor; eauto].
  - intros v middle [-> Effect]; inversion Effect; subst.
    exists (fun a => a=1); split.
    + constructor.
      * apply write_away; intros a [Owned Not] Eq; apply Not,Footprint; exact Eq.
      * intros a [Owned Not]; exact Owned.
      * reflexivity.
    + split.
      * exists (fun a => a=1),(fun _ => False); split; [intros a Ha F; contradiction|].
        split; [intro a; cbn; tauto|]. split.
        -- split; [exact Nonzero|]. split; [reflexivity|intro a; reflexivity].
        -- split; [reflexivity|intros a F; contradiction].
      * split; [intros a ->; exact Own|]. intros a Eq [Owned Not]; apply Not,Footprint; exact Eq.
Qed.
Lemma fresh_entry_models : models no_pred result_nl (fun _ => 0) old_call_state call_before_world.
Proof.
  destruct old_call_state_models as [H [O [G [P N]]]].
  split; [exact H|]. split; [exact O|]. split; [exact G|]. split; [exact P|].
  constructor; [reflexivity|constructor].
Qed.
Definition fresh_post_state := assume (produce_chunk (call_post_boundary stale_residual) returned_cell)
  (sprop_eq (Sym 0) (Lit 42)).
Definition fresh_access_vc := HVC 0 (freeze fresh_post_state) (cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition fresh_pre_vc := HVC 0 (freeze old_call_state) (cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition fresh_log := [fresh_access_vc;fresh_access_vc;fresh_pre_vc;fresh_pre_vc;fresh_pre_vc].
Definition fresh_exit := State (Snapshot true [NLAtom 1 [Lit 1;Lit 0;Sym 0]]
  [Storage (Cell (Lit 1) 0 (Some (Sym 0)))] [] [] [sprop_eq (Sym 0) (Lit 42)]) fresh_log.
Example fresh_call_exact_output (Q : nat -> continuation) :
  fresh_call_cps no_pred (fun _ _ => false) no_solver result_updater 0 old_call_state old_call_state
    10 20 [] (Lit 1) 0 0 fresh_pre PlanAtom fresh_post [] Q = Q 1 fresh_exit fresh_log.
Proof. reflexivity. Qed.
Lemma fresh_access_valid : vc_valid no_pred result_nl fresh_access_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred result_nl rho (freeze fresh_post_state) w returned_cell
    Model ltac:(left; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 9 (wmem w) p H).
Qed.
Lemma fresh_pre_valid : vc_valid no_pred result_nl fresh_pre_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred result_nl rho (freeze old_call_state) w
    (Storage (Cell (Lit 1) 0 (Some (Lit 7)))) Model ltac:(left; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 7 (wmem w) p H).
Qed.
Lemma fresh_log_valid : log_valid no_pred result_nl fresh_log.
Proof. repeat constructor; auto using fresh_access_valid,fresh_pre_valid. Qed.
Theorem fresh_call_example_sound : exists out w' local_log after_log,
  agrees_below 0 (fun _ => 0) (assign_symbol (fun _ => 0) 0 42) /\
  concrete_write call_after_world 1 0 42 w' /\
  models no_pred result_nl (assign_symbol (fun _ => 0) 0 42) out w' /\ heap_wf (freeze out) /\
  In (Storage (Cell (Lit 1) 0 (Some (Sym 0)))) (h (freeze out)) /\
  pass_arm out local_log = (true,after_log) /\
  log_valid no_pred result_nl local_log /\ log_valid no_pred result_nl after_log.
Proof.
  eapply (@fresh_call_sound no_pred result_nl (fun _ => 0) (fun _ _ => false) no_solver result_updater
    0 old_call_state old_call_state 10 20 [] (Lit 1) 0 0 fresh_pre PlanAtom fresh_post concrete_return42
    call_before_world 42 call_after_world [] (fun _ => pass_arm) fresh_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - exact concrete_return42_contract.
  - apply result_updater_sound.
  - exact fresh_entry_models.
  - exact fresh_entry_models.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact fresh_log_valid.
  - split; [reflexivity|econstructor; [reflexivity|discriminate|reflexivity]].
Qed.
Example fresh_call_binds_actual_result :
  denote (assign_symbol (fun _ => 0) 0 42) (Sym 0) = 42 /\
  eta (freeze fresh_exit) = [NLAtom 1 [Lit 1;Lit 0;Sym 0]] /\ isHybrid (freeze fresh_exit) = true.
Proof. repeat split; reflexivity. Qed.
