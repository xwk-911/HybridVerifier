From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume ProduceCPS MemoryFrame WriteCPS AssignmentCPS Havoc HavocExit Expand ExpandProduce SourceExamples.
Import ListNotations.

Definition flag_nl : nl_interpretation := fun _ _ w=>wmem w 1=Some(0,Some 7).
Definition flag_chunk := Storage (Cell (Lit 1) 0 (Some (Lit 7))).
Definition flag_initial ns os := State (Snapshot true ns [flag_chunk] os [(0,Lit 1)] []) [].
Definition flag_world := World (fun a=>if Nat.eq_dec a 1 then Some(0,Some 7) else None)
  (fun a=>a=1) (fun x=>if Nat.eq_dec x 0 then Some 1 else None).
Definition flag_after := written_world flag_world 1 0 0.
Definition select_flag r := match r with Storage (Cell (Lit 1) _ _) => true | _=>false end.
Definition nl_entry := flag_initial [NLAtom 0 []] [].
Definition cache_entry := flag_initial [] [flag_chunk].
Lemma flag_chunk_holds rho : holds_in (resource_meaning no_pred rho flag_chunk) flag_world.
Proof.
  exists (fun a=>a=1); split; [intros a H; exact H|].
  split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Lemma flag_initial_models rho ns os : Forall (fun a=>nl_holds flag_nl rho a flag_world) ns ->
  Forall (fun r=>holds_in (resource_meaning no_pred rho r) flag_world) os ->
  models no_pred flag_nl rho (flag_initial ns os) flag_world.
Proof.
  intros NL Opt; split.
  - exists (fun a=>a=1); split; [intros a H; exact H|].
    exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a H; contradiction.
  - split; [exact Opt|]. split; [constructor; [reflexivity|constructor]|]. split; [constructor|exact NL].
Qed.
Lemma nl_entry_models rho : models no_pred flag_nl rho nl_entry flag_world.
Proof. apply flag_initial_models; constructor; [reflexivity|constructor]. Qed.
Lemma cache_entry_models rho : models no_pred flag_nl rho cache_entry flag_world.
Proof. apply flag_initial_models; [constructor|]. constructor; [apply flag_chunk_holds|constructor]. Qed.
Lemma actual_flag_update rho : assignment_executes rho flag_world (LocalLvalue 0) (CAtom(EValue(Lit 0))) 0 flag_after.
Proof.
  exists 1,0; split; [constructor; reflexivity|]. split; [constructor; constructor|].
  econstructor; [reflexivity|discriminate|reflexivity].
Qed.
Lemma actual_guard_becomes_false rho : cevaluates rho flag_world (CAtom(ELocal 0 0)) 7 /\
  cevaluates rho flag_after (CAtom(ELocal 0 0)) 0.
Proof. split; constructor; econstructor; try reflexivity; discriminate. Qed.

(* The old literal reading of havoc: change H's selected values and retain
   eta and H? without invalidation. This is kept solely as a counterexample. *)
Definition old_exit_seed s :=
  let '(hs,_) := havoc_heap select_flag (h (freeze s)) 0 in with_heaps s hs (hopt (freeze s)).
Definition flag_not v := if Nat.eqb v 0 then 1 else 0.
Definition source_exit_guard := EUnary flag_not (ELocal 0 0).
Definition flag_zero := truthy (Unary flag_not (Sym 0)).
Definition exit_assertion := ProdPure flag_zero.
Definition unsafe_read : continuation := fun s log=>
  read no_solver s (Lit 0) 0 1 log (fun _ _ l=>(true,l)) (fun l=>(false,l)).
Definition after_assume s := assume s flag_zero.
Definition null_read_vc s := HVC 0 (freeze (after_assume s)) (read_access (Lit 0) 0).
Definition old_nl_exit := old_exit_seed nl_entry.
Definition old_cache_exit := old_exit_seed cache_entry.
Definition repaired_exit := fst (loop_exit_seed no_solver select_flag nl_entry 0).
Example both_repairs_produce_the_same_clean_exit :
  fst(loop_exit_seed no_solver select_flag cache_entry 0)=repaired_exit /\
  isHybrid(freeze repaired_exit)=true /\ eta(freeze repaired_exit)=[] /\ hopt(freeze repaired_exit)=[].
Proof. repeat split; reflexivity. Qed.
Example old_nl_exit_passes_symbolic_null_read :
  produce_cps no_solver old_nl_exit exit_assertion [] unsafe_read=(true,[null_read_vc old_nl_exit]).
Proof. reflexivity. Qed.
Example old_cache_exit_passes_symbolic_null_read :
  produce_cps no_solver old_cache_exit exit_assertion [] unsafe_read=(true,[null_read_vc old_cache_exit]).
Proof. reflexivity. Qed.
Example repaired_exit_still_generates_the_required_vc :
  produce_cps no_solver repaired_exit exit_assertion [] unsafe_read=(true,[null_read_vc repaired_exit]).
Proof. reflexivity. Qed.
Lemma exit_new_value s rho w : h(freeze s)=[Storage(Cell(Lit 1) 0 (Some(Sym 0)))] ->
  models no_pred flag_nl rho (after_assume s) w -> wmem w 1=Some(0,Some 0).
Proof.
  intros Heap Model; apply assume_models in Model as [Model Eq].
  pose proof (@snapshot_resource_holds no_pred flag_nl rho (freeze s) w
    (Storage(Cell(Lit 1) 0 (Some(Sym 0)))) Model ltac:(left; rewrite Heap; left; reflexivity)) as H.
  pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Sym 0))) H) as [_ [_ Value]].
  change (flag_not (rho 0)<>0) in Eq; cbn in Value.
  unfold flag_not in Eq; destruct (Nat.eqb (rho 0) 0) eqn:Zero.
  - apply Nat.eqb_eq in Zero; rewrite Zero in Value; exact Value.
  - exfalso; apply Eq; reflexivity.
Qed.
Lemma old_nl_exit_has_no_model rho w : ~models no_pred flag_nl rho (after_assume old_nl_exit) w.
Proof.
  intro Model; pose proof (@exit_new_value old_nl_exit rho w eq_refl Model) as New.
  destruct Model as [_ [_ [_ [_ NL]]]]; inversion NL as [|? ? Old _]; cbn in Old; congruence.
Qed.
Lemma old_cache_exit_has_no_model rho w : ~models no_pred flag_nl rho (after_assume old_cache_exit) w.
Proof.
  intro Model; pose proof (@exit_new_value old_cache_exit rho w eq_refl Model) as New.
  pose proof (@snapshot_resource_holds no_pred flag_nl rho (freeze (after_assume old_cache_exit)) w flag_chunk Model
    ltac:(right; left; reflexivity)) as Old.
  pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Lit 7))) Old) as [_ [_ Value]].
  cbn in Value; congruence.
Qed.
Theorem stale_nl_and_stale_cache_independently_make_checks_vacuous :
  log_valid no_pred flag_nl [null_read_vc old_nl_exit] /\
  log_valid no_pred flag_nl [null_read_vc old_cache_exit].
Proof.
  split; constructor; [intros rho w Model; exfalso; eapply old_nl_exit_has_no_model; exact Model|constructor| |
    constructor]. intros rho w Model; exfalso; eapply old_cache_exit_has_no_model; exact Model.
Qed.
Lemma repaired_exit_models : models no_pred flag_nl (fun _=>0) (after_assume repaired_exit) flag_after.
Proof.
  apply assume_models; split; [|discriminate]. split.
  - exists (fun a=>a=1); split; [intros a H; exact H|].
    exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a H; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Theorem repaired_exit_rejects_the_null_read : ~log_valid no_pred flag_nl [null_read_vc repaired_exit].
Proof.
  intro Valid; inversion Valid as [|? ? First Rest]; subst.
  pose proof (First (fun _=>0) flag_after repaired_exit_models) as [_ [Nonzero _]].
  apply Nonzero; reflexivity.
Qed.

Example source_guard_expansion_reuses_the_havoced_local :
  expand_pure no_solver old_nl_exit source_exit_guard 1 [] (fun _=>unsafe_read)=
    (true,[null_read_vc old_nl_exit]) /\
  expand_pure no_solver old_cache_exit source_exit_guard 1 [] (fun _=>unsafe_read)=
    (true,[null_read_vc old_cache_exit]) /\
  expand_pure no_solver repaired_exit source_exit_guard 1 [] (fun _=>unsafe_read)=
    (true,[null_read_vc repaired_exit]).
Proof. repeat split; reflexivity. Qed.

Lemma flag_frame rho : havoc_frame rho [Lit 1] flag_world flag_after.
Proof.
  constructor; [reflexivity|]. intros a Owned Away.
  exfalso; apply (Away (Lit 1) (or_introl eq_refl)); exact Owned.
Qed.
Lemma flag_shape rho ns os : havoc_heap_meaning select_flag no_pred rho
  (h (freeze (flag_initial ns os))) (wmem flag_after) (fun a=>a=1).
Proof.
  exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split.
  - exists 0; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a H; contradiction.
Qed.
Theorem repaired_seed_from_actual_update : exists rho',
  agrees_below 0 (fun _=>0) rho' /\ 0<=1 /\
  models no_pred flag_nl rho' repaired_exit flag_after /\
  heap_wf (freeze repaired_exit) /\ bounded_state 1 repaired_exit.
Proof.
  apply (@loop_exit_seed_sound no_pred flag_nl (fun _=>0) no_solver select_flag nl_entry 0
    flag_world flag_after (fun a=>a=1)).
  - exact no_solver_sound.
  - destruct (nl_entry_models (fun _=>0)) as [H [O [G [P N]]]]; split; [exact H|]. split; [exact O|]. split; assumption.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - exact (flag_frame (fun _=>0)).
  - apply flag_shape.
  - intros a H; exact H.
Qed.
Definition unrelated_cache := Storage (Cell (Lit 2) 0 (Some (Lit 99))).
Example unrelated_cache_is_retained_when_proved_disjoint check :
  symcheck_sound check -> check [] (sprop_not (sprop_eq (Lit 2) (Lit 1)))=true ->
  hopt (freeze (fst (loop_exit_seed check select_flag (flag_initial [] [flag_chunk;unrelated_cache]) 0)))=
    [unrelated_cache].
Proof.
  intros Sound Other.
  assert (check [] (sprop_not (sprop_eq (Lit 1) (Lit 1)))=false) as Self.
  { destruct (check [] (sprop_not (sprop_eq (Lit 1) (Lit 1)))) eqn:E; [|reflexivity].
    pose proof (Sound _ _ E (fun _=>0) (Forall_nil _)) as Impossible; exfalso; apply Impossible; reflexivity. }
  change (filter (fun r=>match r with Storage c=>check [] (sprop_not (sprop_eq (address c) (Lit 1))) && true
    | _=>false end) [flag_chunk;unrelated_cache]=[unrelated_cache]).
  cbn; rewrite Self,Other; reflexivity.
Qed.
