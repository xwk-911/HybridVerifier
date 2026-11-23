From Coq Require Import List Arith Bool.
From HybridQCP Require Import DemandPrefix.
From FiniteQueueQuality Require Import FiniteDemandQueue.
Import ListNotations.
Set Implicit Arguments.

(* Typed stages are the declared StateMachine.c stages. Their encoding and
   slot/vertex decoding are native representation interfaces, not C extraction. *)
Inductive loop_stage := LoopEntry | LoopCondition | LoopBody | LoopBackedge |
  LoopCheckingEmpty | LoopWaitingNext.
Inductive do_stage := DoFirstBody | DoAfterBody | DoWaitCondition |
  DoAfterInvariant | DoCheckingEmpty | DoWaitingNext.
Inductive if_stage := IfCondition | IfThenDone | IfElseDone | IfNext.
Inductive switch_stage := SwitchInit | SwitchExpressionDone | SwitchCheckDefault |
  SwitchDefaultDone | SwitchNext.
Inductive case_stage := CaseInit | CaseCheckDefault | CaseMerge | CaseBody | CaseDone.
Inductive default_stage := DefaultInit | DefaultNext | DefaultMerge | DefaultDone.
Inductive virtual_stage := VirtualEntry | VirtualBodyDone | VirtualNext.
Inductive frame :=
| FNormal (done : bool) | FBreak | FGoto | FLabel (done : bool) | FContinue | FReturn
| FWhile (stage : loop_stage) | FFor (stage : loop_stage) | FDo (stage : do_stage)
| FIf (stage : if_stage) | FBlockBegin (done : bool) | FBlockEnd
| FSwitch (stage : switch_stage) | FCase (stage : case_stage)
| FDefault (stage : default_stage) | FVirtual (stage : virtual_stage).
Inductive resume_role := Before | Exit | Head | Increment | Body |
  SuccessorsAfter | SuccessorsExit.
Inductive slot_name := Pre | ElsePending | BreakPending | ContinuePending |
  LabelPending | PostPending | PositiveCase.
Definition registration := (slot_name * resume_role)%type.

Definition tag f := match f with
| FNormal _ => 0 | FBreak => 1 | FGoto => 2 | FLabel _ => 3 | FContinue => 4
| FReturn => 5 | FWhile _ => 6 | FFor _ => 7 | FDo _ => 8 | FIf _ => 9
| FBlockBegin _ => 10 | FBlockEnd => 11 | FSwitch _ => 12 | FCase _ => 13
| FDefault _ => 14 | FVirtual _ => 15 end.
Definition status f := match f with
| FNormal done | FLabel done | FBlockBegin done => if done then 1 else 0
| FWhile stage | FFor stage => match stage with LoopEntry=>0 | LoopCondition=>1 |
    LoopBody=>2 | LoopBackedge=>3 | LoopCheckingEmpty=>4 | LoopWaitingNext=>5 end
| FDo stage => match stage with DoFirstBody=>0 | DoAfterBody=>1 | DoWaitCondition=>2 |
    DoAfterInvariant=>3 | DoCheckingEmpty=>4 | DoWaitingNext=>5 end
| FIf stage => match stage with IfCondition=>0 | IfThenDone=>1 | IfElseDone=>2 | IfNext=>3 end
| FSwitch stage => match stage with SwitchInit=>0 | SwitchExpressionDone=>1 |
    SwitchCheckDefault=>2 | SwitchDefaultDone=>3 | SwitchNext=>4 end
| FCase stage => match stage with CaseInit=>0 | CaseCheckDefault=>1 | CaseMerge=>2 |
    CaseBody=>3 | CaseDone=>4 end
| FDefault stage => match stage with DefaultInit=>0 | DefaultNext=>1 | DefaultMerge=>2 | DefaultDone=>3 end
| FVirtual stage => match stage with VirtualEntry=>0 | VirtualBodyDone=>1 | VirtualNext=>2 end
| _ => 0 end.

(* Independent typed operational roles: a completed operation contributes its
   successors, and a for backedge resumes at the increment, never the head. *)
Definition frame_pre f (cut : bool) := match f with
| FNormal done | FLabel done | FBlockBegin done => Some (if done then SuccessorsAfter else Before)
| FIf IfCondition | FVirtual VirtualEntry | FSwitch SwitchInit => Some Before
| FIf _ | FVirtual _ | FSwitch _ => Some Exit
| FWhile LoopBody | FFor LoopBody => Some Body
| FWhile LoopCheckingEmpty | FWhile LoopWaitingNext |
  FFor LoopCheckingEmpty | FFor LoopWaitingNext => Some Exit
| FWhile LoopBackedge => if cut then None else Some Head
| FFor LoopBackedge => Some Increment
| FWhile _ | FFor _ => Some Head
| FDo DoFirstBody => if cut then None else Some Body
| FDo DoCheckingEmpty | FDo DoWaitingNext => Some Exit
| FDo _ => Some Head
| FCase CaseInit => Some Before
| FCase CaseDone | FDefault DefaultDone => Some SuccessorsExit
| FCase _ | FDefault _ => Some Body
| _ => Some Before end.

(* Direct counterpart of the native integer/status decoder. *)
Definition native_pre kind stage (cut : bool) := match kind with
| 0 | 3 | 10 => Some (if Nat.eqb stage 0 then Before else SuccessorsAfter)
| 9 | 12 | 15 => Some (if Nat.eqb stage 0 then Before else Exit)
| 6 => if Nat.eqb stage 2 then Some Body else
    if Nat.leb 4 stage then Some Exit else
    if Nat.eqb stage 3 && cut then None else Some Head
| 7 => if Nat.eqb stage 2 then Some Body else
    if Nat.leb 4 stage then Some Exit else Some (if Nat.eqb stage 3 then Increment else Head)
| 8 => if Nat.eqb stage 0 then (if cut then None else Some Body) else
    Some (if Nat.leb 4 stage then Exit else Head)
| 13 => if Nat.eqb stage 0 then Some Before else
    Some (if Nat.eqb stage 4 then SuccessorsExit else Body)
| 14 => Some (if Nat.eqb stage 3 then SuccessorsExit else Body)
| _ => Some Before end.
Theorem native_pre_matches_typed_stage f cut :
  native_pre (tag f) (status f) cut = frame_pre f cut.
Proof. destruct f; repeat match goal with x : bool |- _ => destruct x | x : loop_stage |- _ => destruct x |
 x : do_stage |- _ => destruct x | x : if_stage |- _ => destruct x | x : switch_stage |- _ => destruct x |
 x : case_stage |- _ => destruct x | x : default_stage |- _ => destruct x |
 x : virtual_stage |- _ => destruct x end; reflexivity. Qed.

Definition frame_sides f (cut : bool) : list registration := match f with
| FIf _ => [(ElsePending,Body)]
| FWhile _ => [(BreakPending,Exit)] ++ if cut then [] else [(ContinuePending,Head)]
| FFor _ => [(BreakPending,Exit);(ContinuePending,Increment)]
| FDo _ => [(BreakPending,Exit);(ContinuePending,Head)]
| FLabel _ => [(LabelPending,Before)]
| FVirtual _ | FSwitch _ => [(PostPending,Exit)]
| FCase _ => [(PositiveCase,Body)]
| _ => [] end.
Definition native_sides kind (cut : bool) : list registration := match kind with
| 9 => [(ElsePending,Body)]
| 6 => [(BreakPending,Exit)] ++ if cut then [] else [(ContinuePending,Head)]
| 7 => [(BreakPending,Exit);(ContinuePending,Increment)]
| 8 => [(BreakPending,Exit);(ContinuePending,Head)]
| 3 => [(LabelPending,Before)]
| 12 | 15 => [(PostPending,Exit)]
| 13 => [(PositiveCase,Body)]
| _ => [] end.
Theorem native_sides_match_typed_slots f cut : native_sides (tag f) cut = frame_sides f cut.
Proof. destruct f; reflexivity. Qed.
Definition frame_pres f (cut is_current expression : bool) :=
  if is_current then if expression then match f with FCase _ => [(Pre,Body)] | _ => [] end else []
  else match frame_pre f cut with Some role => [(Pre,role)] | None => [] end.
Definition native_pres kind stage (cut is_current expression : bool) :=
  if is_current then if expression && Nat.eqb kind 13 then [(Pre,Body)] else []
  else match native_pre kind stage cut with Some role => [(Pre,role)] | None => [] end.
Theorem native_pres_match_typed_slots f cut is_current expression :
  native_pres (tag f) (status f) cut is_current expression = frame_pres f cut is_current expression.
Proof.
  unfold native_pres,frame_pres; destruct is_current; [destruct expression; destruct f; reflexivity|].
  now rewrite native_pre_matches_typed_stage.
Qed.
Definition frame_registrations f cut is_current expression :=
  frame_pres f cut is_current expression ++ frame_sides f cut.
Definition native_registrations kind stage cut is_current expression :=
  native_pres kind stage cut is_current expression ++ native_sides kind cut.
Theorem native_registrations_exact f cut is_current expression :
  native_registrations (tag f) (status f) cut is_current expression =
  frame_registrations f cut is_current expression.
Proof. unfold native_registrations,frame_registrations.
 now rewrite native_pres_match_typed_slots,native_sides_match_typed_slots. Qed.

Section SlotProjection.
Variable role_points : resume_role -> list nat.
Variable live aliases_current : slot_name -> bool.
Definition emit registration :=
  if live (fst registration) && negb (aliases_current (fst registration))
  then role_points (snd registration) else [].
Definition slot_seeds registrations := flat_map emit registrations.
Theorem live_distinct_slot_is_seeded registrations slot role point :
  In (slot,role) registrations -> live slot = true -> aliases_current slot = false ->
  In point (role_points role) -> In point (slot_seeds registrations).
Proof.
  intros Member Live Distinct Point; unfold slot_seeds; apply in_flat_map.
  exists (slot,role); split; [exact Member|]. unfold emit; cbn; now rewrite Live,Distinct.
Qed.
Theorem empty_slot_emits_nothing slot role : live slot = false -> emit (slot,role) = [].
Proof. intro Empty; unfold emit; cbn; now rewrite Empty. Qed.
Theorem current_alias_emits_nothing slot role : aliases_current slot = true -> emit (slot,role) = [].
Proof. intro Alias; unfold emit; cbn; rewrite Alias; destruct (live slot); reflexivity. Qed.
Theorem native_seed_projection_exact f cut is_current expression :
  slot_seeds (native_registrations (tag f) (status f) cut is_current expression) =
  slot_seeds (frame_registrations f cut is_current expression).
Proof. now rewrite native_registrations_exact. Qed.

(* Suppressing an alias is sound only when the separately represented current
   continuation covers it. This premise is not inferred from pointer equality.
   The switch accumulator is exceptional and belongs to the separate theorem. *)
Theorem ordinary_false_scan_excludes_resumed_target vertices successors target
    (inside : forall x, In x vertices -> incl (successors x) vertices)
    fuel current registrations slot role point last :
  incl (current ++ slot_seeds registrations) vertices ->
  scan successors target fuel (initial (current ++ slot_seeds registrations)) = Some false ->
  In (slot,role) registrations -> live slot = true -> In point (role_points role) ->
  (aliases_current slot = true -> exists start,
    In start current /\ demand_path (edge successors) start point) ->
  demand_path (edge successors) point last -> target last <> true.
Proof.
  intros Domain Scan Member Live Point AliasCovered Path.
  destruct (aliases_current slot) eqn:Alias.
  - destruct (AliasCovered eq_refl) as [start [Current Prefix]].
    eapply (@false_scan_excludes_every_target_path vertices successors target inside
      fuel (initial (current ++ slot_seeds registrations))).
    + apply initial_well_formed; exact Domain.
    + apply initial_scanned_safe.
    + exact Scan.
    + apply initial_covers_all_seeds; apply in_or_app; left; exact Current.
    + eapply demand_path_compose; [exact Prefix|exact Path].
  - eapply (@false_scan_excludes_every_target_path vertices successors target inside
      fuel (initial (current ++ slot_seeds registrations))).
    + apply initial_well_formed; exact Domain.
    + apply initial_scanned_safe.
    + exact Scan.
    + apply initial_covers_all_seeds; apply in_or_app; right.
      eapply live_distinct_slot_is_seeded; eauto.
    + exact Path.
Qed.
End SlotProjection.

(* The actual scanner visits every registered native node. Keep each node's
   slot identities/vertex decoder distinct when assembling the global seed list. *)
Record frame_view := FrameView {
  view_node : nat;
  view_frame : frame;
  view_cut : bool;
  view_current : bool;
  view_expression : bool
}.
Section GlobalProjection.
Variable points : nat -> resume_role -> list nat.
Variable live aliases : nat -> slot_name -> bool.
Definition native_seeds_for view :=
  slot_seeds (points (view_node view)) (live (view_node view)) (aliases (view_node view))
    (native_registrations (tag (view_frame view)) (status (view_frame view))
      (view_cut view) (view_current view) (view_expression view)).
Definition typed_seeds_for view :=
  slot_seeds (points (view_node view)) (live (view_node view)) (aliases (view_node view))
    (frame_registrations (view_frame view) (view_cut view) (view_current view) (view_expression view)).
Definition global_native_seeds views := flat_map native_seeds_for views.
Definition global_typed_seeds views := flat_map typed_seeds_for views.
Theorem global_decoder_exact views : global_native_seeds views = global_typed_seeds views.
Proof.
  unfold global_native_seeds,global_typed_seeds; apply flat_map_ext; intro view.
  unfold native_seeds_for,typed_seeds_for; apply native_seed_projection_exact.
Qed.
Theorem every_registered_distinct_slot_is_seeded views view slot role point :
  In view views ->
  In (slot,role) (frame_registrations (view_frame view) (view_cut view) (view_current view) (view_expression view)) ->
  live (view_node view) slot = true -> aliases (view_node view) slot = false ->
  In point (points (view_node view) role) -> In point (global_native_seeds views).
Proof.
  intros View Member Live Distinct Point.
  unfold global_native_seeds; apply in_flat_map; exists view; split; [exact View|].
  unfold native_seeds_for; rewrite native_registrations_exact.
  eapply live_distinct_slot_is_seeded; eauto.
Qed.
Theorem global_false_scan_excludes_registered_resume vertices successors target
    (inside : forall x, In x vertices -> incl (successors x) vertices)
    fuel current views view slot role point last :
  incl (current ++ global_native_seeds views) vertices ->
  scan successors target fuel (initial (current ++ global_native_seeds views)) = Some false ->
  In view views ->
  In (slot,role) (frame_registrations (view_frame view) (view_cut view) (view_current view) (view_expression view)) ->
  live (view_node view) slot = true -> In point (points (view_node view) role) ->
  (aliases (view_node view) slot = true -> exists start,
    In start current /\ demand_path (edge successors) start point) ->
  demand_path (edge successors) point last -> target last <> true.
Proof.
  intros Domain Scan View Member Live Point AliasCovered Path.
  destruct (aliases (view_node view) slot) eqn:Alias.
  - destruct (AliasCovered eq_refl) as [start [Current Prefix]].
    eapply (@false_scan_excludes_every_target_path vertices successors target inside
      fuel (initial (current ++ global_native_seeds views))).
    + apply initial_well_formed; exact Domain.
    + apply initial_scanned_safe.
    + exact Scan.
    + apply initial_covers_all_seeds; apply in_or_app; left; exact Current.
    + eapply demand_path_compose; [exact Prefix|exact Path].
  - eapply (@false_scan_excludes_every_target_path vertices successors target inside
      fuel (initial (current ++ global_native_seeds views))).
    + apply initial_well_formed; exact Domain.
    + apply initial_scanned_safe.
    + exact Scan.
    + apply initial_covers_all_seeds; apply in_or_app; right.
      eapply every_registered_distinct_slot_is_seeded; eauto.
    + exact Path.
Qed.
End GlobalProjection.

Print Assumptions native_pre_matches_typed_stage.
Print Assumptions native_sides_match_typed_slots.
Print Assumptions native_pres_match_typed_slots.
Print Assumptions native_registrations_exact.
Print Assumptions live_distinct_slot_is_seeded.
Print Assumptions empty_slot_emits_nothing.
Print Assumptions current_alias_emits_nothing.
Print Assumptions native_seed_projection_exact.
Print Assumptions ordinary_false_scan_excludes_resumed_target.

Print Assumptions global_decoder_exact.
Print Assumptions every_registered_distinct_slot_is_seeded.
Print Assumptions global_false_scan_excludes_registered_resume.
