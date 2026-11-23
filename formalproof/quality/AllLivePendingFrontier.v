From Coq Require Import List.
From HybridQCP Require Import DemandPrefix.
From FiniteQueueQuality Require Import FiniteDemandQueue.
From PendingSlotsQuality Require Import PendingSlotFrontier.
Import ListNotations.
Set Implicit Arguments.

(* Wrapper equality does not identify control roles. Preserve every nonempty
   registered slot; the typed decoder separately handles the current operation. *)
Section LocalProjection.
Variable points : resume_role -> list nat.
Variable live : slot_name -> bool.
Definition live_emit (registration : registration) :=
  if live (fst registration) then points (snd registration) else [].
Definition live_seeds registrations := flat_map live_emit registrations.
Theorem every_live_slot_is_seeded registrations slot role point :
  In (slot,role) registrations -> live slot = true -> In point (points role) ->
  In point (live_seeds registrations).
Proof.
  intros Member Live Point; unfold live_seeds; apply in_flat_map.
  exists (slot,role); split; [exact Member|]. unfold live_emit; cbn; now rewrite Live.
Qed.
Theorem empty_slot_emits_nothing slot role :
  live slot = false -> live_emit (slot,role) = [].
Proof. intro Empty; unfold live_emit; cbn; now rewrite Empty. Qed.
Theorem legacy_emission_is_included aliases entry :
  incl (emit points live aliases entry) (live_emit entry).
Proof.
  destruct entry as [slot role]; unfold emit,live_emit; cbn.
  destruct (live slot), (aliases slot); cbn; unfold incl; auto; contradiction.
Qed.
Theorem legacy_seed_list_is_included aliases registrations :
  incl (slot_seeds points live aliases registrations) (live_seeds registrations).
Proof.
  intros point Member; unfold slot_seeds in Member; apply in_flat_map in Member.
  destruct Member as [entry [Registered Point]].
  unfold live_seeds; apply in_flat_map; exists entry; split; [exact Registered|].
  apply (legacy_emission_is_included aliases); exact Point.
Qed.
Theorem live_decoder_matches_typed_stage f cut is_current expression :
  live_seeds (native_registrations (tag f) (status f) cut is_current expression) =
  live_seeds (frame_registrations f cut is_current expression).
Proof. now rewrite native_registrations_exact. Qed.
End LocalProjection.

Section GlobalProjection.
Variable points : nat -> resume_role -> list nat.
Variable live : nat -> slot_name -> bool.
Definition live_native_for view :=
  live_seeds (points (view_node view)) (live (view_node view))
    (native_registrations (tag (view_frame view)) (status (view_frame view))
      (view_cut view) (view_current view) (view_expression view)).
Definition live_typed_for view :=
  live_seeds (points (view_node view)) (live (view_node view))
    (frame_registrations (view_frame view) (view_cut view) (view_current view) (view_expression view)).
Definition all_live_native_seeds views := flat_map live_native_for views.
Definition all_live_typed_seeds views := flat_map live_typed_for views.
Theorem all_live_global_decoder_exact views :
  all_live_native_seeds views = all_live_typed_seeds views.
Proof.
  unfold all_live_native_seeds,all_live_typed_seeds; apply flat_map_ext; intro view.
  unfold live_native_for,live_typed_for; apply live_decoder_matches_typed_stage.
Qed.
Theorem every_registered_live_slot_is_seeded views view slot role point :
  In view views ->
  In (slot,role) (frame_registrations (view_frame view) (view_cut view) (view_current view) (view_expression view)) ->
  live (view_node view) slot = true -> In point (points (view_node view) role) ->
  In point (all_live_native_seeds views).
Proof.
  intros View Member Live Point; unfold all_live_native_seeds; apply in_flat_map.
  exists view; split; [exact View|]. unfold live_native_for; rewrite native_registrations_exact.
  eapply every_live_slot_is_seeded; eauto.
Qed.
Theorem legacy_global_frontier_is_included aliases views :
  incl (global_native_seeds points live aliases views) (all_live_native_seeds views).
Proof.
  intros point Member; unfold global_native_seeds in Member; apply in_flat_map in Member.
  destruct Member as [view [View Point]].
  unfold all_live_native_seeds; apply in_flat_map; exists view; split; [exact View|].
  unfold native_seeds_for in Point; unfold live_native_for.
  apply (legacy_seed_list_is_included (points (view_node view)) (live (view_node view))
    (aliases (view_node view))); exact Point.
Qed.
Theorem all_live_false_scan_excludes_registered_resume vertices successors target
    (inside : forall x, In x vertices -> incl (successors x) vertices)
    fuel current views view slot role point last :
  incl (current ++ all_live_native_seeds views) vertices ->
  scan successors target fuel (initial (current ++ all_live_native_seeds views)) = Some false ->
  In view views ->
  In (slot,role) (frame_registrations (view_frame view) (view_cut view) (view_current view) (view_expression view)) ->
  live (view_node view) slot = true -> In point (points (view_node view) role) ->
  demand_path (edge successors) point last -> target last <> true.
Proof.
  intros Domain Scan View Member Live Point Path.
  eapply (@false_scan_excludes_every_target_path vertices successors target inside
    fuel (initial (current ++ all_live_native_seeds views))).
  - apply initial_well_formed; exact Domain.
  - apply initial_scanned_safe.
  - exact Scan.
  - apply initial_covers_all_seeds; apply in_or_app; right.
    eapply every_registered_live_slot_is_seeded; eauto.
  - exact Path.
Qed.
End GlobalProjection.

Print Assumptions every_live_slot_is_seeded.
Print Assumptions empty_slot_emits_nothing.
Print Assumptions legacy_emission_is_included.
Print Assumptions legacy_seed_list_is_included.
Print Assumptions live_decoder_matches_typed_stage.
Print Assumptions all_live_global_decoder_exact.
Print Assumptions every_registered_live_slot_is_seeded.
Print Assumptions legacy_global_frontier_is_included.
Print Assumptions all_live_false_scan_excludes_registered_resume.
