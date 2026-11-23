From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume
  MemoryFrame HybridEffects ScopeExitCPS ObjectAllocation.
Import ListNotations.
Set Implicit Arguments.

(* A candidate is not an assertion component. Its original snapshot and
   resource are immutable; the accumulated effects are proof inputs, never
   additional POST facts. NL remains governed by its separate updater rule. *)
Inductive retention_origin := RetainOwned | RetainObserved.

Definition retention_witness pred rho r events before :=
  exists p, subperm p (wperm before) /\
    resource_meaning pred rho r (wmem before) p /\
    (forall a, p a -> events_preserve events a).

Definition apart_from_resource pred rho p r :=
  forall m q, resource_meaning pred rho r m q -> disjoint p q.

(* H requires a separating witness compatible with the resources present at
   restoration. H? deliberately has no such mutual-separation requirement. *)
Definition owned_retention_witness pred rho r events retained before :=
  exists p, subperm p (wperm before) /\
    resource_meaning pred rho r (wmem before) p /\
    (forall a, p a -> events_preserve events a) /\
    Forall (apart_from_resource pred rho p) retained.

Definition retention_goal origin pred rho r events retained before :=
  match origin with
  | RetainOwned => owned_retention_witness pred rho r events retained before
  | RetainObserved => retention_witness pred rho r events before
  end.

Definition retention_vc loc original origin pred r events retained :=
  HVC loc original (fun rho before =>
    retention_goal origin pred rho r events retained before).

Definition restore_retained origin r s :=
  match origin with
  | RetainOwned => with_heaps s (r :: h (freeze s)) (hopt (freeze s))
  | RetainObserved => with_heaps s (h (freeze s)) (r :: hopt (freeze s))
  end.

Lemma retained_resource_after_trace pred rho r events before after p :
  predicates_local pred -> traced_frame events before after ->
  subperm p (wperm before) -> resource_meaning pred rho r (wmem before) p ->
  (forall a, p a -> events_preserve events a) ->
  subperm p (wperm after) /\ resource_meaning pred rho r (wmem after) p.
Proof.
  intros Local Trace Sub Resource Away.
  assert (forall a, p a -> wperm after a /\ wmem before a = wmem after a) as Frame.
  { intros a Own; apply (traced_memory Trace); auto. }
  split.
  - intros a Own; exact (proj1 (Frame a Own)).
  - eapply resource_local; [exact Local| |exact Resource].
    intros a Own; exact (proj2 (Frame a Own)).
Qed.

Lemma apart_from_heap pred rho p hs :
  Forall (apart_from_resource pred rho p) hs ->
  forall m q, heap_meaning pred rho hs m q -> disjoint p q.
Proof.
  intro Apart; induction Apart as [|r hs Head Tail IH]; intros m q Heap.
  - intros a _ Own; exact (Heap a Own).
  - destruct Heap as [pr [ph [D [Join [R H]]]]].
    intros a Own Other; apply Join in Other; destruct Other as [Other|Other].
    + exact (Head m pr R a Own Other).
    + exact (IH m ph H a Own Other).
Qed.

Theorem restore_observed_from_all_effects pred rho r events before after s :
  predicates_local pred -> traced_frame events before after ->
  retention_witness pred rho r events before ->
  symbolic_models pred rho (freeze s) after ->
  symbolic_models pred rho (freeze (restore_retained RetainObserved r s)) after.
Proof.
  intros Local Trace [p [Sub [Resource Away]]] [H [O Rest]].
  destruct (@retained_resource_after_trace pred rho r events before after p
    Local Trace Sub Resource Away) as [Sub' Resource'].
  split; [exact H|]. split; [|exact Rest].
  constructor; [exists p; auto|exact O].
Qed.

Theorem restore_owned_from_all_effects pred rho r events before after s :
  predicates_local pred -> traced_frame events before after ->
  owned_retention_witness pred rho r events (h (freeze s)) before ->
  symbolic_models pred rho (freeze s) after ->
  symbolic_models pred rho (freeze (restore_retained RetainOwned r s)) after.
Proof.
  intros Local Trace [p [Sub [Resource [Away Apart]]]] [[ph [Sh Heap]] Rest].
  destruct (@retained_resource_after_trace pred rho r events before after p
    Local Trace Sub Resource Away) as [Sub' Resource'].
  split; [|exact Rest]. exists (union_perm p ph); split.
  - intros a [Own|Own]; auto.
  - exists p,ph; split.
    + exact (@apart_from_heap pred rho p (h (freeze s)) Apart (wmem after) ph Heap).
    + split; [intro a; reflexivity|]. split; assumption.
Qed.

(* The VC antecedent is the frozen original snapshot. Neither generated NL
   nor current POST propositions can discharge this obligation implicitly. *)
Theorem frozen_retention_vc_sound loc original origin pred nl rho r events before after s :
  predicates_local pred -> traced_frame events before after ->
  snapshot_models pred nl rho original before ->
  vc_valid pred nl (retention_vc loc original origin pred r events (h (freeze s))) ->
  symbolic_models pred rho (freeze s) after ->
  symbolic_models pred rho (freeze (restore_retained origin r s)) after.
Proof.
  intros Local Trace Original Valid Current.
  specialize (Valid rho before Original).
  destruct origin; [eapply restore_owned_from_all_effects|eapply restore_observed_from_all_effects]; eauto.
Qed.

Theorem retention_trace_composes ea eb before middle after :
  traced_frame ea before middle -> traced_frame eb middle after ->
  traced_frame (ea ++ eb) before after.
Proof. apply traced_frame_trans. Qed.

Theorem retention_witness_checks_every_fragment pred rho r ea eb before :
  retention_witness pred rho r (ea ++ eb) before <->
  exists p, subperm p (wperm before) /\
    resource_meaning pred rho r (wmem before) p /\
    (forall a, p a -> events_preserve ea a /\ events_preserve eb a).
Proof.
  unfold retention_witness, events_preserve.
  split.
  - intros [p [Sub [R Away]]]; exists p.
    split; [exact Sub|]. split; [exact R|].
    intros a Own; specialize (Away a Own); now apply Forall_app in Away.
  - intros [p [Sub [R Away]]]; exists p.
    split; [exact Sub|]. split; [exact R|].
    intros a Own; apply Forall_app; exact (Away a Own).
Qed.

Theorem later_write_forbids_old_resource events suffix a p :
  p a -> ~ (forall b, p b -> events_preserve (events ++ Wrote a :: suffix) b).
Proof.
  intros Own Away; specialize (Away a Own).
  apply Forall_app in Away as [_ Tail].
  pose proof (Forall_inv Tail) as Impossible; exact (Impossible eq_refl).
Qed.

Theorem later_consume_forbids_old_resource events suffix consumed protected a p :
  p a -> consumed a ->
  ~ (forall b, p b -> events_preserve (events ++ Called false consumed protected :: suffix) b).
Proof.
  intros Own Consumed Away; specialize (Away a Own).
  apply Forall_app in Away as [_ Tail].
  pose proof (Forall_inv Tail) as Impossible; exact (Impossible Consumed).
Qed.

Theorem observed_restoration_never_upgrades r s :
  h (freeze (restore_retained RetainObserved r s)) = h (freeze s) /\
  hopt (freeze (restore_retained RetainObserved r s)) = r :: hopt (freeze s).
Proof. split; reflexivity. Qed.

Theorem overwritten_cell_has_no_old_observation pred rho before a T old new :
  old <> new ->
  ~ holds_in (resource_meaning pred rho (Storage (Cell (Lit a) T (Some (Lit old)))))
      (written_world before a T new).
Proof.
  intros Different [p [_ [_ [Value _]]]].
  cbn in Value; unfold write in Value.
  destruct (Nat.eq_dec a a); congruence.
Qed.

(* Different source spellings/field names do not imply different locations.
   The compiler's address interpretation, including union offsets, matters. *)
Theorem aliased_write_has_no_old_observation pred rho before a b T old new :
  denote rho a = denote rho b -> denote rho old <> denote rho new ->
  ~ holds_in (resource_meaning pred rho (Storage (Cell a T (Some old))))
      (written_world before (denote rho b) T (denote rho new)).
Proof.
  intros Alias Different [p [_ [_ [Value _]]]].
  cbn in Value; rewrite Alias in Value; unfold write in Value.
  destruct (Nat.eq_dec (denote rho b) (denote rho b)); congruence.
Qed.

Theorem duplicated_owned_cell_is_invalid pred rho w a T v :
  ~ holds_in (heap_meaning pred rho
      [Storage (Cell (Lit a) T (Some (Lit v))); Storage (Cell (Lit a) T (Some (Lit v)))]) w.
Proof.
  intros [p [_ [p1 [p2 [Apart [_ [First [pr [pe [_ [Join [Second _]]]]]]]]]]]].
  destruct First as [_ [_ F1]]; destruct Second as [_ [_ F2]].
  apply (Apart a); [apply F1; reflexivity|apply Join; left; apply F2; reflexivity].
Qed.

Theorem restoration_preserves_nl_and_obligations origin r s :
  eta (freeze (restore_retained origin r s)) = eta (freeze s) /\
  vcs (restore_retained origin r s) = vcs s.
Proof. destruct origin; split; reflexivity. Qed.

Print Assumptions frozen_retention_vc_sound.
Print Assumptions retention_trace_composes.
Print Assumptions retention_witness_checks_every_fragment.
Print Assumptions later_write_forbids_old_resource.
Print Assumptions later_consume_forbids_old_resource.
Print Assumptions observed_restoration_never_upgrades.
Print Assumptions overwritten_cell_has_no_old_observation.
Print Assumptions aliased_write_has_no_old_observation.
Print Assumptions duplicated_owned_cell_is_invalid.
Print Assumptions restoration_preserves_nl_and_obligations.

(* A lexical release changes bindings as well as allocation. Project its
   memory/permission step onto the original environment for the existing
   effect theorem; resource meanings do not depend on that environment.
   Current local bindings are checked separately in symbolic_models below. *)
Definition lifetime_end_event a := Called false (fun b => b=a) (fun _ => False).

Lemma lifetime_memory_frame w a :
  traced_frame [lifetime_end_event a] w (released_world w a (wenv w)).
Proof.
  constructor; [reflexivity|]. intros b Own Away.
  pose proof (Forall_inv Away) as Other; cbn in Other.
  split; [split; assumption|]. cbn; unfold released_memory.
  destruct (Nat.eq_dec b a); [contradiction|reflexivity].
Qed.

Theorem ended_alias_has_no_resource pred rho before saved a b T value :
  denote rho a = denote rho b ->
  ~ holds_in (resource_meaning pred rho (Storage (Cell a T value)))
      (released_world before (denote rho b) saved).
Proof.
  intros Alias Resource.
  pose proof (@storage_holds_cell pred rho
    (released_world before (denote rho b) saved) (Cell a T value) Resource) as [Own _].
  cbn in Own; rewrite Alias in Own; exact (proj2 Own eq_refl).
Qed.

Theorem lifetime_end_forbids_old_retention events suffix dead p :
  p dead ->
  ~ (forall a, p a -> events_preserve (events ++ lifetime_end_event dead :: suffix) a).
Proof.
  intros Own; apply (@later_consume_forbids_old_resource events suffix
    (fun a=>a=dead) (fun _=>False) dead p Own eq_refl).
Qed.

Lemma retained_resource_after_lifetime_end pred rho r before saved dead p :
  predicates_local pred ->
  subperm p (wperm before) -> resource_meaning pred rho r (wmem before) p ->
  (forall a, p a -> events_preserve [lifetime_end_event dead] a) ->
  subperm p (wperm (released_world before dead saved)) /\
  resource_meaning pred rho r (wmem (released_world before dead saved)) p.
Proof.
  intros Local Sub Resource Away.
  exact (@retained_resource_after_trace pred rho r [lifetime_end_event dead]
    before (released_world before dead (wenv before)) p Local
    (lifetime_memory_frame before dead) Sub Resource Away).
Qed.

Theorem restore_observed_after_lifetime_end pred rho r before saved dead s :
  predicates_local pred -> retention_witness pred rho r [lifetime_end_event dead] before ->
  symbolic_models pred rho (freeze s) (released_world before dead saved) ->
  symbolic_models pred rho (freeze (restore_retained RetainObserved r s))
    (released_world before dead saved).
Proof.
  intros Local [p [Sub [Resource Away]]] [H [O Rest]].
  destruct (@retained_resource_after_lifetime_end pred rho r before saved dead p
    Local Sub Resource Away) as [Sub' Resource'].
  split; [exact H|]. split; [|exact Rest].
  constructor; [exists p; auto|exact O].
Qed.

Theorem restore_owned_after_lifetime_end pred rho r before saved dead s :
  predicates_local pred ->
  owned_retention_witness pred rho r [lifetime_end_event dead] (h (freeze s)) before ->
  symbolic_models pred rho (freeze s) (released_world before dead saved) ->
  symbolic_models pred rho (freeze (restore_retained RetainOwned r s))
    (released_world before dead saved).
Proof.
  intros Local [p [Sub [Resource [Away Apart]]]] [[ph [Sh Heap]] Rest].
  destruct (@retained_resource_after_lifetime_end pred rho r before saved dead p
    Local Sub Resource Away) as [Sub' Resource'].
  split; [|exact Rest]. exists (union_perm p ph); split.
  - intros a [Own|Own]; auto.
  - exists p,ph; split.
    + exact (@apart_from_heap pred rho p (h (freeze s)) Apart
        (wmem (released_world before dead saved)) ph Heap).
    + split; [intro a; reflexivity|]. split; assumption.
Qed.

Theorem frozen_scope_retention_vc_sound loc original origin pred nl rho r before saved dead s :
  predicates_local pred -> snapshot_models pred nl rho original before ->
  vc_valid pred nl (retention_vc loc original origin pred r [lifetime_end_event dead] (h (freeze s))) ->
  symbolic_models pred rho (freeze s) (released_world before dead saved) ->
  symbolic_models pred rho (freeze (restore_retained origin r s))
    (released_world before dead saved).
Proof.
  intros Local Original Valid Current; specialize (Valid rho before Original).
  destruct origin; [eapply restore_owned_after_lifetime_end|eapply restore_observed_after_lifetime_end]; eauto.
Qed.

(* Address reuse is legitimate after release, but cannot rebase its freshness
   across the old allocation. Nor does later reuse erase the release event
   from lifetime_end_forbids_old_retention above. Logical slots, not C bytes. *)
Theorem released_owned_address_is_not_fresh_from_entry before dead width :
  wperm before dead -> 0<width -> ~ object_fresh before dead width.
Proof.
  intros Own Positive [_ Fresh].
  destruct (Fresh dead ltac:(unfold slot_region; lia)) as [_ Absent].
  exact (Absent Own).
Qed.

Print Assumptions lifetime_memory_frame.
Print Assumptions ended_alias_has_no_resource.
Print Assumptions lifetime_end_forbids_old_retention.
Print Assumptions retained_resource_after_lifetime_end.
Print Assumptions restore_observed_after_lifetime_end.
Print Assumptions restore_owned_after_lifetime_end.
Print Assumptions frozen_scope_retention_vc_sound.
Print Assumptions released_owned_address_is_not_fresh_from_entry.
