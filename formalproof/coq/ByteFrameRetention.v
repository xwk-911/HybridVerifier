From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume
  MemoryFrame HybridEffects ObjectAllocation DelayedFrameRetention SymbolicFrameRetention.
Import ListNotations.
Set Implicit Arguments.

(* Exact formula emitted by HybridByteApartGoal: half-open native ranges.
   Field names and base-pointer inequality supply no range-separation premise. *)
Record symbolic_byte_range := ByteRange { range_begin : term; range_width : term }.
Definition byte_region rho range : permission :=
  slot_region (denote rho (range_begin range)) (denote rho (range_width range)).
Definition native_byte_apart rho first second :=
  denote rho (range_begin first) + denote rho (range_width first) <= denote rho (range_begin second) \/
  denote rho (range_begin second) + denote rho (range_width second) <= denote rho (range_begin first).

Theorem native_byte_apart_is_disjoint rho first second :
  native_byte_apart rho first second -> disjoint (byte_region rho first) (byte_region rho second).
Proof. unfold native_byte_apart, disjoint, byte_region, slot_region; intros Apart a First Second; lia. Qed.

Theorem native_byte_apart_complete_for_positive_ranges rho first second :
  0 < denote rho (range_width first) -> 0 < denote rho (range_width second) ->
  disjoint (byte_region rho first) (byte_region rho second) -> native_byte_apart rho first second.
Proof.
  unfold native_byte_apart, disjoint, byte_region, slot_region; intros Pos1 Pos2 Away.
  destruct (le_dec (denote rho (range_begin first) + denote rho (range_width first))
    (denote rho (range_begin second))) as [Left|Left]; [auto|].
  destruct (le_dec (denote rho (range_begin second) + denote rho (range_width second))
    (denote rho (range_begin first))) as [Right|Right]; [auto|].
  exfalso; apply (Away (Nat.max (denote rho (range_begin first)) (denote rho (range_begin second)))); lia.
Qed.

Theorem unequal_byte_starts_can_overlap :
  100 <> 101 /\
  ~ native_byte_apart (fun _ => 0) (ByteRange (Lit 100) (Lit 4)) (ByteRange (Lit 101) (Lit 4)).
Proof. cbn; unfold native_byte_apart; cbn; lia. Qed.

Theorem different_field_offsets_can_collide :
  0 <> 4 /\ 104 + 0 = 100 + 4 /\
  ~ native_byte_apart (fun _ => 0) (ByteRange (Lit (104+0)) (Lit 4)) (ByteRange (Lit (100+4)) (Lit 4)).
Proof. cbn; unfold native_byte_apart; cbn; lia. Qed.

Theorem fresh_from_neighbor_is_not_fresh_from_target :
  native_byte_apart (fun _ => 0) (ByteRange (Lit 100) (Lit 8)) (ByteRange (Lit 108) (Lit 4)) /\
  native_byte_apart (fun _ => 0) (ByteRange (Lit 100) (Lit 4)) (ByteRange (Lit 104) (Lit 4)) /\
  ~ native_byte_apart (fun _ => 0) (ByteRange (Lit 104) (Lit 4)) (ByteRange (Lit 104) (Lit 4)).
Proof. unfold native_byte_apart; cbn; lia. Qed.

(* A byte world and a checked local projection into the existing typed-slot
   world. The decoder is an explicit function of ALL bytes in the typed span;
   no axiom supplies preservation. Fixed type/width maps and decoding/native
   layout correspondence are representation inputs, not proved C front-end
   facts. Allocation generations are not modeled by this projection. *)
Record byte_world := ByteWorld {
  byte_memory : nat -> option nat;
  byte_permission : permission;
  byte_environment : cenv
}.
Fixpoint span_bytes (memory : nat -> option nat) begin width : list (option nat) :=
  match width with
  | 0 => []
  | S rest => memory begin :: span_bytes memory (S begin) rest
  end.
Definition project_byte_world (widths types : nat -> nat)
    (decode : nat -> list (option nat) -> option (nat * option nat)) before :=
  World (fun a => decode (types a) (span_bytes (byte_memory before) a (widths a)))
    (fun a => 0 < widths a /\ forall b, slot_region a (widths a) b -> byte_permission before b)
    (byte_environment before).

Record byte_trace_frame rho effects before after : Prop := ByteTraceFrame {
  byte_frame_environment : byte_environment after = byte_environment before;
  byte_frame_memory : forall a, byte_permission before a ->
    Forall (fun effect => ~ byte_region rho effect a) effects ->
    byte_permission after a /\ byte_memory before a = byte_memory after a
}.

(* A typed cell is invalidated when ANY byte of its span is affected. A
   Wrote-at-base point event would miss writes into the middle of the cell.
   Called false is the existing model's general consumed-footprint event. *)
Definition range_projection_event widths rho range :=
  Called false (fun a => exists b, slot_region a (widths a) b /\ byte_region rho range b)
    (fun _ => False).
Definition project_byte_effects widths effects : symbolic_effect_trace :=
  fun rho => map (range_projection_event widths rho) effects.

Lemma projected_effects_protect_whole_span widths rho effects a :
  events_preserve (project_byte_effects widths effects rho) a <->
  forall b, slot_region a (widths a) b -> Forall (fun effect => ~byte_region rho effect b) effects.
Proof.
  unfold events_preserve, project_byte_effects.
  induction effects as [|effect rest IH]; cbn.
  - split; intros; constructor.
  - split.
    + intros Guard b Span.
      pose proof (Forall_inv Guard) as Away.
      pose proof (Forall_inv_tail Guard) as Tail; constructor.
      * intro Hit; apply Away; exists b; auto.
      * apply IH; assumption.
    + intro Protected; constructor.
      * intros [b [Span Hit]]; pose proof (Forall_inv (Protected b Span)); contradiction.
      * apply IH; intros b Span; exact (Forall_inv_tail (Protected b Span)).
Qed.

Lemma span_bytes_agree first second begin width :
  (forall a, slot_region begin width a -> first a = second a) ->
  span_bytes first begin width = span_bytes second begin width.
Proof.
  revert begin; induction width as [|width IH]; intros begin Agree; cbn; [reflexivity|].
  rewrite (Agree begin ltac:(unfold slot_region; lia)); f_equal.
  apply IH; intros a Span; apply Agree; unfold slot_region in *; lia.
Qed.

Theorem byte_frame_projects_to_typed_trace widths types decode rho effects before after :
  byte_trace_frame rho effects before after ->
  traced_frame (project_byte_effects widths effects rho)
    (project_byte_world widths types decode before) (project_byte_world widths types decode after).
Proof.
  intros [Env Frame]; constructor; [exact Env|].
  intros a [Positive Owned] Away.
  pose proof (proj1 (@projected_effects_protect_whole_span widths rho effects a) Away) as Protected.
  assert (forall b, slot_region a (widths a) b ->
    byte_permission after b /\ byte_memory before b = byte_memory after b) as Bytes.
  { intros b Span; apply Frame; [apply Owned|apply Protected]; exact Span. }
  split.
  - split; [exact Positive|]. intros b Span; exact (proj1 (Bytes b Span)).
  - cbn; f_equal; apply span_bytes_agree; intros b Span; exact (proj2 (Bytes b Span)).
Qed.

Theorem frozen_byte_retention_sound widths types decode rho effects before after
    loc original origin pred nl r current :
  predicates_local pred -> byte_trace_frame rho effects before after ->
  snapshot_models pred nl rho original (project_byte_world widths types decode before) ->
  vc_valid pred nl (symbolic_retention_vc loc original origin pred r
    (project_byte_effects widths effects) (h (freeze current))) ->
  symbolic_models pred rho (freeze current) (project_byte_world widths types decode after) ->
  symbolic_models pred rho (freeze (restore_retained origin r current))
    (project_byte_world widths types decode after).
Proof.
  intros Local Trace Original Valid Current.
  eapply frozen_symbolic_retention_sound; [exact Local| |exact Original|exact Valid|exact Current].
  apply byte_frame_projects_to_typed_trace; exact Trace.
Qed.

(* Connect the emitted apart facts to the observed CELL retention goal. Its
   width must agree with the projection at the frozen candidate address.
   This does not convert H? into owned H. Owned restoration still separately
   requires separation from every retained owned resource. *)
Theorem native_byte_apart_proves_observed_cell_goal pred rho a T value width widths effects w :
  widths (denote rho a) = denote rho width ->
  holds_in (resource_meaning pred rho (Storage (Cell a T value))) w ->
  Forall (native_byte_apart rho (ByteRange a width)) effects ->
  retention_goal RetainObserved pred rho (Storage (Cell a T value))
    (project_byte_effects widths effects rho) [] w.
Proof.
  intros Width [p [Sub Resource]] Apart.
  exists p; split; [exact Sub|]. split; [exact Resource|].
  assert (forall x, p x <-> x = denote rho a) as Shape.
  { destruct value; destruct Resource as [_ [_ Shape]]; exact Shape. }
  intros x Own; apply Shape in Own; subst x.
  apply (proj2 (@projected_effects_protect_whole_span widths rho effects (denote rho a))); intros b Span.
  apply Forall_forall; intros effect Member Hit.
  apply Forall_forall with (x:=effect) in Apart; [|exact Member].
  eapply native_byte_apart_is_disjoint; [exact Apart| |exact Hit].
  unfold byte_region; cbn; rewrite <- Width; exact Span.
Qed.

Theorem symbolic_byte_ranges_stable_under_agreement rho rho' range :
  agree_on (term_vars (range_begin range) ++ term_vars (range_width range)) rho rho' ->
  forall a, byte_region rho range a <-> byte_region rho' range a.
Proof.
  intros Agree a.
  assert (denote rho (range_begin range) = denote rho' (range_begin range)) as Begin.
  { apply term_agree; intros x Member; apply Agree, in_or_app; auto. }
  assert (denote rho (range_width range) = denote rho' (range_width range)) as Width.
  { apply term_agree; intros x Member; apply Agree, in_or_app; auto. }
  unfold byte_region; rewrite Begin,Width; reflexivity.
Qed.

Theorem projected_byte_effects_stable_under_agreement widths rho rho' effects :
  Forall (fun range => agree_on
    (term_vars (range_begin range) ++ term_vars (range_width range)) rho rho') effects ->
  forall a, events_preserve (project_byte_effects widths effects rho) a <->
    events_preserve (project_byte_effects widths effects rho') a.
Proof.
  intros Agree a; rewrite !projected_effects_protect_whole_span; split;
    intros Away b Span; apply Forall_forall; intros range Member Hit;
    pose proof (Away b Span) as Original;
    apply Forall_forall with (x:=range) in Original; [|exact Member| |exact Member];
    apply Forall_forall with (x:=range) in Agree; [|exact Member| |exact Member].
  - apply Original; apply (proj2 (@symbolic_byte_ranges_stable_under_agreement rho rho' range Agree b)); exact Hit.
  - apply Original; apply (proj1 (@symbolic_byte_ranges_stable_under_agreement rho rho' range Agree b)); exact Hit.
Qed.

Theorem scoped_byte_effects_cannot_be_rebound widths rho rho' n effects :
  Forall (fun range => below n
    (term_vars (range_begin range) ++ term_vars (range_width range))) effects ->
  agrees_below n rho rho' ->
  forall a, events_preserve (project_byte_effects widths effects rho) a <->
    events_preserve (project_byte_effects widths effects rho') a.
Proof.
  intros Scoped Agree; apply projected_byte_effects_stable_under_agreement.
  apply Forall_forall; intros range Member x Here.
  symmetry; apply Agree; apply Forall_forall with (x:=range) in Scoped; [apply Scoped,Here|exact Member].
Qed.

Print Assumptions native_byte_apart_is_disjoint.
Print Assumptions native_byte_apart_complete_for_positive_ranges.
Print Assumptions unequal_byte_starts_can_overlap.
Print Assumptions different_field_offsets_can_collide.
Print Assumptions fresh_from_neighbor_is_not_fresh_from_target.
Print Assumptions projected_effects_protect_whole_span.
Print Assumptions span_bytes_agree.
Print Assumptions byte_frame_projects_to_typed_trace.
Print Assumptions frozen_byte_retention_sound.
Print Assumptions native_byte_apart_proves_observed_cell_goal.
Print Assumptions symbolic_byte_ranges_stable_under_agreement.
Print Assumptions projected_byte_effects_stable_under_agreement.
Print Assumptions scoped_byte_effects_cannot_be_rebound.
