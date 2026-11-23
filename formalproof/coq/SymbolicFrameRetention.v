From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume
  MemoryFrame HybridEffects DelayedFrameRetention PreWriteReadPrefix.
Import ListNotations.
Set Implicit Arguments.

(* Interpret candidate AND effects under the universally quantified frozen
   valuation. A concrete trace chosen under one valuation must not be frozen
   outside this quantifier. This is a semantic interface, not a native byte
   address/effect compiler or a certificate for a solver answer. *)
Definition symbolic_effect_trace := valuation -> list memory_event.
Definition symbolic_retention_vc loc original origin pred r
    (effects : symbolic_effect_trace) retained :=
  HVC loc original (fun rho before =>
    retention_goal origin pred rho r (effects rho) retained before).

Theorem symbolic_retention_constant_trace loc original origin pred r events retained :
  symbolic_retention_vc loc original origin pred r (fun _ => events) retained =
  retention_vc loc original origin pred r events retained.
Proof. reflexivity. Qed.

Theorem symbolic_retention_uses_one_binding loc original origin pred r effects retained rho w :
  vc_goal (symbolic_retention_vc loc original origin pred r effects retained) rho w =
  retention_goal origin pred rho r (effects rho) retained w.
Proof. reflexivity. Qed.

Theorem frozen_symbolic_retention_sound loc original origin pred nl rho r effects before after s :
  predicates_local pred -> traced_frame (effects rho) before after ->
  snapshot_models pred nl rho original before ->
  vc_valid pred nl
    (symbolic_retention_vc loc original origin pred r effects (h (freeze s))) ->
  symbolic_models pred rho (freeze s) after ->
  symbolic_models pred rho (freeze (restore_retained origin r s)) after.
Proof.
  intros Local Trace Original Valid Current.
  specialize (Valid rho before Original).
  destruct origin; [eapply restore_owned_from_all_effects|eapply restore_observed_from_all_effects]; eauto.
Qed.

Definition append_symbolic_effects (first second : symbolic_effect_trace) : symbolic_effect_trace :=
  fun rho => first rho ++ second rho.

Theorem symbolic_effects_compose first second rho before middle after :
  traced_frame (first rho) before middle -> traced_frame (second rho) middle after ->
  traced_frame (append_symbolic_effects first second rho) before after.
Proof. apply traced_frame_trans. Qed.

Theorem symbolic_retention_checks_every_fragment pred rho r first second before :
  retention_witness pred rho r (append_symbolic_effects first second rho) before <->
  exists p, subperm p (wperm before) /\ resource_meaning pred rho r (wmem before) p /\
    (forall a, p a -> events_preserve (first rho) a /\ events_preserve (second rho) a).
Proof. apply retention_witness_checks_every_fragment. Qed.

Theorem symbolic_same_target_write_blocks_retention origin pred rho a T old first second retained w :
  ~ retention_goal origin pred rho (Storage (Cell a T (Some old)))
    (first rho ++ Wrote (denote rho a) :: second rho) retained w.
Proof. apply prewrite_later_target_write_blocks_retention. Qed.

(* The current write is fixed by the ACTUAL operand-prefix answers. Neither
   the retention VC nor a continuation may substitute a more convenient
   address or value. All later effects remain cumulative in suffix. *)
Definition assignment_symbolic_effects a (suffix : symbolic_effect_trace) : symbolic_effect_trace :=
  fun rho => Wrote (denote rho a) :: suffix rho.

Theorem symbolic_retention_after_actual_assignment origin pred rho r a T value suffix before middle after current :
  predicates_local pred ->
  concrete_write before (denote rho a) T (denote rho value) middle ->
  traced_frame (suffix rho) middle after ->
  retention_goal origin pred rho r (assignment_symbolic_effects a suffix rho)
    (h (freeze current)) before ->
  symbolic_models pred rho (freeze current) after ->
  symbolic_models pred rho (freeze (restore_retained origin r current)) after.
Proof.
  intros Local Write Tail Goal Current.
  assert (traced_frame (assignment_symbolic_effects a suffix rho) before after) as Trace.
  { change (traced_frame ([Wrote (denote rho a)] ++ suffix rho) before after).
    eapply traced_frame_trans; [eapply traced_write_frame; exact Write|exact Tail]. }
  destruct origin; [eapply restore_owned_from_all_effects|eapply restore_observed_from_all_effects]; eauto.
Qed.

(* A checked, non-vacuous counterexample to prematurely concretizing effects.
   Every source valuation has a != b and an observed cell at a. The symbolic
   write at b is apart. Fixing b=2 from the (a=1,b=2) valuation instead fails
   for the ALSO modeled (a=2,b=3) valuation. This is an overly strong VC, not
   an unsound restoration rule or a reason to weaken source guards. *)
Definition apart_example_resource := Storage (Cell (Sym 0) 1 (Some (Lit 7))).
Definition apart_example_source := Snapshot true [] [] [apart_example_resource] []
  [sprop_not (sprop_eq (Sym 0) (Sym 1))].
Definition apart_example_world := World (fun _ => Some (1,Some 7)) (fun _ => True) (fun _ => None).
Definition apart_example_valuation (a b : nat) : valuation :=
  fun x => if Nat.eq_dec x 0 then a else b.

Theorem symbolic_apart_example_valid pred nl loc :
  vc_valid pred nl (symbolic_retention_vc loc apart_example_source RetainObserved pred
    apart_example_resource (fun rho => [Wrote (rho 1)]) []).
Proof.
  intros rho w Source.
  pose proof (@snapshot_resource_holds pred nl rho apart_example_source w
    apart_example_resource Source (or_intror (or_introl eq_refl))) as Resource.
  destruct Source as [_ [_ [_ [Pure _]]]].
  pose proof (Forall_inv Pure) as Apart; cbn in Apart.
  destruct Resource as [p [Sub Holds]].
  exists p; split; [exact Sub|]. split; [exact Holds|].
  destruct Holds as [_ [_ Shape]]. intros a Own.
  constructor; [|constructor]. cbn; apply Shape in Own; subst a; exact Apart.
Qed.

Lemma apart_example_source_modeled pred nl a b :
  a <> 0 -> a <> b ->
  snapshot_models pred nl (apart_example_valuation a b) apart_example_source apart_example_world.
Proof.
  intros Nonzero Apart.
  assert (apart_example_valuation a b 0 = a) as A by reflexivity.
  assert (apart_example_valuation a b 1 = b) as B by reflexivity.
  unfold snapshot_models, apart_example_source; cbn.
  split.
  - exists (fun _ => False); split; [intros x Impossible; contradiction|intros x Impossible; contradiction].
  - split.
    + constructor; [|constructor]. exists (fun x => x=a).
      split; [intros x Own; exact I|]. cbn.
      split; [exact Nonzero|]. split; [reflexivity|intro x; reflexivity].
    + split; [constructor|]. split; [|constructor].
      constructor; [|constructor]. cbn; exact Apart.
Qed.

Theorem fixed_effect_from_other_valuation_is_not_valid pred nl loc :
  let first := apart_example_valuation 1 2 in
  snapshot_models pred nl first apart_example_source apart_example_world /\
  ~ vc_valid pred nl (retention_vc loc apart_example_source RetainObserved pred
      apart_example_resource [Wrote (first 1)] []).
Proof.
  cbn zeta; split; [apply apart_example_source_modeled; lia|].
  intro Valid.
  pose proof (@apart_example_source_modeled pred nl 2 3 ltac:(lia) ltac:(lia)) as Other.
  specialize (Valid (apart_example_valuation 2 3) apart_example_world Other).
  destruct Valid as [p [_ [Resource Away]]].
  destruct Resource as [_ [_ Shape]].
  specialize (Away 2 (proj2 (Shape 2) eq_refl)).
  pose proof (Forall_inv Away) as Impossible; exact (Impossible eq_refl).
Qed.

Print Assumptions symbolic_retention_constant_trace.
Print Assumptions symbolic_retention_uses_one_binding.
Print Assumptions frozen_symbolic_retention_sound.
Print Assumptions symbolic_effects_compose.
Print Assumptions symbolic_retention_checks_every_fragment.
Print Assumptions symbolic_same_target_write_blocks_retention.
Print Assumptions symbolic_retention_after_actual_assignment.
Print Assumptions symbolic_apart_example_valid.
Print Assumptions apart_example_source_modeled.
Print Assumptions fixed_effect_from_other_valuation_is_not_valid.
