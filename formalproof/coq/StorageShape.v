From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume MemoryFrame CallBoundary
  QuantifiedAssertions TemplateCall ProgramExec ProgramEffects.
Import ListNotations.
Set Implicit Arguments.

(* Shape forgets the value, not allocation, type, initialization or ownership.
   required_init=false permits either initialized or uninitialized contents. *)
Definition storage_shape (required_init : bool) (w : world) a T :=
  wperm w a /\ a<>0 /\ if required_init then exists v, wmem w a=Some(T,Some v)
    else exists v, wmem w a=Some(T,v).
Definition preserves_storage_outside (calls : permission) before after :=
  forall a T initialized, ~calls a -> storage_shape initialized before a T -> storage_shape initialized after a T.
Lemma shape_write w destination U value w' : concrete_write w destination U value w' ->
  forall a T initialized, storage_shape initialized w a T -> storage_shape initialized w' a T.
Proof.
  intro Write; inversion Write as [w0 a0 U0 v0 old Own Nonzero Value]; subst.
  intros a T initialized [Owned [N Shape]]; split; [exact Owned|]. split; [exact N|].
  destruct initialized; destruct Shape as [v Shape]; cbn; unfold write;
    destruct (Nat.eq_dec a destination) as [->|Different].
  - assert (T=U) by congruence; subst T; exists value; reflexivity.
  - exists v; exact Shape.
  - assert (T=U) by congruence; subst T; exists (Some value); reflexivity.
  - exists v; exact Shape.
Qed.
Lemma shape_call w pc w' : call_frame_effect w pc w' -> preserves_storage_outside pc w w'.
Proof.
  intros Frame a T initialized Not [Own [N Shape]].
  assert (subtract_perm (wperm w) pc a) as Residual by (split; assumption).
  split; [exact (call_frame_permission Frame Residual)|]. split; [exact N|].
  destruct initialized; destruct Shape as [v Value]; exists v;
    rewrite <- (call_frame_memory Frame Residual); exact Value.
Qed.
Record call_observation := CallObservation {
  observed_function : nat;
  observed_arguments : list nat;
  observed_before : world;
  observed_footprint : permission }.
Definition observed_valid pred specs rho c :=
  subperm (observed_footprint c) (wperm (observed_before c)) /\
  formula_meaning pred rho (observed_arguments c) (requires (specs (observed_function c)))
    (wmem (observed_before c)) (observed_footprint c).
Definition call_touches (calls : list call_observation) a := exists c,
  In c calls /\ observed_footprint c a.
Lemma call_touches_app xs ys a : call_touches (xs++ys) a <-> call_touches xs a \/ call_touches ys a.
Proof. unfold call_touches; setoid_rewrite in_app_iff; firstorder. Qed.
Lemma shape_composes xs ys w w1 w2 : preserves_storage_outside (call_touches xs) w w1 ->
  preserves_storage_outside (call_touches ys) w1 w2 -> preserves_storage_outside (call_touches (xs++ys)) w w2.
Proof.
  intros A B a T initialized Away Shape; rewrite call_touches_app in Away.
  apply B; [tauto|]. apply A; [tauto|exact Shape].
Qed.

(* Extract actual CALLEE footprints separately from scalar writes. A local
   assignment may change a value while preserving its initialized typed slot;
   handing that slot to an arbitrary external callee need not preserve it. *)
Theorem effect_run_preserves_storage pred specs impl rho w p w' eff :
  program_effect_run pred specs impl rho w p w' eff -> exists calls,
    Forall (observed_valid pred specs rho) calls /\
    (forall a, call_touches calls a -> touches eff a) /\
    preserves_storage_outside (call_touches calls) w w'.
Proof.
  intro Run; induction Run.
  - exists []; split; [constructor|]. split.
    + intros a [c [[] _]].
    + intros a T initialized _ Shape; exact Shape.
  - exists []; split; [constructor|]. split.
    + intros b [c [[] _]].
    + intros b U initialized _ Shape; eapply shape_write; eauto.
  - exists [CallObservation fn values w pc]; split.
    + constructor; [split; assumption|constructor].
    + split.
      * intros a [c [[<-|[]] Own]]; exists pc; split; [left; reflexivity|exact Own].
      * intros a U initialized Away Shape.
        eapply shape_write; [exact H5|]. eapply shape_call; [exact H4| |exact Shape].
        intro Own; apply Away; exists (CallObservation fn values w pc); split; [left; reflexivity|exact Own].
  - destruct IHRun1 as [ca [Va [Sa ShapeA]]]; destruct IHRun2 as [cb [Vb [Sb ShapeB]]].
    exists (ca++cb); split; [apply Forall_app; auto|]. split.
    + intros x Touched; apply call_touches_app in Touched; apply touches_app; destruct Touched; auto.
    + apply (@shape_composes ca cb w w1 w2); assumption.
  - exact IHRun.
  - exact IHRun.
Qed.
Theorem loop_prefix_preserves_storage pred specs impl rho guard body count w w' eff :
  loop_effect_prefix pred specs impl rho guard body count w w' eff -> exists calls,
    Forall (observed_valid pred specs rho) calls /\
    (forall a, call_touches calls a -> touches eff a) /\
    preserves_storage_outside (call_touches calls) w w'.
Proof.
  intro Prefix; induction Prefix.
  - exists []; split; [constructor|]. split; [intros a [c [[] _]]|intros a T initialized _ Shape; exact Shape].
  - destruct (@effect_run_preserves_storage pred specs impl rho w body w1 e1 H1) as [ca [Va [Sa Sha]]].
    destruct IHPrefix as [cb [Vb [Sb Shb]]]; exists (ca++cb); split; [apply Forall_app; auto|]. split.
    + intros a Touched; apply call_touches_app in Touched; apply touches_app; destruct Touched; auto.
    + eapply shape_composes; eauto.
Qed.

Theorem empty_preconditions_consume_no_storage pred specs rho calls :
  (forall fn, requires(specs fn)=QEmp) -> Forall (observed_valid pred specs rho) calls ->
  forall a, ~call_touches calls a.
Proof.
  intros Empty Valid a [c [Member Own]]; apply Forall_forall with (x:=c) in Valid; [|exact Member].
  destruct Valid as [Sub Pre]; unfold observed_valid in *; rewrite Empty in Pre; exact (Pre a Own).
Qed.
