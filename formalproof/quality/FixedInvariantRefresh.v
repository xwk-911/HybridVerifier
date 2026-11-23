From Coq Require Import List.
From HybridQCP Require Import SymbolicState EvalModes PredicateConsume.
Import ListNotations.
Set Implicit Arguments.

(* The native partial-loop constructor already installed its declared fixed
   target and retained initialization/back-edge obligations. This models only
   the subsequent NL refresh, not the invariant elaborator or its soundness.
   Native string/slot decoding and exact mode/path guards remain interfaces. *)
Definition fixed_refresh_ready before after fixed (pending : list nat) :=
  eta (freeze before) = [] /\ eta (freeze after) = fixed /\ pending = [].

(* Canonical refresh retains every installed fixed clause and every carried
   input clause. Arbitrary oracle additions are not claimed equal to this
   canonical refresh. The optimized path derives no additional NL facts. *)
Definition canonical_fixed_refresh before after fixed :=
  with_eta after (fixed ++ eta (freeze before)).

Lemma installed_eta_identity after fixed :
  eta (freeze after) = fixed -> with_eta after fixed = after.
Proof.
  destruct after as [[mode atoms heap optimistic bindings pure] debts].
  cbn; intros <-; reflexivity.
Qed.

Theorem fixed_refresh_exact before after fixed pending :
  fixed_refresh_ready before after fixed pending ->
  canonical_fixed_refresh before after fixed = after.
Proof.
  intros [Empty [Installed Pending]].
  unfold canonical_fixed_refresh; rewrite Empty, app_nil_r.
  now apply installed_eta_identity.
Qed.

Theorem fixed_refresh_preserves_all_components before after fixed pending :
  fixed_refresh_ready before after fixed pending ->
  freeze (canonical_fixed_refresh before after fixed) = freeze after /\
  vcs (canonical_fixed_refresh before after fixed) = vcs after.
Proof. intros Ready; rewrite (fixed_refresh_exact Ready); auto. Qed.

Theorem fixed_refresh_models_iff pred nl rho before after fixed pending w :
  fixed_refresh_ready before after fixed pending ->
  (models pred nl rho (canonical_fixed_refresh before after fixed) w <->
   models pred nl rho after w).
Proof. intros Ready; rewrite (fixed_refresh_exact Ready); tauto. Qed.

Theorem fixed_refresh_continuation_equal (A : Type)
    (Q : state -> list hybrid_vc -> A) before after fixed pending log :
  fixed_refresh_ready before after fixed pending ->
  Q (canonical_fixed_refresh before after fixed) log = Q after log.
Proof. intros Ready; now rewrite (fixed_refresh_exact Ready). Qed.

Theorem carried_nl_requires_fallback before after fixed pending :
  eta (freeze before) <> [] -> ~fixed_refresh_ready before after fixed pending.
Proof. unfold fixed_refresh_ready; intuition. Qed.

Theorem pending_requires_fallback before after fixed pending :
  pending <> [] -> ~fixed_refresh_ready before after fixed pending.
Proof. unfold fixed_refresh_ready; intuition. Qed.

Theorem additional_mutable_nl_requires_fallback before after fixed pending :
  eta (freeze after) <> fixed -> ~fixed_refresh_ready before after fixed pending.
Proof. unfold fixed_refresh_ready; intuition. Qed.

Theorem fixed_refresh_cannot_create_invariant_truth pred nl rho before after fixed pending w :
  fixed_refresh_ready before after fixed pending ->
  ~models pred nl rho after w ->
  ~models pred nl rho (canonical_fixed_refresh before after fixed) w.
Proof. intros Ready; now rewrite (fixed_refresh_exact Ready). Qed.

Print Assumptions installed_eta_identity.
Print Assumptions fixed_refresh_exact.
Print Assumptions fixed_refresh_preserves_all_components.
Print Assumptions fixed_refresh_models_iff.
Print Assumptions fixed_refresh_continuation_equal.
Print Assumptions carried_nl_requires_fallback.
Print Assumptions pending_requires_fallback.
Print Assumptions additional_mutable_nl_requires_fallback.
Print Assumptions fixed_refresh_cannot_create_invariant_truth.
