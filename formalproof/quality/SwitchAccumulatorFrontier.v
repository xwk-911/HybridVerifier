From Coq Require Import List Arith Bool.
From HybridQCP Require Import DemandPrefix.
From FiniteQueueQuality Require Import FiniteDemandQueue.
Import ListNotations.
Set Implicit Arguments.

Inductive dispatch_kind := CaseSite | DefaultSite | OtherSite.
Record dispatch_site := DispatchSite {
  site_owner : nat;
  site_kind : dispatch_kind;
  site_seen : bool;
  site_before : nat;
  site_body_entry : nat
}.

Definition site_points owner site :=
  if Nat.eqb (site_owner site) owner then
    match site_kind site with
    | CaseSite => if site_seen site then [] else [site_before site]
    | DefaultSite => [site_body_entry site]
    | OtherSite => []
    end
  else [].
Definition dispatch_points owner sites := flat_map (site_points owner) sites.
(* A nonempty unmatched-dispatch accumulator remains live even when its native
   wrapper is also the current expression state. Pointer equality is not a
   reason to discard this separate negative continuation. *)
Definition accumulator_seeds (live : bool) (_aliases_current : bool) owner sites :=
  if live then dispatch_points owner sites else [].

(* Independent operational slot obligations: remaining cases resume before
   their expression; a default resumes at its body. Nested-switch owners and
   already matched/visited cases do not belong to this dispatch accumulator. *)
Inductive remaining_dispatch owner sites : nat -> Prop :=
| RemainingCase site : In site sites -> site_owner site = owner ->
    site_kind site = CaseSite -> site_seen site = false ->
    remaining_dispatch owner sites (site_before site)
| RemainingDefault site : In site sites -> site_owner site = owner ->
    site_kind site = DefaultSite ->
    remaining_dispatch owner sites (site_body_entry site).

Theorem dispatch_points_cover_remaining owner sites point :
  remaining_dispatch owner sites point -> In point (dispatch_points owner sites).
Proof.
  intro Resume; destruct Resume.
  - unfold dispatch_points; apply in_flat_map; exists site; split; [assumption|].
    unfold site_points; rewrite H0, Nat.eqb_refl, H1, H2; now left.
  - unfold dispatch_points; apply in_flat_map; exists site; split; [assumption|].
    unfold site_points; rewrite H0, Nat.eqb_refl, H1; now left.
Qed.

Theorem dispatch_points_have_a_remaining_owner owner sites point :
  In point (dispatch_points owner sites) -> remaining_dispatch owner sites point.
Proof.
  unfold dispatch_points; intro Member; apply in_flat_map in Member.
  destruct Member as [site [Member Seed]].
  unfold site_points in Seed; destruct (Nat.eqb (site_owner site) owner) eqn:Owner;
    [apply Nat.eqb_eq in Owner|contradiction].
  destruct (site_kind site) eqn:Kind.
  - destruct (site_seen site) eqn:Seen; [contradiction|].
    destruct Seed as [Equal|Bad]; [subst; econstructor; eauto|contradiction].
  - destruct Seed as [Equal|Bad]; [subst; eapply RemainingDefault; eauto|contradiction].
  - contradiction.
Qed.

Theorem live_alias_retains_every_dispatch owner sites point :
  remaining_dispatch owner sites point ->
  In point (accumulator_seeds true true owner sites).
Proof. apply dispatch_points_cover_remaining. Qed.

Theorem alias_identity_does_not_change_dispatch live owner sites :
  accumulator_seeds live true owner sites = accumulator_seeds live false owner sites.
Proof. reflexivity. Qed.

Theorem empty_accumulator_has_no_seed aliases owner sites :
  accumulator_seeds false aliases owner sites = [].
Proof. reflexivity. Qed.

Theorem default_ignores_case_seen owner sites site aliases :
  In site sites -> site_owner site = owner -> site_kind site = DefaultSite ->
  In (site_body_entry site) (accumulator_seeds true aliases owner sites).
Proof. intros; apply dispatch_points_cover_remaining; eapply RemainingDefault; eauto. Qed.

Theorem visited_case_has_no_local_dispatch_seed owner site :
  site_kind site = CaseSite -> site_seen site = true -> site_points owner site = [].
Proof.
  intros Kind Seen; unfold site_points; destruct (Nat.eqb (site_owner site) owner);
    [now rewrite Kind, Seen|reflexivity].
Qed.

Section QueueConnection.
Variable vertices : list nat.
Variable successors : nat -> list nat.
Variable target : nat -> bool.
Hypothesis successors_inside : forall x, In x vertices -> incl (successors x) vertices.

Theorem false_scan_excludes_remaining_explicit_targets fuel aliases owner sites point last :
  incl (accumulator_seeds true aliases owner sites) vertices ->
  scan successors target fuel (initial (accumulator_seeds true aliases owner sites)) = Some false ->
  remaining_dispatch owner sites point ->
  demand_path (edge successors) point last -> target last <> true.
Proof.
  intros Domain Scan Resume Path.
  eapply (@false_scan_excludes_every_target_path vertices successors target successors_inside
    fuel (initial (accumulator_seeds true aliases owner sites))).
  - apply initial_well_formed; exact Domain.
  - apply initial_scanned_safe.
  - exact Scan.
  - apply initial_covers_all_seeds; apply dispatch_points_cover_remaining; exact Resume.
  - exact Path.
Qed.
End QueueConnection.

(* A switch without a declared default has a separate unmatched continuation
   to its EXIT join. Enumerating explicit labels alone does not cover it. *)
Definition default_belongs owner site :=
  Nat.eqb (site_owner site) owner &&
  match site_kind site with DefaultSite => true | _ => false end.
Definition has_default owner sites := existsb (default_belongs owner) sites.
Definition complete_seeds (live : bool) (_aliases_current : bool) owner sites exit :=
  if live then dispatch_points owner sites ++
    (if has_default owner sites then [] else [exit]) else [].
Inductive switch_resume owner sites exit : nat -> Prop :=
| ResumeExplicit point : remaining_dispatch owner sites point ->
    switch_resume owner sites exit point
| ResumeImplicitExit : has_default owner sites = false ->
    switch_resume owner sites exit exit.

Theorem complete_points_cover_resume aliases owner sites exit point :
  switch_resume owner sites exit point ->
  In point (complete_seeds true aliases owner sites exit).
Proof.
  intro Resume; destruct Resume; unfold complete_seeds; cbn.
  - apply in_or_app; left; now apply dispatch_points_cover_remaining.
  - apply in_or_app; right; rewrite H; now left.
Qed.

Theorem complete_points_have_resume aliases owner sites exit point :
  In point (complete_seeds true aliases owner sites exit) ->
  switch_resume owner sites exit point.
Proof.
  unfold complete_seeds; cbn; intro Seed; apply in_app_or in Seed.
  destruct Seed as [Explicit|Implicit].
  - apply ResumeExplicit; now apply dispatch_points_have_a_remaining_owner.
  - destruct (has_default owner sites) eqn:Default; [contradiction|].
    destruct Implicit as [Equal|Bad]; [subst; now apply ResumeImplicitExit|contradiction].
Qed.

Theorem complete_alias_independent live owner sites exit :
  complete_seeds live true owner sites exit = complete_seeds live false owner sites exit.
Proof. reflexivity. Qed.

Theorem no_default_exit_retained aliases owner sites exit :
  has_default owner sites = false -> In exit (complete_seeds true aliases owner sites exit).
Proof. intro Missing; apply complete_points_cover_resume; now apply ResumeImplicitExit. Qed.

Theorem declared_default_is_detected owner sites site :
  In site sites -> site_owner site = owner -> site_kind site = DefaultSite ->
  has_default owner sites = true.
Proof.
  intros Member Owner Kind; unfold has_default; apply existsb_exists.
  exists site; split; [exact Member|]. unfold default_belongs.
  now rewrite Owner, Nat.eqb_refl, Kind.
Qed.

Theorem full_false_scan_excludes_switch_targets vertices successors target
    (inside : forall x, In x vertices -> incl (successors x) vertices)
    fuel aliases owner sites exit point last :
  incl (complete_seeds true aliases owner sites exit) vertices ->
  scan successors target fuel (initial (complete_seeds true aliases owner sites exit)) = Some false ->
  switch_resume owner sites exit point ->
  demand_path (edge successors) point last -> target last <> true.
Proof.
  intros Domain Scan Resume Path.
  eapply (@false_scan_excludes_every_target_path vertices successors target inside
    fuel (initial (complete_seeds true aliases owner sites exit))).
  - apply initial_well_formed; exact Domain.
  - apply initial_scanned_safe.
  - exact Scan.
  - apply initial_covers_all_seeds; eapply complete_points_cover_resume; exact Resume.
  - exact Path.
Qed.

Print Assumptions dispatch_points_cover_remaining.
Print Assumptions dispatch_points_have_a_remaining_owner.
Print Assumptions live_alias_retains_every_dispatch.
Print Assumptions alias_identity_does_not_change_dispatch.
Print Assumptions empty_accumulator_has_no_seed.
Print Assumptions default_ignores_case_seen.
Print Assumptions visited_case_has_no_local_dispatch_seed.
Print Assumptions false_scan_excludes_remaining_explicit_targets.
Print Assumptions complete_points_cover_resume.
Print Assumptions complete_points_have_resume.
Print Assumptions complete_alias_independent.
Print Assumptions no_default_exit_retained.
Print Assumptions declared_default_is_detected.
Print Assumptions full_false_scan_excludes_switch_targets.
