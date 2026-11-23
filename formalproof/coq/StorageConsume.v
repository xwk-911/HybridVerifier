From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume Consolidate ResourceFilter.
Import ListNotations.
Set Implicit Arguments.

Definition storage_match (check : symcheck) ps (d : cell) r :=
  match r with
  | Predicate _ _ => false
  | Storage c => Nat.eqb (ctype d) (ctype c) &&
      match contents d, contents c with
      | Some v, Some w => check ps (sprop_and (sprop_eq (address d) (address c)) (sprop_eq v w))
      | None, _ => check ps (sprop_eq (address d) (address c))
      | _, _ => false end
  end.
Definition is_storage r := match r with Storage _ => true | _ => false end.
Definition keep_access_original (hybrid : bool) (check : symcheck) ps d r :=
  match r with
  | Predicate _ _ => true
  | Storage c => if hybrid then check ps (sprop_not (sprop_eq (address c) (address d)))
      else negb (check ps (sprop_eq (address c) (address d)))
  end.
(* Explicitly delete an accepted match in precise mode. Otherwise merely
   sound/incomplete checkers need not accept the reversed address equality
   after accepting address-and-value equality in the match test. *)
Definition keep_access hybrid check ps d r :=
  keep_access_original hybrid check ps d r &&
    (if hybrid then true else negb (storage_match check ps d r)).
Definition rem_access hybrid check ps d hs :=
  match select_resource (storage_match check ps d) hs with
  | Some _ => (filter (keep_access hybrid check ps d) hs,true)
  | None => (filter (fun r => is_storage r && keep_access hybrid check ps d r) hs,false)
  end.
Definition cell_goal pred d rho w := holds_in (resource_meaning pred rho (Storage d)) w.
Definition transfer_cell w rho d := World (wmem w) (without (wperm w) (denote rho (address d))) (wenv w).

Lemma storage_match_address rho check ps d c :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  storage_match check ps d (Storage c) = true -> denote rho (address d) = denote rho (address c).
Proof.
  intros Sound Path Match; unfold storage_match in Match; apply andb_true_iff in Match as [_ Checked].
  destruct (contents d), (contents c); try discriminate;
    pose proof (Sound _ _ Checked rho Path) as E; cbn in E; tauto.
Qed.
Lemma storage_match_sound pred rho check ps d r m p :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  storage_match check ps d r = true -> resource_meaning pred rho r m p ->
  resource_meaning pred rho (Storage d) m p.
Proof.
  intros Sound Path Match Resource; destruct r as [c|]; [|discriminate].
  destruct d as [a T [v|]], c as [b U [w|]]; cbn in Match,Resource |- *;
    apply andb_true_iff in Match as [Ty Checked]; apply Nat.eqb_eq in Ty; subst U; try discriminate.
  - pose proof (Sound _ _ Checked rho Path) as [Ea Ev]. cbn in Ea,Ev. rewrite Ea,Ev; exact Resource.
  - pose proof (Sound _ _ Checked rho Path) as Ea. cbn in Ea. rewrite Ea.
    eapply initialized_implies_permission; exact Resource.
  - pose proof (Sound _ _ Checked rho Path) as Ea. cbn in Ea. rewrite Ea; exact Resource.
Qed.
Lemma keep_matched_false rho hybrid check ps d r :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  storage_match check ps d r = true -> keep_access hybrid check ps d r = false.
Proof.
  intros Sound Path Match. unfold keep_access.
  destruct hybrid.
  - destruct r as [c|]; [|discriminate]. unfold keep_access_original.
    destruct (check ps (sprop_not (sprop_eq (address c) (address d)))) eqn:E; [|reflexivity].
    exfalso. pose proof (Sound _ _ E rho Path) as Neq.
    pose proof (@storage_match_address rho check ps d c Sound Path Match) as Eq.
    apply Neq; symmetry; exact Eq.
  - rewrite Match; apply andb_false_r.
Qed.

Theorem rem_access_ordinary_sound pred rho hybrid check ps d hs m p owned :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  heap_meaning pred rho hs m p -> subperm p owned ->
  (hybrid = true \/ snd (rem_access hybrid check ps d hs) = true) ->
  exists q, subperm q (without owned (denote rho (address d))) /\
    heap_meaning pred rho (fst (rem_access hybrid check ps d hs)) m q.
Proof.
  intros Sound Path Heap Sub Allowed; unfold rem_access in *.
  destruct (select_resource (storage_match check ps d) hs) as [[hit rest]|] eqn:S; cbn in *.
  - pose proof (@select_resource_matches (storage_match check ps d) hs hit rest S) as Match.
    destruct (@select_resource_frame pred rho (storage_match check ps d) hs hit rest m p Heap S)
      as [pc [pr [Hit [Rest [D J]]]]].
    pose proof (@storage_match_sound pred rho check ps d hit m pc Sound Path Match Hit) as Target.
    pose proof (@storage_footprint pred rho d m pc Target) as OwnTarget.
    rewrite (@filter_selected (storage_match check ps d) (keep_access hybrid check ps d) hs hit rest S
      (@keep_matched_false rho hybrid check ps d hit Sound Path Match)).
    destruct (@filter_heap_subperm pred rho (keep_access hybrid check ps d) rest m pr Rest) as [q [Subq Hq]].
    exists q; split; [|exact Hq]. intros a Ha; split.
    + apply Sub,J; right; apply Subq; exact Ha.
    + intro Eq; subst a; apply (D _ OwnTarget),Subq; exact Ha.
  - destruct Allowed as [->|Bad]; [|discriminate].
    destruct (@filter_heap_away pred rho
      (fun r => is_storage r && keep_access true check ps d r) hs m p (denote rho (address d)) Heap)
      as [q [Subq [Away Hq]]].
    { intros r pr Hin Resource Keep. apply andb_true_iff in Keep as [Storage Keep].
      destruct r as [c|]; [|discriminate]. unfold keep_access,keep_access_original in Keep.
      apply andb_true_iff in Keep as [Checked _].
      pose proof (Sound _ _ Checked rho Path) as Neq.
      destruct c as [a T [v|]]; cbn in Resource,Neq; destruct Resource as [_ [_ Footprint]];
        intro Own; apply Footprint in Own; apply Neq; symmetry; exact Own. }
    exists q; split; [|exact Hq]. intros a Ha; split; [apply Sub,Subq; exact Ha|].
    intro Eq; subst a; exact (Away Ha).
Qed.

Lemma rem_access_retained hybrid check ps d hs r :
  In r (fst (rem_access hybrid check ps d hs)) -> In r hs /\ keep_access hybrid check ps d r = true.
Proof.
  unfold rem_access; destruct (select_resource (storage_match check ps d) hs); cbn;
    rewrite filter_In; intros [Hin K]; split; auto. apply andb_true_iff in K; tauto.
Qed.
Theorem rem_access_optimistic_sound pred rho check ps d hs w :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps -> storage_only hs ->
  Forall (fun r => holds_in (resource_meaning pred rho r) w) hs ->
  Forall (fun r => holds_in (resource_meaning pred rho r) (transfer_cell w rho d))
    (fst (rem_access true check ps d hs)).
Proof.
  intros Sound Path Only Holds; apply Forall_forall; intros r Hin.
  destruct (@rem_access_retained true check ps d hs r Hin) as [Old Keep].
  unfold storage_only in Only; rewrite Forall_forall in Only,Holds.
  specialize (Only r Old); destruct r as [c|]; [|contradiction].
  destruct (Holds (Storage c) Old) as [p [Sub Resource]].
  unfold keep_access,keep_access_original in Keep; apply andb_true_iff in Keep as [Checked _].
  pose proof (Sound _ _ Checked rho Path) as Neq.
  exists p; split; [|exact Resource]. intros a Ha; split; [apply Sub; exact Ha|].
  assert (a = denote rho (address c)) as Eq.
  { destruct c as [b T [v|]]; cbn in Resource |- *; destruct Resource as [_ [_ Footprint]]; apply Footprint; exact Ha. }
  rewrite Eq; exact Neq.
Qed.

Lemma rem_access_target pred rho hybrid check ps d hs w :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  (forall r, In r hs -> holds_in (resource_meaning pred rho r) w) ->
  snd (rem_access hybrid check ps d hs) = true -> cell_goal pred d rho w.
Proof.
  intros Sound Path Model Found; unfold rem_access in Found.
  destruct (select_resource (storage_match check ps d) hs) as [[hit rest]|] eqn:S; [|discriminate].
  destruct (Model hit (@select_resource_member (storage_match check ps d) hs hit rest S)) as [p [Sub Resource]].
  exists p; split; [exact Sub|]. eapply storage_match_sound; eauto.
  eapply select_resource_matches; exact S.
Qed.
Definition removed_storage s check d :=
  let f := freeze s in
  with_heaps s (fst (rem_access (isHybrid f) check (pi f) d (h f)))
    (if isHybrid f then fst (rem_access true check (pi f) d (hopt f)) else hopt f).

Lemma removed_storage_sound pred nl rho s w check d :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  (isHybrid (freeze s) = true \/ snd (rem_access (isHybrid (freeze s)) check (pi (freeze s)) d (h (freeze s))) = true) ->
  symbolic_models pred rho (freeze (removed_storage s check d)) (transfer_cell w rho d).
Proof.
  intros Sound [HH [HO [HG [HP HN]]]] [Only Precise] Allowed.
  unfold removed_storage,with_heaps,symbolic_models; cbn.
  split.
  - destruct HH as [p [Sub Heap]].
    destruct (@rem_access_ordinary_sound pred rho (isHybrid (freeze s)) check (pi (freeze s)) d
      (h (freeze s)) (wmem w) p (wperm w) Sound HP Heap Sub Allowed) as [q [Subq Hq]].
    exists q; auto.
  - split.
    + destruct (isHybrid (freeze s)) eqn:Mode.
      * eapply rem_access_optimistic_sound; eauto.
      * rewrite (Precise eq_refl); constructor.
    + split; assumption.
Qed.

Definition consume_storage_step pred check s d log : option (state * list hybrid_vc) :=
  let f := freeze s in
  let b1 := snd (rem_access (isHybrid f) check (pi f) d (h f)) in
  if isHybrid f then
    let b2 := snd (rem_access true check (pi f) d (hopt f)) in
    if b1 || b2 then Some (removed_storage s check d,log)
    else let '(s',log') := addcheck s 0 (cell_goal pred d) log in
      Some (removed_storage s' check d,log')
  else if b1 then Some (removed_storage s check d,log) else None.

Theorem consume_storage_step_sound pred nl rho s w check d log out final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  consume_storage_step pred check s d log = Some (out,final) -> log_valid pred nl final ->
  cell_goal pred d rho w /\ symbolic_models pred rho (freeze out) (transfer_cell w rho d).
Proof.
  intros Sound Model Wf Step Valid.
  pose proof Model as [HH [HO [HG [HP HN]]]].
  unfold consume_storage_step in Step.
  destruct (isHybrid (freeze s)) eqn:Mode.
  - destruct (snd (rem_access true check (pi (freeze s)) d (h (freeze s))) ||
      snd (rem_access true check (pi (freeze s)) d (hopt (freeze s)))) eqn:Found.
    + inversion Step; subst; split.
      * apply orb_true_iff in Found as [Hfound|Ofound].
        -- eapply rem_access_target; eauto. intros r Hin; eapply ordinary_member_holds; eauto.
        -- eapply rem_access_target; eauto. rewrite Forall_forall in HO; exact HO.
      * eapply removed_storage_sound; eauto.
    + inversion Step; subst; split.
      * exact (@addcheck_log_requires_frozen_goal pred nl s 0 (cell_goal pred d) log Valid rho w Model).
      * change (symbolic_models pred rho (freeze (removed_storage s check d)) (transfer_cell w rho d)).
        eapply removed_storage_sound; eauto.
  - destruct (snd (rem_access false check (pi (freeze s)) d (h (freeze s)))) eqn:Found; [|discriminate].
    inversion Step; subst; split.
    + eapply rem_access_target; eauto. intros r Hin; eapply ordinary_member_holds; eauto.
    + eapply removed_storage_sound; eauto. right; rewrite Mode; exact Found.
Qed.

Definition match_check_coherent (check : symcheck) := forall ps d c,
  storage_match check ps d (Storage c) = true ->
  check ps (sprop_eq (address c) (address d)) = true.
Definition rem_access_original hybrid check ps d hs :=
  match select_resource (storage_match check ps d) hs with
  | Some _ => (filter (keep_access_original hybrid check ps d) hs,true)
  | None => (filter (fun r => is_storage r && keep_access_original hybrid check ps d r) hs,false)
  end.
Lemma keep_access_equivalent hybrid check ps d r : match_check_coherent check ->
  keep_access hybrid check ps d r = keep_access_original hybrid check ps d r.
Proof.
  intro Coherent; unfold keep_access.
  destruct hybrid; [apply andb_true_r|].
  destruct r as [c|]; [|reflexivity].
  destruct (storage_match check ps d (Storage c)) eqn:Match; cbn.
  - unfold keep_access_original; rewrite (Coherent _ _ _ Match); reflexivity.
  - apply andb_true_r.
Qed.
Theorem rem_access_equivalent hybrid check ps d hs : match_check_coherent check ->
  rem_access_original hybrid check ps d hs = rem_access hybrid check ps d hs.
Proof.
  intro Coherent; unfold rem_access_original,rem_access;
    destruct (select_resource (storage_match check ps d) hs); f_equal;
    apply filter_ext; intro r; rewrite keep_access_equivalent; auto.
Qed.
Definition removed_storage_original s check d :=
  let f := freeze s in
  with_heaps s (fst (rem_access_original (isHybrid f) check (pi f) d (h f)))
    (if isHybrid f then fst (rem_access_original true check (pi f) d (hopt f)) else hopt f).
Lemma removed_storage_equivalent s check d : match_check_coherent check ->
  removed_storage_original s check d = removed_storage s check d.
Proof.
  intro H; unfold removed_storage_original,removed_storage; repeat rewrite rem_access_equivalent by exact H; reflexivity.
Qed.
Definition source_consume_storage_step pred check s d log : option (state * list hybrid_vc) :=
  let f := freeze s in
  let b1 := snd (rem_access_original (isHybrid f) check (pi f) d (h f)) in
  if isHybrid f then
    let b2 := snd (rem_access_original true check (pi f) d (hopt f)) in
    if b1 || b2 then Some (removed_storage_original s check d,log)
    else let '(s',log') := addcheck s 0 (cell_goal pred d) log in
      Some (removed_storage_original s' check d,log')
  else if b1 then Some (removed_storage_original s check d,log) else None.
Theorem source_storage_step_equivalent pred check s d log : match_check_coherent check ->
  source_consume_storage_step pred check s d log = consume_storage_step pred check s d log.
Proof.
  intro H; unfold source_consume_storage_step,consume_storage_step; cbn [addcheck].
  repeat rewrite rem_access_equivalent by exact H.
  repeat rewrite removed_storage_equivalent by exact H; reflexivity.
Qed.
Theorem original_storage_step_sound pred nl rho s w check d log out final :
  symcheck_sound check -> match_check_coherent check -> models pred nl rho s w -> heap_wf (freeze s) ->
  source_consume_storage_step pred check s d log = Some (out,final) -> log_valid pred nl final ->
  cell_goal pred d rho w /\ symbolic_models pred rho (freeze out) (transfer_cell w rho d).
Proof.
  intros Sound Coherent Model Wf Run Valid.
  rewrite source_storage_step_equivalent in Run by exact Coherent.
  eapply consume_storage_step_sound; eauto.
Qed.

Lemma removed_storage_heap_wf s check d :
  heap_wf (freeze s) -> heap_wf (freeze (removed_storage s check d)).
Proof.
  intros [Only Precise]; unfold heap_wf,removed_storage,with_heaps; cbn; split.
  - destruct (isHybrid (freeze s)) eqn:Mode; [|exact Only].
    unfold storage_only in *; rewrite Forall_forall in *; intros r Hin; apply Only.
    exact (proj1 (@rem_access_retained true check (pi (freeze s)) d (hopt (freeze s)) r Hin)).
  - intro E; rewrite E; apply Precise; exact E.
Qed.
Theorem consume_storage_keeps_log pred check s d log out final :
  consume_storage_step pred check s d log = Some (out,final) ->
  forall v, In v log -> In v final.
Proof.
  unfold consume_storage_step;
    destruct (isHybrid (freeze s));
    destruct (snd (rem_access true check (pi (freeze s)) d (h (freeze s))) ||
      snd (rem_access true check (pi (freeze s)) d (hopt (freeze s))));
    destruct (snd (rem_access false check (pi (freeze s)) d (h (freeze s))));
    intros E v H; inversion E; subst; cbn; auto.
Qed.
Theorem consume_storage_heap_wf pred check s d log out final :
  heap_wf (freeze s) -> consume_storage_step pred check s d log = Some (out,final) -> heap_wf (freeze out).
Proof.
  intros Wf; unfold consume_storage_step;
    destruct (isHybrid (freeze s));
    destruct (snd (rem_access true check (pi (freeze s)) d (h (freeze s))) ||
      snd (rem_access true check (pi (freeze s)) d (hopt (freeze s))));
    destruct (snd (rem_access false check (pi (freeze s)) d (h (freeze s))));
    intro E; inversion E; subst; apply removed_storage_heap_wf; exact Wf.
Qed.
