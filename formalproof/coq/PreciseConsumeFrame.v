From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume StorageConsume
  PredicatePrecision ConsumeSplit ConsumeFrame.
Import ListNotations.
Set Implicit Arguments.

Lemma split_storage_precise_frame pred rho check s hs m owned d log out :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) (pi (freeze s)) ->
  isHybrid (freeze s) = false -> resources_hold pred rho hs [] m owned ->
  split_storage pred check s hs [] d log = Consumed out ->
  exists pc, subperm pc owned /\ resource_meaning pred rho (Storage d) m pc /\
    resources_hold pred rho (remaining_h out) [] m (subtract_perm owned pc) /\ remaining_opt out = [].
Proof.
  intros Sound Path Mode [H O] Run.
  unfold split_storage in Run; rewrite Mode in Run.
  destruct (rem_access false check (pi (freeze s)) d hs) as [hs' b] eqn:E.
  destruct b; [|discriminate]. inversion Run; subst; cbn.
  assert (snd (rem_access false check (pi (freeze s)) d hs) = true) as Hit by (rewrite E; reflexivity).
  assert (cell_goal pred d rho (World m owned (fun _ => None))) as Goal.
  { eapply rem_access_target; [exact Sound|exact Path| |exact Hit].
    intros r Hin; eapply ordinary_member_holds; [exact H|exact Hin]. }
  destruct Goal as [pc [Sub Target]].
  exists pc; split; [exact Sub|]. split; [exact Target|]. split; [|reflexivity]. split; [|constructor].
  destruct H as [ph [Subh Heap]].
  destruct (@rem_access_ordinary_sound pred rho false check (pi (freeze s)) d hs m ph owned
    Sound Path Heap Subh (or_intror Hit)) as [q [Subq Hq]].
  rewrite E in Hq; cbn in Hq. exists q; split; [|exact Hq].
  intros a Ha; destruct (Subq a Ha) as [Own Neq]; split; [exact Own|].
  intro Hpc; apply Neq; apply (@resource_storage_footprint pred rho d m pc Target); exact Hpc.
Qed.
Lemma split_predicate_precise_frame pred rho cert check s hs m owned id ts log out :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) (pi (freeze s)) ->
  isHybrid (freeze s) = false -> resources_hold pred rho hs [] m owned ->
  split_predicate pred cert check s hs [] id ts log = Consumed out ->
  exists pc, subperm pc owned /\ pred id (terms_denote rho ts) m pc /\
    resources_hold pred rho (remaining_h out) [] m (subtract_perm owned pc) /\ remaining_opt out = [].
Proof.
  intros Sound Path Mode [[ph [Sub Heap]] O] Run.
  unfold split_predicate,heap_rem_pred in Run; rewrite Mode in Run.
  destruct (extract_pred check (pi (freeze s)) id ts hs) as [rest|] eqn:E; [|discriminate].
  inversion Run; subst; cbn.
  destruct (@extract_pred_frame pred rho check (pi (freeze s)) id ts hs rest m ph Sound Path Heap E)
    as [pc [pr [Target [Frame [D J]]]]].
  exists pc; split.
  - intros a Ha; apply Sub,J; auto.
  - split; [exact Target|]. split; [|reflexivity]. split; [|constructor]. exists pr; split; [|exact Frame].
    intros a Ha; split; [apply Sub,J; auto|]. intro Hpc; eapply D; eauto.
Qed.

Theorem consume_split_precise_frame f : forall pred nl rho cert check s hs w owned log out,
  symcheck_sound check -> models pred nl rho s w -> isHybrid (freeze s) = false ->
  resources_hold pred rho hs [] (wmem w) owned ->
  consume_split pred cert check s hs [] f log = Consumed out -> log_valid pred nl (consume_log out) ->
  exists pc, subperm pc owned /\ spine_meaning pred rho f (wmem w) pc /\
    resources_hold pred rho (remaining_h out) [] (wmem w) (subtract_perm owned pc) /\ remaining_opt out = [].
Proof.
  induction f as [|P|r|a IHa b IHb];
    intros pred nl rho cert check s hs w owned log out Sound Model Mode Resources Run Valid; cbn in Run.
  - inversion Run; subst; cbn. exists (fun _ => False); split; [intros x H; contradiction|].
    split; [intros x H; contradiction|]. split; [|reflexivity].
    eapply resources_remove_empty; [intros x H; contradiction|exact Resources].
  - inversion Run; subst; cbn in *.
    assert (prop_meaning P rho) as Pure.
    { exact (@addcheck_log_requires_frozen_goal pred nl s 0 (fun rho _ => prop_meaning P rho) log Valid rho w Model). }
    exists (fun _ => False); split; [intros x H; contradiction|]. split.
    + split; [exact Pure|intros x H; contradiction].
    + split; [|reflexivity]. eapply resources_remove_empty; [intros x H; contradiction|exact Resources].
  - pose proof Model as [_ [_ [_ [Path _]]]]. destruct r as [d|id ts].
    + eapply split_storage_precise_frame; eauto.
    + eapply split_predicate_precise_frame; eauto.
  - destruct (consume_split pred cert check s hs [] a log) as [first|failed] eqn:Ea; [|discriminate].
    assert (log_valid pred nl (consume_log first)) as Va.
    { apply Forall_forall; intros v Hin.
      pose proof (@consume_split_keeps_log b pred cert check (eval_state first)
        (remaining_h first) (remaining_opt first) (consume_log first) v Hin) as Kept.
      rewrite Run in Kept; cbn in Kept. unfold log_valid in Valid; rewrite Forall_forall in Valid; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ Sound Model Mode Resources Ea Va) as [pa [Suba [Ta [Ra Oa]]]].
    pose proof (@consume_split_evaluation_state_sound a pred nl rho cert check s hs [] w log first Model Ea Va) as Ma.
    assert (isHybrid (freeze (eval_state first)) = false) as Modea.
    { rewrite (@consume_split_mode a pred cert check s hs [] log first Ea); exact Mode. }
    rewrite Oa in Run.
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ Sound Ma Modea Ra Run Valid) as [pb [Subb [Tb [Rb Ob]]]].
    exists (union_perm pa pb); split.
    + intros x [Ha|Hb]; [apply Suba; exact Ha|exact (proj1 (Subb x Hb))].
    + split.
      * exists pa,pb; split.
        -- intros x Ha Hb; exact (proj2 (Subb x Hb) Ha).
        -- split; [intro x; reflexivity|auto].
      * split; [|exact Ob]. eapply (@resources_remove_join pred rho (remaining_h out) [] (wmem w) owned pa pb (union_perm pa pb)); [intro x; reflexivity|exact Rb].
Qed.
