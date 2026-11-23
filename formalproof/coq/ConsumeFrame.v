From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume Consolidate
  StorageConsume PredicatePrecision ConsumeSplit.
Import ListNotations.
Set Implicit Arguments.

Definition resource_holds pred rho r m owned := exists p,
  subperm p owned /\ resource_meaning pred rho r m p.
Definition resources_hold pred rho hs os m owned :=
  (exists p, subperm p owned /\ heap_meaning pred rho hs m p) /\
  Forall (fun r => resource_holds pred rho r m owned) os.
Lemma resources_mono pred rho hs os m p q :
  subperm p q -> resources_hold pred rho hs os m p -> resources_hold pred rho hs os m q.
Proof.
  intros Sub [[ph [Hsub H]] O]; split.
  - exists ph; split; [intros a Ha; apply Sub,Hsub; exact Ha|exact H].
  - apply Forall_forall; intros r Hin; rewrite Forall_forall in O.
    destruct (O r Hin) as [pr [Rsub R]]. exists pr; split; [intros a Ha; apply Sub,Rsub; exact Ha|exact R].
Qed.
Lemma resources_empty pred rho m owned : resources_hold pred rho [] [] m owned.
Proof.
  split; [exists (fun _ => False); split; intros a H; contradiction|constructor].
Qed.
Lemma resources_remove_empty pred rho hs os m owned pc :
  empty pc -> resources_hold pred rho hs os m owned -> resources_hold pred rho hs os m (subtract_perm owned pc).
Proof.
  intros Empty R; eapply resources_mono; [|exact R]. intros a Ha; split; [exact Ha|apply Empty].
Qed.
Lemma resources_remove_join pred rho hs os m owned p1 p2 pc :
  joins p1 p2 pc -> resources_hold pred rho hs os m (subtract_perm (subtract_perm owned p1) p2) ->
  resources_hold pred rho hs os m (subtract_perm owned pc).
Proof.
  intros J R; eapply resources_mono; [|exact R]. intros a [[Ha N1] N2]; split; [exact Ha|].
  intro H; apply J in H; tauto.
Qed.
Lemma resource_storage_footprint pred rho d m p : resource_meaning pred rho (Storage d) m p ->
  forall a, p a <-> a = denote rho (address d).
Proof. destruct d as [a T [v|]]; cbn; intros [_ [_ H]]; exact H. Qed.

Lemma rem_access_storage_only hybrid check ps d hs : storage_only hs ->
  storage_only (fst (rem_access hybrid check ps d hs)).
Proof.
  unfold storage_only; rewrite !Forall_forall; intros Only r Hin; apply Only.
  exact (proj1 (@rem_access_retained hybrid check ps d hs r Hin)).
Qed.
Lemma split_storage_hybrid_frame pred rho check s hs os m owned d pc log out :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) (pi (freeze s)) ->
  isHybrid (freeze s) = true -> storage_only os ->
  resources_hold pred rho hs os m owned -> resource_meaning pred rho (Storage d) m pc ->
  split_storage pred check s hs os d log = Consumed out ->
  resources_hold pred rho (remaining_h out) (remaining_opt out) m (subtract_perm owned pc) /\
    storage_only (remaining_opt out).
Proof.
  intros Sound Path Mode Only [H O] Target Run.
  assert (resources_hold pred rho
    (fst (rem_access true check (pi (freeze s)) d hs))
    (fst (rem_access true check (pi (freeze s)) d os)) m (without owned (denote rho (address d)))) as Frame.
  { split.
    - destruct H as [ph [Sub Heap]].
      eapply rem_access_ordinary_sound; eauto.
    - exact (@rem_access_optimistic_sound pred rho check (pi (freeze s)) d os
        (World m owned (fun _ => None)) Sound Path Only O). }
  assert (resources_hold pred rho
    (fst (rem_access true check (pi (freeze s)) d hs))
    (fst (rem_access true check (pi (freeze s)) d os)) m (subtract_perm owned pc)) as Result.
  { eapply resources_mono; [|exact Frame]. intros a [Own Neq]; split; [exact Own|].
    intro Hpc; apply Neq; apply (@resource_storage_footprint pred rho d m pc Target); exact Hpc. }
  pose proof (@rem_access_storage_only true check (pi (freeze s)) d os Only) as Only'.
  unfold split_storage in Run; rewrite Mode in Run.
  destruct (rem_access true check (pi (freeze s)) d hs) as [hs' b1];
    destruct (rem_access true check (pi (freeze s)) d os) as [os' b2];
    destruct b1,b2; inversion Run; subst; cbn in *; auto.
Qed.

Lemma split_predicate_hybrid_frame pred rho cert check s hs os m owned id ts pc log out :
  symcheck_sound check -> policy_sound pred cert ->
  Forall (fun P => prop_meaning P rho) (pi (freeze s)) -> isHybrid (freeze s) = true ->
  storage_only os -> resources_hold pred rho hs os m owned -> pred id (terms_denote rho ts) m pc ->
  split_predicate pred cert check s hs os id ts log = Consumed out ->
  resources_hold pred rho (remaining_h out) (remaining_opt out) m (subtract_perm owned pc) /\
    storage_only (remaining_opt out).
Proof.
  intros Sound Cert Path Mode Only [H O] Target Run.
  unfold split_predicate,heap_rem_pred in Run.
  rewrite Mode,(@storage_only_extract_pred check (pi (freeze s)) id ts os Only) in Run.
  destruct (extract_pred check (pi (freeze s)) id ts hs) as [rest|] eqn:E;
    destruct (cert id ts) eqn:Certified; cbn in Run; inversion Run; subst; cbn;
    try (split; [apply resources_empty|constructor]; fail).
  destruct H as [ph [Sub Heap]].
  destruct (@predicate_frame_for_any_witness pred rho check (pi (freeze s)) id ts hs rest m ph pc
    Sound Path (Cert id ts rho Certified) Heap E Target) as [pr [R [Subr D]]].
  split; [|constructor]. split; [|constructor]. exists pr; split; [|exact R].
  intros a Ha; split; [apply Sub,Subr; exact Ha|]. intro Hpc; eapply D; eauto.
Qed.

Fixpoint spine_meaning pred rho f : SL := match f with
  | CEmp => emp | CPure P => pure (prop_meaning P rho)
  | CResource r => resource_meaning pred rho r
  | CSep a b => sep (spine_meaning pred rho a) (spine_meaning pred rho b) end.
Lemma consume_split_mode f : forall pred cert check s hs os log out,
  consume_split pred cert check s hs os f log = Consumed out ->
  isHybrid (freeze (eval_state out)) = isHybrid (freeze s).
Proof.
  induction f as [|P|r|a IHa b IHb]; intros pred cert check s hs os log out E; cbn in E.
  - inversion E; reflexivity.
  - inversion E; reflexivity.
  - destruct r as [d|id ts].
    + rewrite (@split_storage_eval_snapshot pred check s hs os d log out E); reflexivity.
    + rewrite (@split_predicate_eval_snapshot pred cert check s hs os id ts log out E); reflexivity.
  - destruct (consume_split pred cert check s hs os a log) as [first|failed] eqn:Ea; [|discriminate].
    rewrite (IHb _ _ _ _ _ _ _ _ E). eapply IHa; exact Ea.
Qed.

Theorem consume_split_hybrid_frame f : forall pred nl rho cert check s hs os w owned pc log out,
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  isHybrid (freeze s) = true -> storage_only os -> resources_hold pred rho hs os (wmem w) owned ->
  spine_meaning pred rho f (wmem w) pc ->
  consume_split pred cert check s hs os f log = Consumed out -> log_valid pred nl (consume_log out) ->
  resources_hold pred rho (remaining_h out) (remaining_opt out) (wmem w) (subtract_perm owned pc) /\
    storage_only (remaining_opt out).
Proof.
  induction f as [|P|r|a IHa b IHb];
    intros pred nl rho cert check s hs os w owned pc log out Sound Cert Model Mode Only Resources Target Run Valid;
    cbn in Target,Run.
  - inversion Run; subst; split; [eapply resources_remove_empty; eauto|exact Only].
  - inversion Run; subst; split; [eapply resources_remove_empty; [exact (proj2 Target)|exact Resources]|exact Only].
  - pose proof Model as [_ [_ [_ [Path _]]]]. destruct r as [d|id ts].
    + eapply split_storage_hybrid_frame; eauto.
    + eapply split_predicate_hybrid_frame; eauto.
  - destruct Target as [pa [pb [D [J [Ta Tb]]]]].
    destruct (consume_split pred cert check s hs os a log) as [first|failed] eqn:Ea; [|discriminate].
    assert (log_valid pred nl (consume_log first)) as Va.
    { apply Forall_forall; intros v Hin.
      pose proof (@consume_split_keeps_log b pred cert check (eval_state first)
        (remaining_h first) (remaining_opt first) (consume_log first) v Hin) as Kept.
      rewrite Run in Kept; cbn in Kept. unfold log_valid in Valid; rewrite Forall_forall in Valid; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ Sound Cert Model Mode Only Resources Ta Ea Va) as [Ra Oa].
    pose proof (@consume_split_evaluation_state_sound a pred nl rho cert check s hs os w log first Model Ea Va) as Ma.
    assert (isHybrid (freeze (eval_state first)) = true) as Modea.
    { rewrite (@consume_split_mode a pred cert check s hs os log first Ea); exact Mode. }
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ Sound Cert Ma Modea Oa Ra Tb Run Valid) as [Rb Ob].
    split; [eapply resources_remove_join; eauto|exact Ob].
Qed.

Lemma split_storage_only pred check s hs os d log out : storage_only os ->
  split_storage pred check s hs os d log = Consumed out -> storage_only (remaining_opt out).
Proof.
  intros Only Run; pose proof (@rem_access_storage_only true check (pi (freeze s)) d os Only) as Filtered.
  unfold split_storage in Run.
  destruct (rem_access (isHybrid (freeze s)) check (pi (freeze s)) d hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (rem_access true check (pi (freeze s)) d os) as [os' b2];
    destruct b1,b2; inversion Run; subst; cbn in *; assumption.
Qed.
Lemma split_predicate_only pred cert check s hs os id ts log out : storage_only os ->
  split_predicate pred cert check s hs os id ts log = Consumed out -> storage_only (remaining_opt out).
Proof.
  intros Only Run; unfold split_predicate,heap_rem_pred in Run.
  rewrite (@storage_only_extract_pred check (pi (freeze s)) id ts os Only) in Run.
  destruct (extract_pred check (pi (freeze s)) id ts hs);
    destruct (isHybrid (freeze s)); inversion Run; subst; cbn; auto; constructor.
Qed.
Theorem consume_split_storage_only f : forall pred cert check s hs os log out,
  storage_only os -> consume_split pred cert check s hs os f log = Consumed out -> storage_only (remaining_opt out).
Proof.
  induction f as [|P|r|a IHa b IHb]; intros pred cert check s hs os log out Only Run; cbn in Run.
  - inversion Run; exact Only.
  - inversion Run; exact Only.
  - destruct r; [eapply split_storage_only|eapply split_predicate_only]; eauto.
  - destruct (consume_split pred cert check s hs os a log) as [first|failed] eqn:Ea; [|discriminate].
    eapply IHb; [eapply IHa; eauto|exact Run].
Qed.
Theorem consume_split_precise_opt f : forall pred cert check s hs os log out,
  isHybrid (freeze s) = false -> consume_split pred cert check s hs os f log = Consumed out -> remaining_opt out = os.
Proof.
  induction f as [|P|r|a IHa b IHb]; intros pred cert check s hs os log out Mode Run; cbn in Run.
  - inversion Run; reflexivity.
  - inversion Run; reflexivity.
  - destruct r as [d|id ts].
    + unfold split_storage in Run; rewrite Mode in Run.
      destruct (rem_access false check (pi (freeze s)) d hs) as [hs' b]; destruct b; inversion Run; reflexivity.
    + unfold split_predicate in Run; rewrite Mode in Run.
      destruct (heap_rem_pred check (pi (freeze s)) id ts hs) as [hs' b]; destruct b; inversion Run; reflexivity.
  - destruct (consume_split pred cert check s hs os a log) as [first|failed] eqn:Ea; [|discriminate].
    assert (isHybrid (freeze (eval_state first)) = false) as Ma.
    { rewrite (@consume_split_mode a pred cert check s hs os log first Ea); exact Mode. }
    rewrite (IHb _ _ _ _ _ _ _ _ Ma Run). exact (IHa pred cert check s hs os log first Mode Ea).
Qed.
Theorem consume_split_heap_wf f : forall pred cert check s hs os log out,
  storage_only os -> (isHybrid (freeze s) = false -> os = []) ->
  consume_split pred cert check s hs os f log = Consumed out -> heap_wf (freeze (finish_consume out)).
Proof.
  intros pred cert check s hs os log out Only Precise Run; split.
  - eapply consume_split_storage_only; eauto.
  - intro Mode. change (isHybrid (freeze (eval_state out)) = false) in Mode.
    rewrite (@consume_split_mode f pred cert check s hs os log out Run) in Mode.
    change (remaining_opt out = []). rewrite (@consume_split_precise_opt f pred cert check s hs os log out Mode Run).
    apply Precise; exact Mode.
Qed.
