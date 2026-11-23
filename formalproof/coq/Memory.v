From Coq Require Import List Arith Bool Lia.
Import ListNotations.
Set Implicit Arguments.

(* A typed, non-overlapping cell model. Addresses are not C byte offsets.
   None = absent; Some (T,None) = allocated but uninitialized. *)
Definition memory := nat -> option (nat * option nat).
Definition permission := nat -> Prop.
Definition valuation := nat -> nat.
Inductive term := Lit (n : nat) | Sym (x : nat)
  | Unary (op : nat -> nat) (arg : term)
  | Binary (op : nat -> nat -> nat) (left right : term).
Fixpoint denote (rho : valuation) (t : term) : nat :=
  match t with
  | Lit n => n | Sym x => rho x
  | Unary op a => op (denote rho a)
  | Binary op a b => op (denote rho a) (denote rho b)
  end.
Record cell := Cell { address : term; ctype : nat; contents : option term }.
Definition addr rho c := denote rho (address c).
Definition models_cell rho (m : memory) (p : permission) c : Prop :=
  p (addr rho c) /\ addr rho c <> 0 /\
  match contents c with
  | Some t => m (addr rho c) = Some (ctype c, Some (denote rho t))
  | None => exists v, m (addr rho c) = Some (ctype c,v)
  end.
Definition models_heap rho m p h := Forall (models_cell rho m p) h.
Definition separated rho h := NoDup (map (addr rho) h).
Definition models_state rho m p h ho :=
  models_heap rho m p h /\ separated rho h /\ models_heap rho m p ho.

Lemma heap_member rho m p h c :
  models_heap rho m p h -> In c h -> models_cell rho m p c.
Proof. unfold models_heap; rewrite Forall_forall; auto. Qed.

Theorem read_cached rho m p h ho a T t :
  models_state rho m p h ho ->
  (In (Cell a T (Some t)) h \/ In (Cell a T (Some t)) ho) ->
  p (denote rho a) /\ denote rho a <> 0 /\
  m (denote rho a) = Some (T,Some (denote rho t)).
Proof.
  intros [Hh [_ Ho]] [Hin|Hin];
  [exact (heap_member _ Hh Hin)|exact (heap_member _ Ho Hin)].
Qed.

(* No separation of H? from H, or within H?, is assumed. *)
Theorem overlapping_caches_agree rho m p a T t u :
  models_cell rho m p (Cell a T (Some t)) ->
  models_cell rho m p (Cell a T (Some u)) -> denote rho t = denote rho u.
Proof. unfold models_cell, addr; simpl. intros [_ [_ H]] [_ [_ K]]; congruence. Qed.

Definition assign_symbol rho x v : valuation :=
  fun y => if Nat.eq_dec y x then v else rho y.
Fixpoint avoids x t := match t with
  | Lit _ => True | Sym y => y <> x
  | Unary _ a => avoids x a | Binary _ a b => avoids x a /\ avoids x b end.
Definition cell_avoids x c := avoids x (address c) /\
  match contents c with None => True | Some t => avoids x t end.
Lemma denote_fresh rho x v t : avoids x t ->
  denote (assign_symbol rho x v) t = denote rho t.
Proof.
  induction t as [n|y|op a IH|op a IH1 b IH2]; simpl; intros H.
  - reflexivity.
  - unfold assign_symbol; destruct (Nat.eq_dec y x); congruence.
  - now rewrite IH.
  - destruct H as [Ha Hb]; now rewrite IH1, IH2.
Qed.
Lemma cell_fresh rho x v m p c : cell_avoids x c ->
  models_cell rho m p c -> models_cell (assign_symbol rho x v) m p c.
Proof.
  destruct c as [a T [t|]]; unfold cell_avoids, models_cell, addr; simpl;
  intros [Ha Ht]; rewrite (@denote_fresh rho x v a Ha);
  try rewrite (@denote_fresh rho x v t Ht); auto.
Qed.
Lemma heap_fresh rho x v m p h : Forall (cell_avoids x) h ->
  models_heap rho m p h -> models_heap (assign_symbol rho x v) m p h.
Proof.
  unfold models_heap; rewrite !Forall_forall.
  intros H K c Hin; eapply cell_fresh; eauto.
Qed.
Lemma separated_fresh rho x v h : Forall (cell_avoids x) h ->
  separated rho h -> separated (assign_symbol rho x v) h.
Proof.
  intros H K; unfold separated in *.
  assert (map (addr (assign_symbol rho x v)) h = map (addr rho) h) as E.
  { apply map_ext_in; intros c Hin. unfold addr.
    apply denote_fresh. rewrite Forall_forall in H; apply (H c Hin). }
  now rewrite E.
Qed.

(* The VC supplies existence of an initialized, owned cell. The fresh symbol
   is interpreted by its actual value, not by an arbitrary guessed constant. *)
Theorem read_optimistic rho m p h ho a T x :
  models_state rho m p h ho ->
  Forall (cell_avoids x) h -> Forall (cell_avoids x) ho -> avoids x a ->
  (p (denote rho a) /\ denote rho a <> 0 /\
   exists v, m (denote rho a) = Some (T,Some v)) ->
  exists v rho',
    rho' = assign_symbol rho x v /\
    models_state rho' m p h (Cell a T (Some (Sym x)) :: ho) /\
    denote rho' (Sym x) = v /\ m (denote rho' a) = Some (T,Some v).
Proof.
  intros [Hh [Hs Ho]] Fh Fo Fa [Hp [Hnz [v Hv]]].
  exists v, (assign_symbol rho x v).
  assert (denote (assign_symbol rho x v) (Sym x) = v) as Ex.
  { simpl; unfold assign_symbol; destruct (Nat.eq_dec x x); congruence. }
  assert (denote (assign_symbol rho x v) a = denote rho a) as Ea
    by (apply denote_fresh; exact Fa).
  split; [reflexivity|]. split.
  - split; [eapply heap_fresh; eauto|]. split.
    + eapply separated_fresh; eauto.
    + constructor; [|eapply heap_fresh; eauto].
      unfold models_cell, addr; cbn [address contents ctype].
      rewrite Ea, Ex; auto.
  - rewrite Ea; auto.
Qed.

Definition write (m : memory) a T v : memory :=
  fun b => if Nat.eq_dec b a then Some (T,Some v) else m b.
Definition without (p : permission) a : permission := fun b => p b /\ b <> a.

Lemma cell_frame_write rho m p c a T v :
  models_cell rho m p c -> addr rho c <> a ->
  models_cell rho (write m a T v) p c.
Proof.
  unfold models_cell, write; intros [Hp [Hnz Hm]] Hneq.
  destruct (Nat.eq_dec (addr rho c) a); [contradiction|]; auto.
Qed.
Lemma cell_frame_consume rho m p c a :
  models_cell rho m p c -> addr rho c <> a ->
  models_cell rho m (without p a) c.
Proof. unfold models_cell, without; tauto. Qed.

(* keep c means a proved disequality, not failure to prove equality. *)
Definition heap_rem (keep : cell -> bool) h := filter keep h.
Theorem heap_rem_hybrid_sound rho m p h a keep :
  models_heap rho m p h ->
  (forall c, In c h -> keep c = true -> addr rho c <> a) ->
  models_heap rho m (without p a) (heap_rem keep h).
Proof.
  unfold models_heap; rewrite !Forall_forall; intros H K c Hin.
  apply filter_In in Hin as [Hin Hkeep].
  apply cell_frame_consume; auto.
Qed.

Lemma separated_member_unique rho h c d : separated rho h ->
  In c h -> In d h -> addr rho c = addr rho d -> c = d.
Proof.
  unfold separated; induction h as [|k h IH]; simpl; intros H C D E.
  - contradiction.
  - inversion H as [|? ? Hnot Hnod]; subst.
    destruct C as [<-|C]; destruct D as [<-|D]; auto.
    + exfalso; apply Hnot. rewrite E; apply in_map; exact D.
    + exfalso; apply Hnot. rewrite <- E; apply in_map; exact C.
Qed.

(* In precise mode, an ordinary-heap match and separation justify keeping all
   other cells, even when the equality checker is incomplete. *)
Theorem heap_rem_precise_sound rho m p h hit eqcheck :
  models_heap rho m p h -> separated rho h -> In hit h -> eqcheck hit = true ->
  models_heap rho m (without p (addr rho hit))
    (heap_rem (fun c => negb (eqcheck c)) h).
Proof.
  intros H S Hin E; apply heap_rem_hybrid_sound; auto.
  intros c Hc K Ceq.
  assert (c = hit) by (eapply separated_member_unique; eauto).
  subst c; rewrite E in K; discriminate.
Qed.

Lemma separated_filter rho h keep : separated rho h -> separated rho (heap_rem keep h).
Proof.
  unfold separated, heap_rem; induction h as [|c h IH]; simpl; intro H.
  - constructor.
  - inversion H as [|? ? Hnot Hnod]; subst.
    destruct (keep c); simpl; [constructor|]; auto.
    intro Hin; apply Hnot. apply in_map_iff in Hin as [d [E Hin]].
    apply filter_In in Hin as [Hin _]. apply in_map_iff; eauto.
Qed.

Theorem write_after_consume rho m p h ho a T v keep :
  models_state rho m p h ho -> p a -> a <> 0 ->
  (forall c, In c h \/ In c ho -> keep c = true -> addr rho c <> a) ->
  models_state rho (write m a T v) p
    (Cell (Lit a) T (Some (Lit v)) :: heap_rem keep h) (heap_rem keep ho).
Proof.
  intros [Hh [Hs Ho]] Hp Hnz K.
  assert (forall k, models_heap rho m p k ->
    (forall c, In c k -> keep c = true -> addr rho c <> a) ->
    models_heap rho (write m a T v) p (heap_rem keep k)) as Frame.
  { intros k H F; unfold models_heap in *; rewrite Forall_forall in *.
    intros c Hin; apply filter_In in Hin as [Hin Hkeep].
    apply cell_frame_write; auto. }
  split.
  - constructor.
    + unfold models_cell, addr; simpl; repeat split; auto.
      unfold write; destruct (Nat.eq_dec a a); congruence.
    + apply Frame; auto.
  - split.
    + unfold separated; simpl; constructor.
      * intro Hin; apply in_map_iff in Hin as [c [E Hin]].
        apply filter_In in Hin as [Hin Hkeep].
        apply (K c (or_introl Hin) Hkeep); exact E.
      * apply separated_filter; exact Hs.
    + apply Frame; auto.
Qed.

Theorem produce_cell_sound rho m p h a T t :
  models_heap rho m p h -> separated rho h ->
  models_cell rho m p (Cell a T t) ->
  (forall c, In c h -> addr rho c <> denote rho a) ->
  models_heap rho m p (Cell a T t :: h) /\ separated rho (Cell a T t :: h).
Proof.
  intros H S C D; split; [constructor; auto|].
  unfold separated; simpl; constructor; auto.
  intro Hin; apply in_map_iff in Hin as [c [E Hin]]; exact (D c Hin E).
Qed.

(* Allocation freshness follows from absence in the concrete memory; merely
   introducing a fresh logical symbol is insufficient. *)
Theorem allocation_fresh_from_both_heaps rho m p h ho r :
  models_state rho m p h ho -> m r = None ->
  forall c, In c h \/ In c ho -> addr rho c <> r.
Proof.
  intros [Hh [_ Ho]] Fresh c Hin.
  assert (models_cell rho m p c) as C.
  { destruct Hin as [Hin|Hin].
    - exact (@heap_member rho m p h c Hh Hin).
    - exact (@heap_member rho m p ho c Ho Hin). }
  destruct C as [_ [_ C]]; intro E; rewrite E in C.
  destruct (contents c); [rewrite Fresh in C; discriminate|].
  destruct C as [v C]; rewrite Fresh in C; discriminate.
Qed.

(* Instantiations of the retained-cell conditions with the document's check.
   Only solver soundness is required; equality checking may be incomplete. *)
Definition symbolic_prop := valuation -> Prop.
Definition solver_sound (pi : symbolic_prop) (check : symbolic_prop -> bool) :=
  forall P, check P = true -> forall rho, pi rho -> P rho.
Theorem heap_rem_hybrid_using_check rho m p h a pi check :
  pi rho -> solver_sound pi check -> models_heap rho m p h ->
  models_heap rho m (without p (denote rho a))
    (heap_rem (fun c => check (fun rho => addr rho c <> denote rho a)) h).
Proof.
  intros Path Sound Model; apply heap_rem_hybrid_sound; auto.
  intros c _ Accepted; exact (Sound _ Accepted rho Path).
Qed.
Theorem heap_rem_precise_using_check rho m p h a pi check :
  pi rho -> solver_sound pi check -> models_heap rho m p h -> separated rho h ->
  (exists hit, In hit h /\ check (fun rho => addr rho hit = denote rho a) = true) ->
  models_heap rho m (without p (denote rho a))
    (heap_rem (fun c => negb (check (fun rho => addr rho c = denote rho a))) h).
Proof.
  intros Path Sound Model Sep [hit [Hin Checked]].
  pose proof (Sound _ Checked rho Path) as E.
  pose proof (@heap_rem_precise_sound rho m p h hit
    (fun c => check (fun rho => addr rho c = denote rho a)) Model Sep Hin Checked) as R.
  now rewrite E in R.
Qed.
