From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS.
Import ListNotations.
Set Implicit Arguments.

(* Unlike the ordinary heap, GVC0's optimistic heap contains only field chunks.
   The SL counterpart contains storage chunks only, never predicate resources. *)
Definition storage_only hs := Forall (fun r => match r with Storage _ => True | _ => False end) hs.
Definition heap_wf (s : snapshot) :=
  storage_only (hopt s) /\ (isHybrid s = false -> hopt s = []).
Definition union_perm (p q : permission) : permission := fun a => p a \/ q a.
Definition subtract_perm (p q : permission) : permission := fun a => p a /\ ~q a.
Definition transfer (w : world) pc := World (wmem w) (subtract_perm (wperm w) pc) (wenv w).

Definition sprop_terms_eq (xs ys : list term) : sprop.
Proof.
  refine (@MkSProp (terms_vars xs ++ terms_vars ys)
    (fun rho => terms_denote rho xs = terms_denote rho ys) _).
  intros rho rho' A.
  assert (terms_denote rho xs = terms_denote rho' xs) as X.
  { apply terms_agree; intros z H; apply A; apply in_or_app; auto. }
  assert (terms_denote rho ys = terms_denote rho' ys) as Y.
  { apply terms_agree; intros z H; apply A; apply in_or_app; auto. }
  now rewrite X,Y.
Defined.

(* The successful branch of source heap-rem-pred; failure is handled by its
   caller, which clears the heap rather than silently preserving its frame. *)
Fixpoint extract_pred (check : symcheck) ps id ts hs : option (list resource) :=
  match hs with
  | [] => None
  | r::rest =>
      let matched := match r with
        Predicate id' us => Nat.eqb id id' && check ps (sprop_terms_eq ts us)
      | Storage _ => false end in
      if matched then Some rest
      else match extract_pred check ps id ts rest with
           Some rest' => Some (r::rest') | None => None end
  end.

Lemma frame_reassociate (A B C : SL) m p pa pt pc pr :
  disjoint pa pt -> joins pa pt p -> A m pa ->
  disjoint pc pr -> joins pc pr pt -> B m pc -> C m pr ->
  disjoint pc (union_perm pa pr) /\ joins pc (union_perm pa pr) p /\
  sep A C m (union_perm pa pr).
Proof.
  intros D J HA D' J' HB HC; split.
  - intros a Hc [Ha|Hr]; [apply (D a Ha); apply J'; auto|eapply D'; eauto].
  - split.
    + intros a; unfold union_perm; rewrite (J a),(J' a); tauto.
    + exists pa,pr; split.
      * intros a Ha Hr; apply (D a Ha); apply J'; auto.
      * split; [intros a; reflexivity|auto].
Qed.

Theorem extract_pred_frame pred rho check ps id ts hs rest m p :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  heap_meaning pred rho hs m p -> extract_pred check ps id ts hs = Some rest ->
  exists pc pr, pred id (terms_denote rho ts) m pc /\ heap_meaning pred rho rest m pr /\
    disjoint pc pr /\ joins pc pr p.
Proof.
  revert rest p; induction hs as [|r hs IH]; intros rest p Sound Path Heap Found; [discriminate|].
  destruct Heap as [pa [pt [D [J [HR HT]]]]].
  cbn [extract_pred] in Found.
  destruct r as [c|id' us].
  - destruct (extract_pred check ps id ts hs) as [rest'|] eqn:E; [|discriminate].
    inversion Found; subst rest.
    destruct (IH rest' pt Sound Path HT eq_refl) as [pc [pr [HP [HF [D' J']]]]].
    destruct (@frame_reassociate (resource_meaning pred rho (Storage c))
      (pred id (terms_denote rho ts)) (heap_meaning pred rho rest') m p pa pt pc pr
      D J HR D' J' HP HF) as [Dj [Jn H]].
    exists pc,(union_perm pa pr); auto.
  - destruct (Nat.eqb id id' && check ps (sprop_terms_eq ts us)) eqn:Match.
    + inversion Found; subst rest. apply andb_true_iff in Match as [Eq Checked].
      apply Nat.eqb_eq in Eq; subst id'.
      pose proof (Sound _ _ Checked rho Path) as Args; cbn in Args.
      exists pa,pt. cbn in HR; rewrite Args; auto.
    + destruct (extract_pred check ps id ts hs) as [rest'|] eqn:E; [|discriminate].
      inversion Found; subst rest.
      destruct (IH rest' pt Sound Path HT eq_refl) as [pc [pr [HP [HF [D' J']]]]].
      destruct (@frame_reassociate (resource_meaning pred rho (Predicate id' us))
        (pred id (terms_denote rho ts)) (heap_meaning pred rho rest') m p pa pt pc pr
        D J HR D' J' HP HF) as [Dj [Jn H]].
      exists pc,(union_perm pa pr); auto.
Qed.

Lemma storage_only_extract_pred check ps id ts hs :
  storage_only hs -> extract_pred check ps id ts hs = None.
Proof.
  induction hs as [|r hs IH]; intro H; [reflexivity|].
  inversion H as [|? ? Hr Hrest]; subst.
  destruct r; [cbn; rewrite IH; auto|contradiction].
Qed.
Definition with_heaps s hs os :=
  let f := freeze s in
  State (Snapshot (isHybrid f) (eta f) hs os (gamma f) (pi f)) (vcs s).
Definition predicate_goal (pred : pred_interpretation) id ts rho w := holds_in (pred id (terms_denote rho ts)) w.
Definition consume_pred_step pred check s id ts log : option (state * list hybrid_vc) :=
  match extract_pred check (pi (freeze s)) id ts (h (freeze s)) with
  | Some rest => Some (with_heaps s rest [],log)
  | None => if isHybrid (freeze s) then
      let '(s',log') := addcheck s 0 (predicate_goal pred id ts) log in
      Some (with_heaps s' [] [],log')
    else None
  end.

(* with_heaps clears H? in both branches. Under heap_wf this is exactly the
   source rule: heap-rem-pred cannot find a predicate in H?, and a precise
   state's H? is already empty. This is not an extra conservative clearing. *)
Theorem consume_pred_step_sound pred nl rho check s w id ts log out final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  consume_pred_step pred check s id ts log = Some (out,final) -> log_valid pred nl final ->
  exists pc, subperm pc (wperm w) /\ pred id (terms_denote rho ts) (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc).
Proof.
  intros Sound Model Wf Step Valid.
  pose proof Model as [Hh [Ho [Hg [Hp Hn]]]].
  unfold consume_pred_step in Step.
  destruct (extract_pred check (pi (freeze s)) id ts (h (freeze s))) as [rest|] eqn:E.
  - inversion Step; subst out final.
    destruct Hh as [p [Sub Heap]].
    destruct (@extract_pred_frame pred rho check (pi (freeze s)) id ts (h (freeze s))
      rest (wmem w) p Sound Hp Heap E) as [pc [pr [Consumed [Frame [D J]]]]].
    exists pc; split.
    + intros a H; apply Sub; apply J; auto.
    + split; [exact Consumed|]. unfold symbolic_models,with_heaps,transfer; cbn.
      split.
      * exists pr; split; [|exact Frame]. intros a Hr; split.
        -- apply Sub; apply J; auto.
        -- intro Hc; eapply D; eauto.
      * split; [constructor|]. split; assumption.
  - destruct (isHybrid (freeze s)) eqn:Mode; [|discriminate].
    inversion Step; subst out final.
    pose proof (@addcheck_log_requires_frozen_goal pred nl s 0
      (predicate_goal pred id ts) log Valid rho w Model) as Permission.
    destruct Permission as [pc [Sub Consumed]].
    exists pc; split; [exact Sub|]. split; [exact Consumed|].
    unfold symbolic_models,with_heaps,transfer; cbn.
    split.
    + exists (fun _ => False); split; [intros a H; contradiction|intros a H; contradiction].
    + split; [constructor|]. split; assumption.
Qed.

Theorem consume_pred_keeps_log pred check s id ts log out final :
  consume_pred_step pred check s id ts log = Some (out,final) ->
  forall v, In v log -> In v final.
Proof.
  unfold consume_pred_step; destruct (extract_pred check (pi (freeze s)) id ts (h (freeze s)));
    [|destruct (isHybrid (freeze s))]; intros E v H; inversion E; subst; simpl; auto.
Qed.
Theorem consume_pred_preserves_heap_wf pred check s id ts log out final :
  consume_pred_step pred check s id ts log = Some (out,final) -> heap_wf (freeze out).
Proof.
  unfold consume_pred_step; destruct (extract_pred check (pi (freeze s)) id ts (h (freeze s)));
    [|destruct (isHybrid (freeze s))]; intro E; inversion E; subst;
    unfold heap_wf,storage_only; simpl; split; auto.
Qed.

Definition heap_rem_pred check ps id ts hs :=
  match extract_pred check ps id ts hs with Some rest => (rest,true) | None => ([],false) end.
Definition source_consume_pred_step pred check s id ts log : option (state * list hybrid_vc) :=
  let '(hs,b1) := heap_rem_pred check (pi (freeze s)) id ts (h (freeze s)) in
  if isHybrid (freeze s) then
    let '(os,b2) := heap_rem_pred check (pi (freeze s)) id ts (hopt (freeze s)) in
    if negb b1 && negb b2 then
      let '(s',log') := addcheck s 0 (predicate_goal pred id ts) log in
      Some (with_heaps s' hs os,log')
    else Some (with_heaps s hs os,log)
  else if b1 then Some (with_heaps s hs (hopt (freeze s)),log) else None.

Theorem source_pred_step_equivalent pred check s id ts log : heap_wf (freeze s) ->
  source_consume_pred_step pred check s id ts log = consume_pred_step pred check s id ts log.
Proof.
  intros [Only Precise]. unfold source_consume_pred_step,consume_pred_step,heap_rem_pred.
  rewrite (@storage_only_extract_pred check (pi (freeze s)) id ts (hopt (freeze s)) Only).
  destruct (extract_pred check (pi (freeze s)) id ts (h (freeze s)));
    destruct (isHybrid (freeze s)) eqn:E; simpl; auto.
  rewrite (Precise eq_refl); reflexivity.
Qed.
Theorem source_pred_step_sound pred nl rho check s w id ts log out final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  source_consume_pred_step pred check s id ts log = Some (out,final) -> log_valid pred nl final ->
  exists pc, subperm pc (wperm w) /\ pred id (terms_denote rho ts) (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc).
Proof.
  intros Sound Model Wf Step Valid; rewrite source_pred_step_equivalent in Step; auto.
  eapply consume_pred_step_sound; eauto.
Qed.
Definition consume_pred_cps pred check s id ts log
  (Q : state -> list hybrid_vc -> bool * list hybrid_vc) :=
  match source_consume_pred_step pred check s id ts log with
  | Some (s',log') => Q s' log'
  | None => (false,log)
  end.
