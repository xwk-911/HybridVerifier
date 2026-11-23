From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume ResourceFilter
  StorageConsume PredicatePrecision.
Import ListNotations.
Set Implicit Arguments.

(* A normalized spine of consume': symbolic atom arguments have already been
   evaluated. This separates the unchanged evaluation snapshot from the heaps
   being consumed. Other assertion constructors/lowering are still pending. *)
Inductive consume_spine := CEmp | CPure (P : sprop) | CResource (r : resource)
  | CSep (left right : consume_spine).
Record consume_answer := ConsumeAnswer {
  eval_state : state; remaining_h : list resource; remaining_opt : list resource;
  consume_log : list hybrid_vc }.
Inductive consume_attempt := Consumed (answer : consume_answer) | ConsumeFailed (log : list hybrid_vc).
Definition attempt_vcs a := match a with Consumed out => consume_log out | ConsumeFailed log => log end.
Definition finish_consume a := with_heaps (eval_state a) (remaining_h a) (remaining_opt a).

Definition split_storage pred check sigma hs os d log :=
  let '(hs',b1) := rem_access (isHybrid (freeze sigma)) check (pi (freeze sigma)) d hs in
  if isHybrid (freeze sigma) then
    let '(os',b2) := rem_access true check (pi (freeze sigma)) d os in
    if b1 || b2 then Consumed (ConsumeAnswer sigma hs' os' log)
    else let '(sigma',log') := addcheck sigma 0 (cell_goal pred d) log in
      Consumed (ConsumeAnswer sigma' hs' os' log')
  else if b1 then Consumed (ConsumeAnswer sigma hs' os log) else ConsumeFailed log.
Definition split_predicate pred (cert : precision_policy) check sigma hs os id ts log :=
  let '(hs',b1) := heap_rem_pred check (pi (freeze sigma)) id ts hs in
  if isHybrid (freeze sigma) then
    let '(os',b2) := heap_rem_pred check (pi (freeze sigma)) id ts os in
    let hs'' := if cert id ts then hs' else [] in
    if b1 || b2 then Consumed (ConsumeAnswer sigma hs'' os' log)
    else let '(sigma',log') := addcheck sigma 0 (predicate_goal pred id ts) log in
      Consumed (ConsumeAnswer sigma' hs'' os' log')
  else if b1 then Consumed (ConsumeAnswer sigma hs' os log) else ConsumeFailed log.
Fixpoint consume_split pred cert check sigma hs os f log :=
  match f with
  | CEmp => Consumed (ConsumeAnswer sigma hs os log)
  | CPure P => let '(sigma',log') := consume_pure sigma P 0 log in
      Consumed (ConsumeAnswer sigma' hs os log')
  | CResource (Storage d) => split_storage pred check sigma hs os d log
  | CResource (Predicate id ts) => split_predicate pred cert check sigma hs os id ts log
  | CSep a b => match consume_split pred cert check sigma hs os a log with
      Consumed out => consume_split pred cert check (eval_state out) (remaining_h out) (remaining_opt out) b (consume_log out)
      | ConsumeFailed failed => ConsumeFailed failed end
  end.

Lemma split_storage_keeps_log pred check s hs os d log : forall v, In v log ->
  In v (attempt_vcs (split_storage pred check s hs os d log)).
Proof.
  unfold split_storage; destruct (rem_access (isHybrid (freeze s)) check (pi (freeze s)) d hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (rem_access true check (pi (freeze s)) d os) as [os' b2];
    destruct b1,b2; cbn; auto.
Qed.
Lemma split_predicate_keeps_log pred cert check s hs os id ts log : forall v, In v log ->
  In v (attempt_vcs (split_predicate pred cert check s hs os id ts log)).
Proof.
  unfold split_predicate; destruct (heap_rem_pred check (pi (freeze s)) id ts hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (heap_rem_pred check (pi (freeze s)) id ts os) as [os' b2];
    destruct b1,b2; cbn; auto.
Qed.
Theorem consume_split_keeps_log f : forall pred cert check s hs os log v, In v log ->
  In v (attempt_vcs (consume_split pred cert check s hs os f log)).
Proof.
  induction f as [|P|r|a IHa b IHb]; intros pred cert check s hs os log v Hin; cbn.
  - exact Hin.
  - cbn; auto.
  - destruct r; [apply split_storage_keeps_log|apply split_predicate_keeps_log]; exact Hin.
  - pose proof (IHa pred cert check s hs os log v Hin) as Kept.
    destruct (consume_split pred cert check s hs os a log); cbn in *; auto.
Qed.
Lemma split_storage_eval_snapshot pred check s hs os d log out :
  split_storage pred check s hs os d log = Consumed out -> freeze (eval_state out) = freeze s.
Proof.
  unfold split_storage; destruct (rem_access (isHybrid (freeze s)) check (pi (freeze s)) d hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (rem_access true check (pi (freeze s)) d os) as [os' b2];
    destruct b1,b2; intro E; inversion E; reflexivity.
Qed.
Lemma split_predicate_eval_snapshot pred cert check s hs os id ts log out :
  split_predicate pred cert check s hs os id ts log = Consumed out -> freeze (eval_state out) = freeze s.
Proof.
  unfold split_predicate; destruct (heap_rem_pred check (pi (freeze s)) id ts hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (heap_rem_pred check (pi (freeze s)) id ts os) as [os' b2];
    destruct b1,b2; intro E; inversion E; reflexivity.
Qed.
Theorem consume_split_evaluation_state_sound f : forall pred nl rho cert check s hs os w log out,
  models pred nl rho s w -> consume_split pred cert check s hs os f log = Consumed out ->
  log_valid pred nl (consume_log out) -> models pred nl rho (eval_state out) w.
Proof.
  induction f as [|P|r|a IHa b IHb]; intros pred nl rho cert check s hs os w log out Model Run Valid; cbn in Run.
  - inversion Run; subst; exact Model.
  - inversion Run; subst; cbn in *.
    exact (@consume_pure_preserves_full_state pred nl rho s w P 0 log Model Valid).
  - unfold models. destruct r as [d|id ts].
    + rewrite (@split_storage_eval_snapshot pred check s hs os d log out Run); exact Model.
    + rewrite (@split_predicate_eval_snapshot pred cert check s hs os id ts log out Run); exact Model.
  - destruct (consume_split pred cert check s hs os a log) as [first|failed] eqn:A; [|discriminate].
    eapply IHb; [|exact Run|exact Valid]. eapply IHa; [exact Model|exact A|].
    apply Forall_forall; intros v Hin.
    pose proof (@consume_split_keeps_log b pred cert check (eval_state first)
      (remaining_h first) (remaining_opt first) (consume_log first) v Hin) as Kept.
    rewrite Run in Kept; cbn in Kept. unfold log_valid in Valid; rewrite Forall_forall in Valid; auto.
Qed.

Lemma split_storage_empty pred check s d log out :
  split_storage pred check s [] [] d log = Consumed out -> remaining_h out = [] /\ remaining_opt out = [].
Proof.
  unfold split_storage,rem_access; cbn; destruct (isHybrid (freeze s)); intro E; inversion E; auto.
Qed.
Lemma split_predicate_empty pred cert check s id ts log out :
  split_predicate pred cert check s [] [] id ts log = Consumed out -> remaining_h out = [] /\ remaining_opt out = [].
Proof.
  unfold split_predicate,heap_rem_pred; cbn; destruct (isHybrid (freeze s));
    destruct (cert id ts); intro E; inversion E; auto.
Qed.
Theorem consume_split_empty_frame f : forall pred cert check s log out,
  consume_split pred cert check s [] [] f log = Consumed out -> remaining_h out = [] /\ remaining_opt out = [].
Proof.
  induction f as [|P|r|a IHa b IHb]; intros pred cert check s log out Run; cbn in Run.
  - inversion Run; auto.
  - inversion Run; auto.
  - destruct r as [d|id ts].
    + exact (@split_storage_empty pred check s d log out Run).
    + exact (@split_predicate_empty pred cert check s id ts log out Run).
  - destruct (consume_split pred cert check s [] [] a log) as [first|failed] eqn:E; [|discriminate].
    destruct (IHa _ _ _ _ _ _ E) as [H O]. rewrite H,O in Run. eapply IHb; exact Run.
Qed.
Theorem consume_split_empty_frame_sound f : forall pred nl rho cert check s w owned log out,
  models pred nl rho s w -> consume_split pred cert check s [] [] f log = Consumed out ->
  log_valid pred nl (consume_log out) ->
  symbolic_models pred rho (freeze (finish_consume out)) (World (wmem w) owned (wenv w)).
Proof.
  intros pred nl rho cert check s w owned log out Model Run Valid.
  pose proof (@consume_split_evaluation_state_sound f pred nl rho cert check s [] [] w log out Model Run Valid)
    as [HH [HO [HG [HP HN]]]].
  destruct (@consume_split_empty_frame f pred cert check s log out Run) as [H O].
  unfold finish_consume; rewrite H,O. apply clear_heaps_symbolic.
  split; [exact HH|]. split; [exact HO|]. split; assumption.
Qed.
