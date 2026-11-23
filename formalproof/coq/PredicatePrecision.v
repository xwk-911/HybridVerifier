From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume StorageConsume ResourceProduction.
Import ListNotations.
Set Implicit Arguments.

(* Exact SL footprint uniqueness, distinct from Gradual C0's isImprecise bit. *)
Definition precise (F : SL) := forall m p q,
  F m p -> F m q -> forall a, p a <-> q a.
Lemma data_at_precise a T v : precise (data_at a T v).
Proof. intros m p q [_ [_ P]] [_ [_ Q]] b; rewrite P,Q; reflexivity. Qed.
Lemma undef_data_at_precise a T : precise (undef_data_at a T).
Proof. intros m p q [_ [_ P]] [_ [_ Q]] b; rewrite P,Q; reflexivity. Qed.
Definition A : SL := data_at 1 0 7.
Definition B : SL := data_at 2 0 9.
Definition ambiguous : SL := sl_or A B.
Definition one : permission := fun a => a = 1.
Definition two : permission := fun a => a = 2.
Definition two_memory : memory := fun a => if Nat.eq_dec a 1 then Some (0,Some 7)
  else if Nat.eq_dec a 2 then Some (0,Some 9) else None.
Lemma A_one : A two_memory one.
Proof. repeat split; cbn; auto; discriminate. Qed.
Lemma B_two : B two_memory two.
Proof. repeat split; cbn; auto; discriminate. Qed.
Lemma one_two_disjoint : disjoint one two.
Proof. intros a H K; unfold one,two in *; congruence. Qed.
Theorem ambiguous_not_precise : ~precise ambiguous.
Proof.
  intro Unique.
  specialize (Unique two_memory one two (or_introl A_one) (or_intror B_two) 1).
  destruct Unique as [H _]. specialize (H eq_refl); discriminate.
Qed.
Theorem entry_entails_consumed_formula : sl_entails (sep ambiguous B) (sep ambiguous A).
Proof.
  intros m p [pp [pb [D [J [[HA|HB] Bholds]]]]].
  - exists pb,pp; split.
    + intros a Hb Hp; eapply D; eauto.
    + split; [intro a; rewrite (J a); tauto|]. split; [right; exact Bholds|exact HA].
  - exfalso. destruct HB as [_ [_ Own1]], Bholds as [_ [_ Own2]].
    apply (D 2); [apply Own1|apply Own2]; reflexivity.
Qed.
Theorem consumed_formula_cannot_frame_B m p : ~sep (sep ambiguous A) B m p.
Proof.
  intros [pc [pb [D [J [[pp [pa [Di [Ji [[HA|HB] Aholds]]]]] Bholds]]]]].
  - destruct HA as [_ [_ Own1]], Aholds as [_ [_ Own2]].
    apply (Di 1); [apply Own1|apply Own2]; reflexivity.
  - destruct HB as [_ [_ Own1]], Bholds as [_ [_ Own2]].
    apply (D 2); [apply Ji; left; apply Own1|apply Own2]; reflexivity.
Qed.
Theorem entry_holds : sep ambiguous B two_memory (union_perm one two).
Proof.
  exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|].
  split; [left; exact A_one|exact B_two].
Qed.
Theorem target_holds : sep ambiguous A two_memory (union_perm one two).
Proof. apply entry_entails_consumed_formula; exact entry_holds. Qed.
Theorem callee_owns_two m p : sep ambiguous A m p -> p 2.
Proof.
  intros [pp [pa [D [J [[HA|HB] Aholds]]]]].
  - exfalso; destruct HA as [_ [_ O1]], Aholds as [_ [_ O2]].
    apply (D 1); [apply O1|apply O2]; reflexivity.
  - apply J; left; destruct HB as [_ [_ Own]]; apply Own; reflexivity.
Qed.
Theorem stale_B_after_allowed_write p : ~B (write two_memory 2 0 0) p.
Proof. intros [_ [Value _]]. cbn in Value; discriminate. Qed.

(* Clearing resources makes the intermediate symbolic shell independent of
   transferred ownership. This does not restore old NL ownership assertions. *)
Lemma clear_heaps_symbolic pred rho s w owned :
  symbolic_models pred rho (freeze s) w ->
  symbolic_models pred rho (freeze (with_heaps s [] [])) (World (wmem w) owned (wenv w)).
Proof.
  intros [_ [_ [Env Path]]]. unfold symbolic_models,with_heaps; cbn.
  split.
  - exists (fun _ => False); split; intros a H; contradiction.
  - split; [constructor|]. split; assumption.
Qed.

(* A conservative policy is executable for every predicate. More retention
   requires a proved certificate of footprint uniqueness, not an oracle
   hypothesis asserting the soundness of consume. *)
Definition precision_policy := nat -> list term -> bool.
Definition policy_sound pred (cert : precision_policy) := forall id ts rho,
  cert id ts = true -> precise (pred id (terms_denote rho ts)).
Definition conservative_policy : precision_policy := fun _ _ => false.
Theorem conservative_policy_sound pred : policy_sound pred conservative_policy.
Proof. intros id ts rho H; discriminate. Qed.
Definition guard_predicate_frame (cert : precision_policy) s id ts :=
  if isHybrid (freeze s) && negb (cert id ts) then with_heaps s [] [] else s.
Definition guarded_consume_pred_step pred cert check s id ts log :=
  match source_consume_pred_step pred check s id ts log with
  | Some (out,final) => Some (guard_predicate_frame cert out id ts,final)
  | None => None end.
Theorem guarded_predicate_step_sound pred nl rho cert check s w id ts log out final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  guarded_consume_pred_step pred cert check s id ts log = Some (out,final) -> log_valid pred nl final ->
  exists pc, subperm pc (wperm w) /\ pred id (terms_denote rho ts) (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc).
Proof.
  intros Sound Model Wf Step Valid; unfold guarded_consume_pred_step in Step.
  destruct (source_consume_pred_step pred check s id ts log) as [[out' log']|] eqn:E; [|discriminate].
  inversion Step; subst.
  destruct (@source_pred_step_sound pred nl rho check s w id ts log out' final Sound Model Wf E Valid)
    as [pc [Sub [Target Frame]]].
  exists pc; split; [exact Sub|]. split; [exact Target|].
  unfold guard_predicate_frame; destruct (isHybrid (freeze out') && negb (cert id ts)); [|exact Frame].
  exact (@clear_heaps_symbolic pred rho out' (transfer w pc) (wperm (transfer w pc)) Frame).
Qed.
Lemma precise_witnesses_agree F m p q : precise F -> F m p -> F m q -> forall a, p a <-> q a.
Proof. intros Unique P Q; exact (Unique m p q P Q). Qed.

Theorem predicate_frame_for_any_witness pred rho check ps id ts hs rest m owned target :
  symcheck_sound check -> Forall (fun P => prop_meaning P rho) ps ->
  precise (pred id (terms_denote rho ts)) ->
  heap_meaning pred rho hs m owned -> extract_pred check ps id ts hs = Some rest ->
  pred id (terms_denote rho ts) m target ->
  exists frame, heap_meaning pred rho rest m frame /\ subperm frame owned /\ disjoint target frame.
Proof.
  intros Sound Path Unique Heap Found Target.
  destruct (@extract_pred_frame pred rho check ps id ts hs rest m owned Sound Path Heap Found)
    as [actual [frame [Actual [Frame [D J]]]]].
  exists frame; split; [exact Frame|]. split.
  - intros a Ha; apply J; auto.
  - intros a Ht Hf; apply (D a); [|exact Hf].
    apply (proj2 (Unique m actual target Actual Target a)); exact Ht.
Qed.
