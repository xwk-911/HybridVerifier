From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume ResourceFilter StorageConsume
  SourceExamples ResourceExamples.
Import ListNotations.

Definition unknown_cell := Cell (Sym 0) 0 None.
Definition unknown_cell_vc := HVC 0 (freeze entry) (cell_goal no_pred unknown_cell).
Definition unknown_cell_output := removed_storage (State (freeze entry) [unknown_cell_vc]) no_solver unknown_cell.
Lemma unknown_cell_vc_valid : vc_valid no_pred read_nl unknown_cell_vc.
Proof.
  intros rho w [_ [_ [_ [_ NL]]]]. inversion NL as [|? ? Access _]; subst.
  change (read_access (Sym 0) 0 rho w) in Access.
  destruct Access as [Own [Nonzero [v Value]]].
  exists (fun a => a = rho 0); split.
  - intros a E; subst; exact Own.
  - cbn. split; [exact Nonzero|]. split; [exists (Some v); exact Value|intros a; reflexivity].
Qed.
Example missing_storage_generates_frozen_vc :
  consume_storage_step no_pred no_solver entry unknown_cell [] =
    Some (unknown_cell_output,[unknown_cell_vc]).
Proof. reflexivity. Qed.
Theorem missing_storage_has_sound_transfer :
  cell_goal no_pred unknown_cell rho_entry w_entry /\
  symbolic_models no_pred rho_entry (freeze unknown_cell_output) (transfer_cell w_entry rho_entry unknown_cell).
Proof.
  eapply (@consume_storage_step_sound no_pred read_nl rho_entry entry w_entry no_solver unknown_cell
    [] unknown_cell_output [unknown_cell_vc]).
  - exact no_solver_sound.
  - exact entry_models.
  - split; [constructor|discriminate].
  - exact missing_storage_generates_frozen_vc.
  - constructor; [exact unknown_cell_vc_valid|constructor].
Qed.

Definition seven := Cell (Lit 1) 0 (Some (Lit 7)).
(* Conditional witness to the interface gap: the first query is accepted and
   the second is undecided. Both query formulas are true; solver soundness by
   itself forbids neither choice. This is not a claim about an observed Z3 run. *)
Theorem precise_match_is_explicitly_removed check :
  check [] (sprop_and (sprop_eq (Lit 1) (Lit 1)) (sprop_eq (Lit 7) (Lit 7))) = true ->
  check [] (sprop_eq (Lit 1) (Lit 1)) = false ->
  rem_access_original false check [] seven [Storage seven] = ([Storage seven],true) /\
  rem_access false check [] seven [Storage seven] = ([],true).
Proof.
  intros Matched Undecided; unfold rem_access_original,rem_access,keep_access,keep_access_original;
    cbn [select_resource storage_match seven address ctype contents];
    rewrite Matched; cbn; rewrite Undecided; cbn; rewrite ?Matched; split; reflexivity.
Qed.
Theorem retained_matched_cell_loses_permission :
  ~ holds_in (resource_meaning no_pred rho_entry (Storage seven)) (transfer_cell w_entry rho_entry seven).
Proof.
  intros [p [Sub [_ [_ Footprint]]]].
  assert (p 1) as Own by (apply Footprint; reflexivity).
  specialize (Sub 1 Own); destruct Sub as [_ Bad]; apply Bad; reflexivity.
Qed.

Lemma impossible_check_false check rho ps P :
  symcheck_sound check -> Forall (fun F => prop_meaning F rho) ps -> ~prop_meaning P rho -> check ps P = false.
Proof.
  intros Sound Path No; destruct (check ps P) eqn:E; [|reflexivity].
  exfalso; apply No; exact (Sound _ _ E rho Path).
Qed.
Example hybrid_match_keeps_predicate_and_drops_alias check :
  symcheck_sound check ->
  check [] (sprop_and (sprop_eq (Lit 1) (Lit 1)) (sprop_eq (Lit 7) (Lit 7))) = true ->
  rem_access true check [] seven [Predicate 0 [Lit 3]; Storage seven] = ([Predicate 0 [Lit 3]],true).
Proof.
  intros Sound Matched.
  assert (check [] (sprop_not (sprop_eq (Lit 1) (Lit 1))) = false) as NotAlias.
  { eapply impossible_check_false with (rho:=rho_entry); [exact Sound|constructor|cbn; tauto]. }
  unfold rem_access,keep_access,keep_access_original; cbn [select_resource storage_match seven address ctype contents].
  rewrite Matched; cbn; rewrite NotAlias; reflexivity.
Qed.
Example missing_match_drops_predicates :
  rem_access true no_solver [] seven [Predicate 0 [Lit 3]; Storage seven] = ([],false).
Proof. reflexivity. Qed.
