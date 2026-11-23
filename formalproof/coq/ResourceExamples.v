From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume Consolidate SourceExamples.
Import ListNotations.

Definition cell_pred : pred_interpretation := fun _ args =>
  match args with [a] => undef_data_at a 0 | _ => emp end.
Definition consume_cell_vc := HVC 0 (freeze entry) (predicate_goal cell_pred 0 [Sym 0]).
Definition consumed_cell := with_heaps (State (freeze entry) [consume_cell_vc]) [] [].
Lemma consume_cell_vc_valid : vc_valid cell_pred read_nl consume_cell_vc.
Proof.
  intros rho w [_ [_ [_ [_ NL]]]]. inversion NL as [|? ? Access _]; subst.
  change (read_access (Sym 0) 0 rho w) in Access.
  destruct Access as [Own [Nonzero [v Value]]].
  exists (fun a => a = rho 0); split.
  - intros a E; subst; exact Own.
  - cbn. split; [exact Nonzero|]. split; [exists (Some v); exact Value|intros a; reflexivity].
Qed.
Example missing_predicate_consumption :
  source_consume_pred_step cell_pred no_solver entry 0 [Sym 0] [] =
    Some (consumed_cell,[consume_cell_vc]).
Proof. reflexivity. Qed.
Theorem missing_predicate_has_sound_transfer : exists pc,
  subperm pc (wperm w_entry) /\ cell_pred 0 [1] (wmem w_entry) pc /\
  symbolic_models cell_pred rho_entry (freeze consumed_cell) (transfer w_entry pc).
Proof.
  eapply (@source_pred_step_sound cell_pred read_nl rho_entry no_solver entry w_entry
    0 [Sym 0] [] consumed_cell [consume_cell_vc]).
  - exact no_solver_sound.
  - destruct entry_models as [H [_ Rest]].
    split; [exact H|]. split; [constructor|exact Rest].
  - split; [constructor|discriminate].
  - exact missing_predicate_consumption.
  - constructor; [exact consume_cell_vc_valid|constructor].
Qed.
Theorem source_consumption_requires_transient_nl_relation pc :
  cell_pred 0 [1] (wmem w_entry) pc ->
  ~ models cell_pred read_nl rho_entry consumed_cell (transfer w_entry pc).
Proof.
  intros [_ [_ Footprint]] [_ [_ [_ [_ NL]]]].
  inversion NL as [|? ? Access _]; subst.
  change (read_access (Sym 0) 0 rho_entry (transfer w_entry pc)) in Access.
  destruct Access as [[Own Not] _]. apply Not. apply Footprint; reflexivity.
Qed.

(* The equality checker is a trusted interface. This test needs only its
   success on a concrete reflexive tuple; it does not install an unsound
   always-true solver to manufacture a match. *)
Example matched_predicate_retains_ordinary_frame check :
  check [] (sprop_terms_eq [Lit 1] [Lit 1]) = true ->
  let s := State (Snapshot true []
    [Storage (Cell (Lit 2) 0 (Some (Lit 9))); Predicate 0 [Lit 1]]
    [Storage (Cell (Lit 1) 0 (Some (Lit 7)))] [] []) [] in
  source_consume_pred_step cell_pred check s 0 [Lit 1] [] =
    Some (with_heaps s [Storage (Cell (Lit 2) 0 (Some (Lit 9)))] [],[]).
Proof. intro Checked; cbn in *; unfold source_consume_pred_step,heap_rem_pred; cbn [extract_pred]; cbn; rewrite Checked; reflexivity. Qed.
Example consolidate_only_ordinary_storage :
  sep_facts [Storage (Cell (Lit 1) 0 None); Predicate 0 [Lit 3];
    Storage (Cell (Lit 2) 0 (Some (Lit 9)))] =
    [sprop_not (sprop_eq (Lit 1) (Lit 2))].
Proof. reflexivity. Qed.
