From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes GroundChecker
 Expand ControlExpansion AliasLoad RefiningLoad ExactLoadFootprint SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition exact_cached_state := State(Snapshot false [] [Storage(Cell(Lit 1)0(Some(Lit 7)))] [] [] []) [].
Definition exact_cached_address := Unary (fun x=>x) (Lit 1).
Lemma exact_cached_heap rho :
 heap_meaning no_pred rho(h(freeze exact_cached_state))(wmem initialized_unknown_world)(fun x=>x=1).
Proof.
 exists(fun x=>x=1),(fun _=>False); split; [intros x H F; contradiction|].
 split; [intro x; tauto|]. split.
 - split; [discriminate|]. split; [reflexivity|intro x; reflexivity].
 - intros x F; contradiction.
Qed.
Lemma exact_cached_model rho :models no_pred read_nl rho exact_cached_state initialized_unknown_world.
Proof.
 split.
 - exists(fun x=>x=1); split; [intros x H; exact H|apply exact_cached_heap].
 - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma exact_cached_bounded n :bounded_state n exact_cached_state.
Proof. intros x Member; cbn in Member; contradiction. Qed.
Example exact_cached_solvers_take_different_routes :
 expand_lookup no_solver [] exact_cached_address 0 (h(freeze exact_cached_state))=None /\
 expand_lookup ground_checker [] exact_cached_address 0 (h(freeze exact_cached_state))=Some(Lit 7).
Proof. split; reflexivity. Qed.
Example exact_cached_path_counts_differ :
 length(expand_refining_load no_solver exact_cached_state exact_cached_address 0 0)=2 /\
 length(expand_refining_load ground_checker exact_cached_state exact_cached_address 0 9)=1.
Proof. split; reflexivity. Qed.
Theorem exact_cached_routes_same_footprint :
 exact_load_run no_pred read_nl zero_valuation no_solver exact_cached_state initialized_unknown_world exact_cached_address 0 0 7(fun x=>x=1) /\
 exact_load_run no_pred read_nl zero_valuation ground_checker exact_cached_state initialized_unknown_world exact_cached_address 0 9 7(fun x=>x=1).
Proof.
 apply exact_load_checker_and_origin_independent.
 - exact no_solver_sound.
 - exact ground_checker_sound.
 - apply exact_cached_model.
 - apply exact_cached_bounded.
 - apply exact_cached_bounded.
 - intros x Member; contradiction.
 - intros x Member; contradiction.
 - apply exact_cached_heap.
 - intros x H; exact H.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - left; exists(Lit 1),0,(Some(Lit 7)); split; [left; reflexivity|reflexivity].
Qed.
Theorem exact_unknown_origins_same_footprint :
 exact_load_run no_pred read_nl zero_valuation no_solver unknown_read_state initialized_unknown_world (Lit 1) 0 0 7(fun x=>x=1) /\
 exact_load_run no_pred read_nl zero_valuation ground_checker unknown_read_state initialized_unknown_world (Lit 1) 0 9 7(fun x=>x=1).
Proof.
 apply exact_load_checker_and_origin_independent.
 - exact no_solver_sound.
 - exact ground_checker_sound.
 - apply unknown_read_model.
 - exact unknown_read_bounded.
 - intros x Member; cbn in Member; contradiction.
 - intros x Member; contradiction.
 - intros x Member; contradiction.
 - apply unknown_read_heap.
 - intros x H; exact H.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - left; exists(Lit 1),0,None; split; [left; reflexivity|reflexivity].
Qed.
Definition exact_empty_state :=State(Snapshot false [] [] [] [] []) [].
Theorem exact_fresh_read_footprint :
 exact_load_run no_pred read_nl zero_valuation no_solver exact_empty_state initialized_unknown_world (Lit 1) 0 0 7(fun _=>False).
Proof.
 unfold exact_load_run; apply outside_load_exact.
 - exact no_solver_sound.
 - split.
   + exists(fun _=>False); split; [intros x F; contradiction|intros x F; contradiction].
   + split; [constructor|]. split; [constructor|]. split; constructor.
 - intros x Member; contradiction.
 - intros x Member; contradiction.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - reflexivity.
 - discriminate.
 - reflexivity.
 - intro F; contradiction.
Qed.
Example exact_footprint_does_not_duplicate_known_owner x :
 load_footprint(fun y=>y=1)1 x <-> x=1.
Proof. exact (@load_footprint_existing (fun y=>y=1) 1 eq_refl x). Qed.
Example exact_fresh_footprint_has_only_read_address x :
 load_footprint(fun _=>False)1 x <-> x=1.
Proof. unfold load_footprint; tauto. Qed.
