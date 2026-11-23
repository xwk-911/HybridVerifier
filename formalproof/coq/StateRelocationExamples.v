From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes GroundChecker Expand
 FreshSymbolRelocation ReadSeedRelocation ResourceRelocationMeaning SymbolicStateRelocation
 RelocatedLookupSoundness SourceExamples.
Import ListNotations.
Definition relocation_full_snapshot := Snapshot true
 [NLAtom 4 [Sym 1;Sym 2]]
 [Storage(Cell(Sym 2)0(Some(Sym 3)))]
 [Predicate 5 [Sym 1;Sym 3]]
 [(7,Sym 2)] [sprop_eq (Sym 2) (Lit 1)].
Definition relocation_full_state := State relocation_full_snapshot [].
Example relocation_full_state_components :
 h (freeze (relocate_state 2 8 relocation_full_state))=[Storage(Cell(Sym 10)0(Some(Sym 11)))] /\
 hopt (freeze (relocate_state 2 8 relocation_full_state))=[Predicate 5 [Sym 1;Sym 11]] /\
 gamma (freeze (relocate_state 2 8 relocation_full_state))=[(7,Sym 10)] /\
 eta (freeze (relocate_state 2 8 relocation_full_state))=[NLAtom 4 [Sym 1;Sym 10]].
Proof. repeat split; reflexivity. Qed.
Theorem relocation_full_state_model pred nl rho w :
 models pred nl (relocation_valuation 2 8 rho) (relocate_state 2 8 relocation_full_state) w <->
 models pred nl rho relocation_full_state w.
Proof. apply relocated_state_realizes. Qed.
Definition relocation_read_state := State
 (Snapshot false [] [Storage(Cell(Sym 2)0(Some(Sym 3)))] [] [] []) [].
Example relocation_real_lookup :
 expand_lookup ground_checker (pi (freeze (relocate_state 2 8 relocation_read_state)))
 (Sym 10) 0 (h (freeze (relocate_state 2 8 relocation_read_state)))=Some(Sym 11).
Proof. reflexivity. Qed.
Theorem relocation_read_value rho pred nl w :models pred nl rho relocation_read_state w ->
 denote (relocation_valuation 2 8 rho) (Sym 11)=denote rho (Sym 3).
Proof.
 intro Model; eapply (@relocated_lookup_value_agreement pred nl rho no_solver ground_checker
 relocation_read_state w (Sym 2) 0 (Sym 3) (Sym 11) 2 8);
 try exact no_solver_sound; try exact ground_checker_sound; try exact Model; reflexivity.
Qed.

(* Soundness alone does not require a checker to ignore symbol numbering. *)
Definition relocation_true_prop :sprop.
Proof.
 refine (@CertifiedSProp [0] (fun _=>True) _ (Some true) _).
 - intros; reflexivity.
 - intros b E rho; inversion E; subst; split; auto.
Defined.
Definition symbol_zero_ground_checker :symcheck :=fun ps P=>
 if existsb (Nat.eqb 0) (prop_vars P) then ground_checker ps P else false.
Theorem symbol_zero_ground_checker_sound :symcheck_sound symbol_zero_ground_checker.
Proof.
 intros ps P Accepted rho Path; unfold symbol_zero_ground_checker in Accepted.
 destruct (existsb (Nat.eqb 0) (prop_vars P)); [eapply ground_checker_sound; eassumption|discriminate].
Qed.
Example sound_checker_changes_after_relocation :
 symbol_zero_ground_checker [] relocation_true_prop=true /\
 symbol_zero_ground_checker [] (relocate_sprop 0 8 relocation_true_prop)=false.
Proof. split; reflexivity. Qed.
Example relocated_true_prop_still_true rho :
 prop_meaning (relocate_sprop 0 8 relocation_true_prop) rho.
Proof. exact I. Qed.
Theorem no_soundness_only_checker_invariance :
 ~ (forall (check:symcheck), symcheck_sound check -> forall start offset ps P,
 check (map (relocate_sprop start offset) ps) (relocate_sprop start offset P)=check ps P).
Proof.
 intro Universal.
 specialize (Universal symbol_zero_ground_checker symbol_zero_ground_checker_sound 0 8 [] relocation_true_prop).
 discriminate Universal.
Qed.
