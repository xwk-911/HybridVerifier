From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expand
 FreshSymbolRelocation ReadSeedRelocation ResourceRelocationMeaning SymbolicStateRelocation.
Import ListNotations.
Set Implicit Arguments.
Lemma relocation_index_injective start offset x y :
 relocation_index start offset x=relocation_index start offset y -> x=y.
Proof.
 unfold relocation_index; destruct (x <? start) eqn:X, (y <? start) eqn:Y;
 apply Nat.ltb_lt in X || apply Nat.ltb_ge in X;
 apply Nat.ltb_lt in Y || apply Nat.ltb_ge in Y; lia.
Qed.
Lemma relocated_base_same a b start offset :
 base_same (relocate_value start offset a) (relocate_value start offset b)=base_same a b.
Proof.
 destruct a as[va|xa|opa aa|opa aa ab], b as[vb|xb|opb ba|opb ba bb]; cbn; try reflexivity.
 change (Nat.eqb (relocation_index start offset xa) (relocation_index start offset xb)=Nat.eqb xa xb).
 destruct (Nat.eqb xa xb) eqn:E.
 - apply Nat.eqb_eq in E; subst; apply Nat.eqb_refl.
 - apply Nat.eqb_neq; intro Equal; apply relocation_index_injective in Equal.
   apply Nat.eqb_neq in E; contradiction.
Qed.
Theorem relocated_lookup_sound pred nl rho check s w a T v start offset :
 symcheck_sound check -> models pred nl rho s w ->
 expand_lookup check (pi (freeze (relocate_state start offset s)))
   (relocate_value start offset a) T (h (freeze (relocate_state start offset s)))=Some v ->
 wperm w (denote rho a) /\ denote rho a<>0 /\
 wmem w (denote rho a)=Some(T,Some(denote (relocation_valuation start offset rho) v)).
Proof.
 intros Sound Model Found.
 assert (models pred nl (relocation_valuation start offset rho) (relocate_state start offset s) w) as Shifted.
 { apply relocated_state_realizes, Model. }
 pose proof (@expand_lookup_sound pred nl (relocation_valuation start offset rho) check
   (relocate_state start offset s) w (relocate_value start offset a) T v Sound Shifted Found) as Cell.
 change (wperm w (denote (relocation_valuation start offset rho) (relocate_value start offset a)) /\
 denote (relocation_valuation start offset rho) (relocate_value start offset a)<>0 /\
 wmem w (denote (relocation_valuation start offset rho) (relocate_value start offset a))=
 Some(T,Some(denote (relocation_valuation start offset rho) v))) in Cell.
 rewrite relocated_value_realizes in Cell; exact Cell.
Qed.
Theorem relocated_lookup_value_agreement pred nl rho original_check shifted_check s w a T original shifted start offset :
 symcheck_sound original_check -> symcheck_sound shifted_check -> models pred nl rho s w ->
 expand_lookup original_check (pi (freeze s)) a T (h (freeze s))=Some original ->
 expand_lookup shifted_check (pi (freeze (relocate_state start offset s)))
   (relocate_value start offset a) T (h (freeze (relocate_state start offset s)))=Some shifted ->
 denote (relocation_valuation start offset rho) shifted=denote rho original.
Proof.
 intros OriginalSound ShiftedSound Model Original Shifted.
 pose proof (@expand_lookup_sound pred nl rho original_check s w a T original OriginalSound Model Original) as A.
 pose proof (@relocated_lookup_sound pred nl rho shifted_check s w a T shifted start offset ShiftedSound Model Shifted) as B.
 destruct A as[_ [_ A]]; destruct B as[_ [_ B]].
 change (wmem w (denote rho a)=Some(T,Some(denote rho original))) in A.
 rewrite A in B; inversion B; reflexivity.
Qed.
