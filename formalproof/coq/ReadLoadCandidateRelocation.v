From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expand ControlExpansion
 FreshReadGuards AliasLoad RefiningLoad FreshSymbolRelocation ReadSeedRelocation ResourceRelocationMeaning.
Import ListNotations.
Set Implicit Arguments.
Definition relocate_expansion start offset out := Expansion
 (relocate_value start offset (expanded_value out)) (offset+expanded_next out)
 (map (relocate_resource start offset) (expanded_delta out)).
Definition relocate_path start offset path := PathExpansion
 (relocate_expansion start offset (path_out path))
 (map (relocate_value start offset) (path_tests path)).
Definition relocate_unknown_candidate start offset (entry:term*list resource) :=
 (relocate_value start offset (fst entry),map (relocate_resource start offset) (snd entry)).
Lemma relocated_fresh_guards hs :forall a start offset,
 fresh_guards (map (relocate_resource start offset) hs) (relocate_value start offset a)=
 map (relocate_value start offset) (fresh_guards hs a).
Proof.
 induction hs as[|r hs IH]; intros; cbn; [reflexivity|].
 destruct r as[[b T v]|id args]; cbn; rewrite IH; reflexivity.
Qed.
Theorem relocated_alias_candidates hs :forall a T n start offset,
 alias_candidates (map (relocate_resource start offset) hs) (relocate_value start offset a) T (offset+n)=
 map (relocate_path start offset) (alias_candidates hs a T n).
Proof.
 induction hs as[|r hs IH]; intros; cbn; [reflexivity|].
 destruct r as[[b U[v|]]|id args]; cbn; try apply IH.
 destruct (Nat.eqb T U); cbn; rewrite IH; reflexivity.
Qed.
Lemma relocate_unknown_tail r entries start offset :
 map (fun entry:term*list resource => (fst entry,relocate_resource start offset r::snd entry))
   (map (relocate_unknown_candidate start offset) entries)=
 map (relocate_unknown_candidate start offset)
   (map (fun entry:term*list resource => (fst entry,r::snd entry)) entries).
Proof. induction entries as[|[a rs] rest IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.
Theorem relocated_unknown_candidates hs :forall T v start offset,
 unknown_load_candidates (map (relocate_resource start offset) hs) T (relocate_value start offset v)=
 map (relocate_unknown_candidate start offset) (unknown_load_candidates hs T v).
Proof.
 induction hs as[|r hs IH]; intros; cbn; [reflexivity|].
 rewrite map_app, IH, relocate_unknown_tail; f_equal.
 destruct r as[[a U[u|]]|id args]; cbn; try reflexivity.
 destruct (Nat.eqb T U); reflexivity.
Qed.
Theorem relocated_path_tests path start offset rho :
 path_holds (relocation_valuation start offset rho) (relocate_path start offset path) <-> path_holds rho path.
Proof.
 unfold path_holds, relocate_path; cbn; rewrite Forall_map.
 induction (path_tests path) as[|t ts IH]; [split; intros; constructor|].
 rewrite !Forall_cons_iff, IH.
 rewrite relocated_value_denote.
 rewrite (@term_agree (relocation_pullback start offset (relocation_valuation start offset rho)) rho t);
 [reflexivity|intros x Member; apply relocation_valuation_recovers].
Qed.
Theorem relocated_unknown_candidate_selected hs T v start offset index entry :
 nth_error (unknown_load_candidates hs T v) index=Some entry ->
 nth_error (unknown_load_candidates (map (relocate_resource start offset) hs) T (relocate_value start offset v)) index=
 Some(relocate_unknown_candidate start offset entry).
Proof. intro Selected; rewrite relocated_unknown_candidates, nth_error_map, Selected; reflexivity. Qed.
Theorem relocated_alias_candidate_selected hs a T n start offset index path :
 nth_error (alias_candidates hs a T n) index=Some path ->
 nth_error (alias_candidates (map (relocate_resource start offset) hs) (relocate_value start offset a) T (offset+n)) index=
 Some(relocate_path start offset path).
Proof. intro Selected; rewrite relocated_alias_candidates, nth_error_map, Selected; reflexivity. Qed.
