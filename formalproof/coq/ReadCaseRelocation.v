From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation
 ReadSourceCases AutomaticReadSourceCases FreshSymbolRelocation ReadPreparationRelocation.
Import ListNotations.
Set Implicit Arguments.
Fixpoint relocate_spine start offset s := match s with
| ReadLeaf k args => ReadLeaf k (map (relocate_bound start offset) args)
| ReadJoin a b => ReadJoin (relocate_spine start offset a) (relocate_spine start offset b)
end.
Definition relocate_condition start offset c := match c with
| ReadNLCondition id args => ReadNLCondition id (map (relocate_bound start offset) args)
| ReadGuardCondition g positive => ReadGuardCondition (relocate_bound start offset g) positive
end.
Definition relocate_case start offset c := ReadSourceCase
 (relocate_spine start offset (read_case_spine c))
 (map (relocate_condition start offset) (read_case_conditions c)).
Lemma relocate_case_combine start offset a b :
 relocate_case start offset (combine_read_cases a b)=
 combine_read_cases (relocate_case start offset a) (relocate_case start offset b).
Proof. unfold relocate_case, combine_read_cases; cbn; rewrite map_app; reflexivity. Qed.
Lemma relocate_case_condition start offset condition c :
 relocate_case start offset (add_read_condition condition c)=
 add_read_condition (relocate_condition start offset condition) (relocate_case start offset c).
Proof. reflexivity. Qed.
Lemma relocate_case_conditions start offset condition cs :
 map (relocate_case start offset) (map (add_read_condition condition) cs)=
 map (add_read_condition (relocate_condition start offset condition)) (map (relocate_case start offset) cs).
Proof. induction cs; cbn; [reflexivity|rewrite relocate_case_condition, IHcs; reflexivity]. Qed.
Lemma relocate_case_product start offset a b :
 map (relocate_case start offset) (product_read_cases a b)=
 product_read_cases (map (relocate_case start offset) a) (map (relocate_case start offset) b).
Proof.
 induction a as[|c a IH]; cbn; [reflexivity|].
 unfold product_read_cases in *; cbn; rewrite map_app, IH; f_equal.
 clear IH. induction b as[|d b IHb]; cbn; [reflexivity|rewrite relocate_case_combine, IHb; reflexivity].
Qed.
Theorem normalize_relocated_source f : forall start offset,
 normalize_read_source (relocate_source start offset f)=
 option_map (map (relocate_case start offset)) (normalize_read_source f).
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros; cbn.
 - reflexivity.
 - rewrite IH; destruct (normalize_read_source body); cbn; [rewrite relocate_case_conditions|]; reflexivity.
 - rewrite IHa, IHb; destruct (normalize_read_source a), (normalize_read_source b); cbn;
   [rewrite relocate_case_product| | |]; reflexivity.
 - rewrite IHa, IHb; destruct (normalize_read_source a), (normalize_read_source b); cbn;
   [rewrite map_app| | |]; reflexivity.
 - reflexivity.
 - rewrite IHa, IHb; destruct (normalize_read_source a), (normalize_read_source b); cbn;
   [rewrite map_app, !relocate_case_conditions| | |]; reflexivity.
Qed.
Theorem automatic_cases_shift_origin env f start offset cases next :
 below start (terms_vars env) -> below start (read_formula_vars f) ->
 automatic_read_source_cases env f start=Some(cases,next) ->
 automatic_read_source_cases env f (offset+start)=Some(map (relocate_case start offset) cases,offset+next).
Proof.
 intros Env Vars Run; unfold automatic_read_source_cases in *.
 destruct (prepare_read_source env f start) as[[prepared last]|]eqn:P; [|discriminate].
 destruct (normalize_read_source prepared) as[cs|]eqn:N; inversion Run; subst cases next.
 rewrite (@prepare_source_shift_origin env f start offset prepared last Env Vars P).
 rewrite normalize_relocated_source, N; reflexivity.
Qed.
Theorem automatic_cases_shift_selected env f start offset cases next index c :
 below start (terms_vars env) -> below start (read_formula_vars f) ->
 automatic_read_source_cases env f start=Some(cases,next) -> nth_error cases index=Some c ->
 exists shifted, automatic_read_source_cases env f (offset+start)=Some(shifted,offset+next) /\
 nth_error shifted index=Some(relocate_case start offset c) /\ length shifted=length cases.
Proof.
 intros Env Vars Run Selected; exists (map (relocate_case start offset) cases); split.
 - apply automatic_cases_shift_origin; assumption.
 - rewrite nth_error_map, Selected, length_map; auto.
Qed.
