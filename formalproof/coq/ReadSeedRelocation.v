From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceCases ReadCaseArguments
 ReadResourceSeeds ReadSeedParameters FreshSymbolRelocation ReadPreparationRelocation ReadCaseRelocation.
Import ListNotations.
Set Implicit Arguments.
Definition relocate_resource start offset r := match r with
| Storage (Cell a T v) => Storage (Cell (relocate_value start offset a) T (option_map (relocate_value start offset) v))
| Predicate id args => Predicate id (map (relocate_value start offset) args)
end.
Lemma relocated_spine_arguments s start offset :
 read_spine_arguments (relocate_spine start offset s)=map (relocate_bound start offset) (read_spine_arguments s).
Proof. induction s; cbn; [reflexivity|rewrite IHs1, IHs2, map_app; reflexivity]. Qed.
Lemma relocated_condition_arguments c start offset :
 read_condition_arguments (relocate_condition start offset c)=map (relocate_bound start offset) (read_condition_arguments c).
Proof. destruct c; reflexivity. Qed.
Lemma relocated_conditions_arguments cs start offset :
 read_conditions_arguments (map (relocate_condition start offset) cs)=map (relocate_bound start offset) (read_conditions_arguments cs).
Proof.
 induction cs as[|c cs IH]; cbn; [reflexivity|].
 unfold read_conditions_arguments in IH; rewrite relocated_condition_arguments, IH, map_app; reflexivity.
Qed.
Theorem relocated_case_arguments c start offset :
 read_case_arguments (relocate_case start offset c)=map (relocate_bound start offset) (read_case_arguments c).
Proof.
 unfold read_case_arguments, relocate_case; cbn.
 rewrite relocated_spine_arguments, relocated_conditions_arguments, map_app; reflexivity.
Qed.
Lemma relocated_atom_seed kind args start offset :
 read_atom_seed kind (map (relocate_value start offset) args)=
 option_map (map (relocate_resource start offset)) (read_atom_seed kind args).
Proof.
 destruct kind; cbn; try reflexivity;
 destruct args as[|a[|v[|x xs]]]; reflexivity.
Qed.
Theorem relocated_spine_seed s : forall args start offset,
 read_spine_seed (relocate_spine start offset s) (map (relocate_value start offset) args)=
 option_map (map (relocate_resource start offset)) (read_spine_seed s args).
Proof.
 induction s as[k es|a IHa b IHb]; intros; cbn.
 - apply relocated_atom_seed.
 - rewrite relocated_spine_arguments, length_map, firstn_map, skipn_map, IHa, IHb.
   destruct (read_spine_seed a (firstn (length (read_spine_arguments a)) args)),
     (read_spine_seed b (skipn (length (read_spine_arguments a)) args)); cbn; try reflexivity.
   rewrite map_app; reflexivity.
Qed.
Theorem relocated_case_seed c args start offset :
 read_case_seed (relocate_case start offset c) (map (relocate_value start offset) args)=
 option_map (map (relocate_resource start offset)) (read_case_seed c args).
Proof.
 unfold read_case_seed, relocate_case; cbn.
 rewrite relocated_spine_arguments, length_map, firstn_map; apply relocated_spine_seed.
Qed.
Lemma relocated_fresh_parameters count : forall start offset n,
 start<=n -> map (relocate_value start offset) (fresh_read_parameters n count)=fresh_read_parameters (offset+n) count.
Proof.
 induction count as[|count IH]; intros start offset n Le; [reflexivity|].
 unfold fresh_read_parameters in *; cbn [seq map].
 change (Sym (if n <? start then n else offset+n)::map (relocate_value start offset) (map Sym (seq (S n) count))=
   Sym(offset+n)::map Sym (seq (S(offset+n)) count)).
 assert (n <? start=false) as E by (apply Nat.ltb_ge; lia); rewrite E.
 rewrite IH by lia. replace (offset+S n) with (S(offset+n)) by lia; reflexivity.
Qed.
Theorem relocated_seed_parameters c start offset n :start<=n ->
 read_seed_parameters (relocate_case start offset c) (offset+n)=
 map (relocate_value start offset) (read_seed_parameters c n).
Proof.
 intro Le; unfold read_seed_parameters; rewrite relocated_case_arguments, length_map.
 symmetry; apply relocated_fresh_parameters, Le.
Qed.
Theorem relocated_seed_next c start offset n :
 read_seed_next (relocate_case start offset c) (offset+n)=offset+read_seed_next c n.
Proof. unfold read_seed_next; rewrite relocated_case_arguments, length_map; lia. Qed.
Theorem prepare_relocated_seed c start offset n :start<=n ->
 prepare_read_seed (relocate_case start offset c) (offset+n)=
 option_map (map (relocate_resource start offset)) (prepare_read_seed c n).
Proof.
 intro Le; unfold prepare_read_seed; rewrite relocated_seed_parameters by exact Le.
 apply relocated_case_seed.
Qed.
Lemma relocated_spine_tests s : forall start offset values,
 read_spine_tests (relocate_spine start offset s) values <-> read_spine_tests s values.
Proof.
 induction s; intros; cbn; [reflexivity|].
 rewrite relocated_spine_arguments, length_map, IHs1, IHs2; reflexivity.
Qed.
Lemma relocated_condition_values c start offset nl w values :
 read_condition_values nl w (relocate_condition start offset c) values <-> read_condition_values nl w c values.
Proof. destruct c; reflexivity. Qed.
Lemma relocated_conditions_values cs : forall start offset nl w values,
 read_conditions_values nl w (map (relocate_condition start offset) cs) values <-> read_conditions_values nl w cs values.
Proof.
 induction cs as[|c cs IH]; intros; cbn; [reflexivity|].
 rewrite relocated_condition_arguments, length_map, relocated_condition_values, IH; reflexivity.
Qed.
Theorem relocated_case_constraints c start offset nl w values :
 read_case_constraints nl w (relocate_case start offset c) values <-> read_case_constraints nl w c values.
Proof.
 unfold read_case_constraints, relocate_case; cbn.
 rewrite relocated_spine_arguments, length_map, relocated_spine_tests, relocated_conditions_values; reflexivity.
Qed.
