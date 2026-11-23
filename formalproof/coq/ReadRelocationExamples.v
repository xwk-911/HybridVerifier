From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation ReadSourceCases
 AutomaticReadSourceCases ReadInstantiationExamples ReadCompilationExchangeExamples
 FreshSymbolRelocation ReadPreparationRelocation ReadCaseRelocation.
Import ListNotations.

Example prepared_binder_shifted :
 prepare_read_source [Sym 0] binder_read_template 9=
 Some(relocate_source 1 8 prepared_binder_instance,10).
Proof. apply (@prepare_source_shift_origin [Sym 0] binder_read_template 1 8 prepared_binder_instance 2); cbn; try (intros x [<-|[]]; lia); try (intros x []); reflexivity. Qed.
Definition branching_binder_template := ReadOr binder_read_template binder_read_template.
Definition branching_binder_cases := Eval cbv in
 match automatic_read_source_cases [Sym 0] branching_binder_template 1 with
 |Some(cs,_)=>cs |None=>[] end.
Example branching_binder_original_run :
 automatic_read_source_cases [Sym 0] branching_binder_template 1=Some(branching_binder_cases,3).
Proof. reflexivity. Qed.
Example branching_binder_case_count :length branching_binder_cases=2.
Proof. reflexivity. Qed.
Example branching_binder_shifted_run :
 automatic_read_source_cases [Sym 0] branching_binder_template 9=
 Some(map (relocate_case 1 8) branching_binder_cases,11).
Proof.
 apply (@automatic_cases_shift_origin [Sym 0] branching_binder_template 1 8 branching_binder_cases 3); cbn; try (intros x [<-|[]]; lia); try (intros x []); reflexivity.
Qed.
Example branching_binder_witnesses_distinct :
 prepare_read_source [Sym 0] branching_binder_template 9=
 Some(ReadOr (relocate_source 1 8 prepared_binder_instance)
   (relocate_source 1 9 prepared_binder_instance),11).
Proof. reflexivity. Qed.
Definition conditional_binder_template := ReadIf (BValue (QBound 0))
 binder_read_template (ReadExists (ReadAtom ReadEmp [])).
Example conditional_binder_next_tracks_both_branches :
 exists cs, automatic_read_source_cases [Sym 0] conditional_binder_template 9=Some(cs,11) /\ length cs=2.
Proof. eexists; split; reflexivity. Qed.
Example shifted_second_case_selected :
 nth_error (map (relocate_case 1 8) branching_binder_cases) 1=
 option_map (relocate_case 1 8) (nth_error branching_binder_cases 1).
Proof. apply nth_error_map. Qed.
