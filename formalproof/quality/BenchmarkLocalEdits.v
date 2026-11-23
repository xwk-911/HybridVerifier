From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

(* Mathematical obligations for the preregistered six source refactors and
   six behavior-change witnesses. Native C parsing, successful/read-only
   operand accesses, loop/call contracts, and correspondence with these values
   remain separate interfaces. These are not six full C-program proofs. *)
Definition signed_int32 (z:Z) := -2147483648 <= z <= 2147483647.

Theorem vec_growth_expression_equal cap : cap*2+1=2*cap+1.
Proof. lia. Qed.
Theorem vec_growth_intermediates_in_int32 cap :
  4<=cap<=1073741823 ->
  signed_int32 (cap*2) /\ signed_int32 (2*cap) /\
  signed_int32 (cap*2+1) /\ signed_int32 (2*cap+1).
Proof. unfold signed_int32; lia. Qed.
Theorem vec_allocation_bytes_equal cap width :
  (cap*2+1)*width=(2*cap+1)*width.
Proof. rewrite vec_growth_expression_equal; reflexivity. Qed.

Theorem lcs_comparison_same_truth above left : above>=left <-> left<=above.
Proof. lia. Qed.
Theorem list_pointer_guard_same_truth pointer :
  pointer<>0 <-> Z.eqb pointer 0=false.
Proof. symmetry; apply Z.eqb_neq. Qed.
Theorem sort_comparison_same_truth left right : right<left <-> left>right.
Proof. lia. Qed.
Theorem manacher_comparison_same_truth maximum radius :
  maximum<radius <-> radius>maximum.
Proof. lia. Qed.
Theorem stock_source_day_equal day waiting :
  day-waiting-1=(day-1)-waiting.
Proof. lia. Qed.
Theorem stock_source_day_intermediates_in_int32 day waiting :
  1<=day<=990 -> 0<=waiting<=989 ->
  signed_int32 (day-waiting) /\ signed_int32 (day-waiting-1) /\
  signed_int32 (day-1) /\ signed_int32 ((day-1)-waiting).
Proof. unfold signed_int32; lia. Qed.

Theorem vec_changed_append_value : (0+1:Z)<>0.
Proof. lia. Qed.
Theorem vec_extreme_append_needs_overflow_debt :
  ~ signed_int32 (2147483647+1).
Proof. unfold signed_int32; lia. Qed.

Definition set_cell (old:Z->Z) address value :=
  fun query => if Z.eqb query address then value else old query.
Theorem lcs_zero_length_changed_boundary_witness :
  set_cell (fun _=>0) 0 1 (1*0+0)<>0.
Proof. compute; discriminate. Qed.
Theorem list_flipped_null_guard_witness :
  negb (Z.eqb 0 0)=false /\ Z.eqb 0 0=true.
Proof. split; reflexivity. Qed.
Theorem sort_reversed_guard_two_element_witness :
  ~ (2<1) /\ 2>1.
Proof. lia. Qed.
Theorem sort_swapped_two_elements_not_nondecreasing : ~ (2<=1).
Proof. lia. Qed.
Theorem manacher_changed_return length : length+1<>length.
Proof. lia. Qed.
Theorem manacher_changed_return_still_in_int32 length :
  0<=length<=1000 -> signed_int32 (length+1).
Proof. unfold signed_int32; lia. Qed.

Fixpoint answer_scan seed (values:list Z) :=
  match values with []=>seed | value::tail=>answer_scan (Z.max seed value) tail end.
Theorem stock_nonpositive_row_original_answer values :
  Forall (fun value=>value<=0) values -> answer_scan 0 values=0.
Proof.
  intro All; induction All; cbn; [reflexivity|].
  rewrite Z.max_l by lia; exact IHAll.
Qed.
Theorem stock_nonpositive_row_changed_answer values :
  Forall (fun value=>value<=0) values -> answer_scan 1 values=1.
Proof.
  intro All; induction All; cbn; [reflexivity|].
  rewrite Z.max_l by lia; exact IHAll.
Qed.

Print Assumptions vec_growth_expression_equal.
Print Assumptions vec_growth_intermediates_in_int32.
Print Assumptions vec_allocation_bytes_equal.
Print Assumptions lcs_comparison_same_truth.
Print Assumptions list_pointer_guard_same_truth.
Print Assumptions sort_comparison_same_truth.
Print Assumptions manacher_comparison_same_truth.
Print Assumptions stock_source_day_equal.
Print Assumptions stock_source_day_intermediates_in_int32.
Print Assumptions vec_changed_append_value.
Print Assumptions vec_extreme_append_needs_overflow_debt.
Print Assumptions lcs_zero_length_changed_boundary_witness.
Print Assumptions list_flipped_null_guard_witness.
Print Assumptions sort_reversed_guard_two_element_witness.
Print Assumptions sort_swapped_two_elements_not_nondecreasing.
Print Assumptions manacher_changed_return.
Print Assumptions manacher_changed_return_still_in_int32.
Print Assumptions stock_nonpositive_row_original_answer.
Print Assumptions stock_nonpositive_row_changed_answer.

From HybridQCP Require Import SymbolicState.

(* The exporter builds a current manual-coverage VIEW over an unchanged frozen
   native VC. Jobs are extra proof prerequisites, never extra PRE facts. This
   contract does not justify changed antecedents, graph cycles or a verdict
   upgrade, nor does it identify a JSON decoder with this source record. *)
Record manual_coverage_view := ManualCoverageView {
  coverage_goal : hybrid_vc;
  coverage_jobs : list nat
}.
Definition coverage_valid pred nl approved view :=
  vc_valid pred nl (coverage_goal view) /\ Forall approved (coverage_jobs view).

Theorem coverage_preserves_original_vc pred nl approved view :
  coverage_valid pred nl approved view -> vc_valid pred nl (coverage_goal view).
Proof. intros [Goal _]; exact Goal. Qed.

Theorem extra_coverage_jobs_are_conservative pred nl approved goal old_jobs new_jobs :
  incl old_jobs new_jobs ->
  coverage_valid pred nl approved (ManualCoverageView goal new_jobs) ->
  coverage_valid pred nl approved (ManualCoverageView goal old_jobs).
Proof.
  intros Included [Goal Jobs]; split; [exact Goal|].
  apply Forall_forall; intros job Member.
  apply Forall_forall with (x:=job) in Jobs; [exact Jobs|apply Included; exact Member].
Qed.

Theorem extra_jobs_cannot_validate_false_original_vc pred nl approved goal jobs :
  ~vc_valid pred nl goal ->
  ~coverage_valid pred nl approved (ManualCoverageView goal jobs).
Proof. intros Invalid [Goal _]; exact (Invalid Goal). Qed.

Print Assumptions coverage_preserves_original_vc.
Print Assumptions extra_coverage_jobs_are_conservative.
Print Assumptions extra_jobs_cannot_validate_false_original_vc.
