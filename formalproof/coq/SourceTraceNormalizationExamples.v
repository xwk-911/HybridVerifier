From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 BoundValueReadTrace SourceValueReadTrace ReadCaseValueTrace NormalizedSourceReadTrace AutomaticSourceReadTrace
 ArgumentReadFootprint ResolvedReadTrace SourceExamples ExpressionReadFootprint.
Import ListNotations.
Definition reorder_world :=World (fun _=>Some(0,Some 7))(fun a=>a=1 \/a=2)(fun _=>None).
Definition reorder_nl :nl_interpretation :=fun _ _ _=>True.
Definition reorder_read a :=BRead(BValue(QFree(Lit a)))0.
Definition reorder_pure :=ReadPure(fun _=>True).
Definition reorder_formula :=ReadNL 0 [reorder_read 2](ReadAtom reorder_pure [reorder_read 1]).
Definition reorder_case :=ReadSourceCase(ReadLeaf reorder_pure [reorder_read 1])[ReadNLCondition 0 [reorder_read 2]].
Lemma reorder_bound_trace rho a :a=1 \/a=2 ->bound_value_reads rho[]reorder_world(reorder_read a)7[a].
Proof.
 intro Own; change(bound_value_reads rho[]reorder_world(reorder_read a)7([]++[a])).
 eapply BVR_read; [constructor; reflexivity|exact Own|destruct Own; lia|reflexivity].
Qed.
Lemma reorder_argument_trace rho a :a=1 \/a=2 ->argument_value_reads rho[]reorder_world[reorder_read a][7][a].
Proof.
 intro Own; change(argument_value_reads rho[]reorder_world[reorder_read a][7]([a]++[])); constructor; [apply reorder_bound_trace,Own|constructor].
Qed.
Example reorder_source_reads rho :source_value_trace no_pred reorder_nl rho[]reorder_world reorder_formula(fun _=>False)[2;1].
Proof.
 exists[7],[2],[1]; split; [apply reorder_argument_trace; auto|]. split; [exact I|]. split; [|reflexivity].
 exists[7]; split; [apply reorder_argument_trace; auto|]. split; [exact I|intros x F; exact F].
Qed.
Example reorder_normalization :normalize_read_source reorder_formula=Some[reorder_case].
Proof. reflexivity. Qed.
Example reorder_case_reads rho :case_value_trace no_pred reorder_nl rho[]reorder_world reorder_case(fun _=>False)[1;2].
Proof.
 exists[1],[2]; split.
 - exists[7]; split; [apply reorder_argument_trace; auto|]. split; [exact I|intros x F; exact F].
 - split; [|reflexivity]. exists[2],[]; split; [exists[7]; split; [apply reorder_argument_trace; auto|exact I]|split; reflexivity].
Qed.
Example normalization_changes_read_order :([2;1]:list nat)<>[1;2].
Proof. discriminate. Qed.
Example normalization_preserves_read_addresses :same_read_addresses[2;1][1;2].
Proof. intro x; cbn; tauto. Qed.
Example normalization_preserves_footprint old :forall x,trace_footprint old [2;1] x <->trace_footprint old [1;2] x.
Proof. apply trace_footprint_same_addresses,normalization_preserves_read_addresses. Qed.
Example automatic_reordering_at_nonzero_origin :automatic_read_source_cases []reorder_formula 17=Some([reorder_case],17).
Proof. reflexivity. Qed.
Example actual_reordered_argument_trace rho :argument_reads rho[]reorder_world(read_case_arguments reorder_case)[7;7][1;2].
Proof.
 apply(@argument_reads_value_environment (read_case_arguments reorder_case)rho[]reorder_world[7;7][1;2]); [repeat constructor|].
 change(argument_value_reads rho[]reorder_world([reorder_read 1]++[reorder_read 2])([7]++[7])([1]++[2])).
 apply argument_value_reads_app; apply reorder_argument_trace; auto.
Qed.
Example automatic_reordering_preserves_old_symbols rho :exists rho' c values reads,
 agrees_below 17 rho rho' /\In c [reorder_case] /\argument_reads rho'[]reorder_world(read_case_arguments c)values reads /\
 read_case_values no_pred reorder_nl reorder_world c values(fun _=>False) /\same_read_addresses[2;1]reads.
Proof.
 apply(@automatic_source_address_sets no_pred reorder_nl rho[]reorder_formula 17[reorder_case]17 reorder_world(fun _=>False)[2;1]);
 try solve[intros x F; contradiction].
 - exact automatic_reordering_at_nonzero_origin.
 - exists[2;1]; split; [apply reorder_source_reads|apply same_read_addresses_refl].
Qed.
Definition reorder_conditional :=ReadIf(BValue(QFree(Lit 0)))
 (ReadAtom reorder_pure[reorder_read 0])reorder_formula.
Definition reorder_selected_case :=add_read_condition(ReadGuardCondition(BValue(QFree(Lit 0)))false)reorder_case.
Example selected_source_trace_avoids_invalid_read rho :source_value_trace no_pred reorder_nl rho[]reorder_world reorder_conditional(fun _=>False)[2;1].
Proof.
 exists 0,[],[2;1]; split; [constructor; reflexivity|]. split; [apply reorder_source_reads|reflexivity].
Qed.
Example selected_case_membership :exists cases,normalize_read_source reorder_conditional=Some cases /\In reorder_selected_case cases.
Proof. eexists; split; [reflexivity|right; left; reflexivity]. Qed.
Example selected_case_trace_avoids_invalid_read rho :case_value_trace no_pred reorder_nl rho[]reorder_world reorder_selected_case(fun _=>False)[1;2].
Proof.
 exists[1],[2]; split.
 - exists[7]; split; [apply reorder_argument_trace; auto|]. split; [exact I|intros x F; exact F].
 - split; [|reflexivity]. exists [],[2]; split; [exists 0; split; [constructor; reflexivity|reflexivity]|].
   split; [exists[2],[]; split; [exists[7]; split; [apply reorder_argument_trace; auto|exact I]|split; reflexivity]|reflexivity].
Qed.
