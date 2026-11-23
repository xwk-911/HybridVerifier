From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceProgram.
From HybridQCP Require Import CallPrefixSafety CallWritebackSafety PartitionedSourcePartialContract PartitionedSourceCallPrefix.

From HybridQCP Require Import PartitionedSourcePreconditions PartitionedSourcePrefixProgram.
From HybridQCP Require Import CPSProgramContractReady.
From HybridQCP Require Import SupportedCallPrecondition SourceEntryWorldTransfer.
From HybridQCP Require Import SupportedProgramExec SupportedProgramReady.
From HybridQCP Require Import ProjectedCallRelation.
From HybridQCP Require Import CheckedSupportedCall CheckedSupportedProgram.
Section CheckedContractReady.
Variable frame:permission.
Variable fuel : nat.
Variable canonical : symcheck.
Variable table : read_predicate_table.
Variable call_pre : nat->list nat->world->Prop.
Let pred nl := recursive_read_predicates canonical table nl.
Theorem exec_checked_contract_calls_ready p : forall nl impl cert check wu cu specs code s w rho n log Q final demand checker,
  partitioned_checked_supported_interfaces frame canonical table call_pre nl cert check wu cu specs impl demand checker ->
  models (pred nl) nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (partitioned_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code s p n log Q=(true,final) -> log_valid (pred nl) nl final ->
  partitioned_calls_ready (pred nl) nl specs(frame_projected_returns frame impl)rho w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros nl impl cert check wu cu specs code s w rho n log Q final demand checker Interfaces Model Wf Bs Bp Keep Run Valid;
    pose proof Interfaces as [Checker Canonical Sound Local Demand Accepted Coverage Policy WU WS CU CS Contracts Precondition Selectors]; cbn in Run,Bp |- *; try exact I.
  - apply below_app in Bp as [Bes Bp]; apply below_app in Bp as [Bpre Bpost].
    intros values Actual.
    destruct(@exec_checked_supported_source_call_precondition demand fuel canonical check table nl cert(ps_keep(specs fn))cu code loc s fn es x T(ps_requires(specs fn))(ps_ensures(specs fn))(ps_select(specs fn))n log Q final rho w
      Sound Model Wf Bs Bes Bpre Keep Run Valid)as(actualValues & address & logical & Args & Env & Sub & Meaning).
    assert(actualValues=values)as Equal by(eapply arguments_evaluate_deterministic; eassumption); subst actualValues.
    exists logical; split; [exact Sub|].
    eapply supported_source_world_transfer; [exact(@recursive_read_predicates_local canonical table nl Local)|exact Demand| |exact Sub|exact Meaning].
    split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros localname Member a Binding; exact Binding].
  - apply below_app in Bp as [Ba Bb].
    assert (forall next, preserves_log (fun st lt=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code st b next lt Q)) as Kb.
    { intros next st lt v H; apply exec_checked_supported_program_keeps_log; auto. }
    split.
    + exact (IHa nl impl cert check wu cu specs code s w rho n log _ final demand checker Interfaces Model Wf Bs Ba Kb Run Valid).
    + intros w1 Actual.
      destruct (@exec_checked_supported_program_ready_sound frame fuel canonical table call_pre a nl impl cert check wu cu specs code s w rho n log _ final
        demand checker Interfaces Model Wf Bs Ba Kb Run Valid) as [Safe All].
      destruct (All w1 Actual) as [rho1 [n1 [s1 [l1 [f1 [Ag [Le [M1 [W1 [B1 [Run1 [Vl Vf]]]]]]]]]]]].
      apply (@partitioned_calls_ready_rebase (pred nl) nl specs(frame_projected_returns frame impl)rho rho1 w1 n b Ag Bb).
      exact (IHb nl impl cert check wu cu specs code s1 w1 rho1 n1 l1 Q f1
        demand checker Interfaces M1 W1 B1 (@below_mono n n1 _ Le Bb) Keep Run1 Vf).
  - apply below_app in Bp as [Bg Bp]; apply below_app in Bp as [Ba Bb].
    set (Kg := fun out : answer=>BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code st a (next_symbol out) lt Q)
      (fun sf lf=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Kkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt z Hz; apply exec_checked_supported_program_keeps_log; auto. }
    destruct (@ceval_sound_wf g (pred nl) nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Kkeep Run Valid)
      as [rho1 [guard [fg [Ag [Le [B1 [Bt [M1 [W1 [Eval [Branch Vg]]]]]]]]]]].
    intros v Actual; assert (v=denote rho1 (output_value guard)) as Eq by (eapply cevaluates_deterministic; eauto); subst v.
    unfold Kg in Branch; split.
    + intro Nonzero.
      assert (preserves_log (fun sf lf=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt z Hz; apply exec_checked_supported_program_keeps_log; auto. }
      destruct (@branch_true_sound (pred nl) nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep Branch Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply (@partitioned_calls_ready_rebase (pred nl) nl specs(frame_projected_returns frame impl)rho rho1 w n a Ag Ba).
      exact (IHa nl impl cert check wu cu specs code _ w rho1 _ (output_log guard) Q la demand checker Interfaces Ma W1 Bound
        (@below_mono n (next_symbol guard) _ Le Ba) Keep Ra Va).
    + intro Zero.
      assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound (pred nl) nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard Branch Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply (@partitioned_calls_ready_rebase (pred nl) nl specs(frame_projected_returns frame impl)rho rho1 w n b Ag Bb).
      exact (IHb nl impl cert check wu cu specs code _ w rho1 _ lb Q _ demand checker Interfaces Mb W1 Bound
        (@below_mono n (next_symbol guard) _ Le Bb) Keep Rb Vb).
Qed.

End CheckedContractReady.

From HybridQCP Require Import TreeContractReady TaggedSourceTree LoopBodyInterface TaggedSourceTreeReadiness.
Theorem checked_supported_program_contract_ready_body frame fuel canonical table nl impl cert check wu cu specs code p demand checker call_pre :
 partitioned_checked_supported_interfaces frame canonical table call_pre nl cert check wu cu specs impl demand checker ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun s n log Q=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code s p n log Q)
 (tagged_tree_vars specs(TProgram p))
 (tree_contract_source_ready(recursive_read_predicates canonical table nl)nl specs call_pre(frame_projected_returns frame impl)(TProgram p))
 (fun rho w after=>tagged_tree_runs(frame_projected_returns frame impl)rho w(TProgram p)after).
Proof.
 intros Interfaces s w rho n log Q final Model Wf Bound Bp Fin Keep Run Valid.
 destruct(@exec_checked_supported_program_ready_sound frame fuel canonical table call_pre p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bound Bp Keep Run Valid)as[Safe All].
 split.
 - split; [exact Safe|].
   exact(@exec_checked_contract_calls_ready frame fuel canonical table call_pre p nl impl cert check wu cu specs code s w rho n log Q final demand checker
   Interfaces Model Wf Bound Bp Keep Run Valid).
 - intros after Actual; inversion Actual; subst; apply All; assumption.
Qed.
