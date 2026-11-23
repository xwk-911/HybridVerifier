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
From HybridQCP Require Import PartitionedSourceProgram SupportedCallPrecondition.
Section SupportedProgram.
Variable demand:nl_demand.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Fixpoint exec_supported_program nl cert check write_update call_update specs code s p n log (Q : nat -> continuation) := match p with
  | PSkip => Q n s log
  | PAssign loc l e T => exec_assignment (recursive_read_predicates canonical table nl) check write_update code loc s l e T n log Q
  | PCall loc fn es x T => exec_supported_source_call demand fuel canonical check table nl cert (ps_keep (specs fn)) call_update code loc s fn es x T
      (ps_requires (specs fn)) (ps_ensures (specs fn)) (ps_select (specs fn)) n log Q
  | PSeq a b => exec_supported_program nl cert check write_update call_update specs code s a n log
      (fun n1 s1 l1 => exec_supported_program nl cert check write_update call_update specs code s1 b n1 l1 Q)
  | PIf g a b => ceval Executing check s g n log (fun out => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_supported_program nl cert check write_update call_update specs code st a (next_symbol out) lt Q)
      (fun sf lf => exec_supported_program nl cert check write_update call_update specs code sf b (next_symbol out) lf Q) (output_log out)) end.
Theorem exec_supported_program_keeps_log p : forall nl cert check wu cu specs code s n log Q,
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_supported_program nl cert check wu cu specs code s p n log Q)).
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros nl cert check wu cu specs code s n log Q Keep v H; cbn.
  - apply Keep; exact H.
  - apply exec_assignment_keeps_log; auto.
  - apply exec_supported_source_call_keeps; auto.
  - apply IHa; [|exact H]. intros next st lt z Hz; apply IHb; auto.
  - apply ceval_keeps_log; [|exact H]. intros out z Hz; apply branch_keeps_log; auto;
      intros st lt u Hu; [apply IHa|apply IHb]; auto.
Qed.
End SupportedProgram.
