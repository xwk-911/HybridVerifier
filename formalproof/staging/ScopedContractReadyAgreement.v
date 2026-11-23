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

From HybridQCP Require Import RecursiveEntrySafety.
From HybridQCP Require Import RecursiveFunctionReturns.
From HybridQCP Require Import TaggedSourceTree RecursiveLoopPrefixes StructuredProgram ProgramContractReady TreeContractReady BorrowedTree BorrowedSourceProgramSound.
Lemma source_program_contract_ready_agree p : forall requires ensures pre impl rho rho' w,
  agree_on (source_access_program_vars requires ensures p) rho rho' -> program_contract_ready pre impl rho w p -> program_contract_ready pre impl rho' w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros requires ensures pre impl rho rho' w Agree Safe; cbn in Agree,Safe |- *.
  - exact I.
  - destruct Safe as [w' H]; exists w'; eapply assignment_agree; eauto.
  - destruct Safe as [values [address [Args [Addr SafeCall]]]]; exists values,address.
    split; [|tauto]. eapply arguments_evaluate_agree; [|exact Args]. intros z H; apply Agree,in_or_app; auto.
  - destruct Safe as [Sa Sb]; split.
    + apply (IHa requires ensures pre impl rho rho' w); [intros z H; apply Agree,in_or_app; auto|exact Sa].
    + intros w1 Run; apply (IHb requires ensures pre impl rho rho' w1); [intros z H; apply Agree,in_or_app; auto|].
      apply Sb. eapply (@source_access_program_runs_agree requires ensures impl rho' rho); [exact Run|].
      intros z H; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as [v [E [Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact E]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro H.
      * apply (IHa requires ensures pre impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply Yes,H].
      * apply (IHb requires ensures pre impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply No,H].
Qed.

Lemma source_tree_contract_ready_agree p : forall requires ensures call_pre impl rho rho' w,
  agree_on(borrowed_tree_vars requires ensures p)rho rho' ->tree_contract_ready call_pre impl rho w p ->tree_contract_ready call_pre impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros requires ensures call_pre impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply source_program_contract_ready_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa requires ensures call_pre impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb requires ensures call_pre impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@borrowed_tree_runs_agree requires ensures impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa requires ensures call_pre impl rho rho' w)|apply(IHb requires ensures call_pre impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@borrowed_tree_runs_agree requires ensures impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
  - intros count reached Prefix.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(borrowed_tree_vars requires ensures body)rho rho')as Ab by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(body_prefix(fun r w after=>tagged_tree_runs impl  r w body after)rho g w count reached)as P0.
    { eapply body_prefix_agree; [|intros z Member; symmetry; apply Ag,Member|exact Prefix].
      intros before after Run; eapply(@borrowed_tree_runs_agree requires ensures impl rho' rho); [exact Run|intros z Member; symmetry; apply Ab,Member]. }
    destruct(Safe count reached P0)as[[v Eval]Enabled]; split.
    + exists v; eapply cevaluates_agree; eassumption.
    + intros u Eval1 NZ; apply(IH requires ensures call_pre impl rho rho' reached Ab),Enabled with(v:=u); [|exact NZ].
      eapply cevaluates_agree; [intros z Member; symmetry; apply Ag,Member|exact Eval1].
  - exact I.
Qed.
