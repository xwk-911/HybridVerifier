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
Fixpoint program_contract_ready (pre:nat->list nat->world->Prop)(impl:function_semantics)rho w p :Prop :=match p with
 |PSkip=>True
 |PAssign _ lhs rhs T=>exists after,assignment_executes rho w lhs rhs T after
 |PCall _ fn es x T=>exists values address,arguments_evaluate rho w es values /\wenv w x=Some address /\pre fn values w /\
   forall value middle,impl fn values w value middle ->exists after,concrete_write middle address T value after
 |PSeq a b=>program_contract_ready pre impl rho w a /\forall middle,program_runs impl rho w a middle ->program_contract_ready pre impl rho middle b
 |PIf g a b=>exists v,cevaluates rho w g v /\(v<>0 ->program_contract_ready pre impl rho w a) /\(v=0 ->program_contract_ready pre impl rho w b)end.
Lemma program_contract_ready_agree p : forall specs pre impl rho rho' w,
  agree_on (partitioned_program_vars specs p) rho rho' -> program_contract_ready pre impl rho w p -> program_contract_ready pre impl rho' w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros specs pre impl rho rho' w Agree Safe; cbn in Agree,Safe |- *.
  - exact I.
  - destruct Safe as [w' H]; exists w'; eapply assignment_agree; eauto.
  - destruct Safe as [values [address [Args [Addr SafeCall]]]]; exists values,address.
    split; [|tauto]. eapply arguments_evaluate_agree; [|exact Args]. intros z H; apply Agree,in_or_app; auto.
  - destruct Safe as [Sa Sb]; split.
    + apply (IHa specs pre impl rho rho' w); [intros z H; apply Agree,in_or_app; auto|exact Sa].
    + intros w1 Run; apply (IHb specs pre impl rho rho' w1); [intros z H; apply Agree,in_or_app; auto|].
      apply Sb. eapply (@partitioned_runs_agree specs impl rho' rho); [exact Run|].
      intros z H; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as [v [E [Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact E]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro H.
      * apply (IHa specs pre impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply Yes,H].
      * apply (IHb specs pre impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply No,H].
Qed.
Theorem program_contract_recursive_ready pre rho functions p :forall w,
 program_contract_ready pre(recursive_function_returns rho functions)rho w p <->recursive_program_ready pre rho functions w p.
Proof.
 induction p; intro w; cbn; try reflexivity.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
Qed.
