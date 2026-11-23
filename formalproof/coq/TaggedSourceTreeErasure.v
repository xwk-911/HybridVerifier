From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite StructuredProgram MixedAssertions MixedProgram MixedLoopRules.
From HybridQCP Require Import PartitionedSourceProgram TaggedSourceLoopOutcome ReadSourceAssertions.
From HybridQCP Require Import RecursiveReadPredicates ReadPredicateDeclarations.
From HybridQCP Require Import MixedTree.
From HybridQCP Require Import TaggedSourceTree.
Import ListNotations.
Set Implicit Arguments.
(* Concrete execution never inspects loop invariant annotations. This erasure
   compares execution and safety only, not verification acceptance. *)
Fixpoint erase_tagged_tree p :mixed_statement :=match p with
 |TProgram p=>MProgram p
 |TSequence a b=>MSequence(erase_tagged_tree a)(erase_tagged_tree b)
 |TConditional g a b=>MConditional g(erase_tagged_tree a)(erase_tagged_tree b)
 |TLocal loc x T body=>MLocal loc x T(erase_tagged_tree body)
 |TWhile loc inv g body=>MWhile loc(HPhi QEmp)g(erase_tagged_tree body)
 |TRewrite loc lhs rhs select upd=>MRewrite loc lhs rhs select upd end.
Lemma tagged_run_erases impl rho w p after :tagged_tree_runs impl rho w p after ->mixed_tree_runs impl rho w(erase_tagged_tree p)after.
Proof.
 intro Run; induction Run; cbn; eauto using MR_program,MR_sequence,MR_true,MR_false,MR_local,MR_while_false,MR_while_true,MR_rewrite.
Qed.
Lemma tagged_run_from_erasure impl rho w old after :mixed_tree_runs impl rho w old after ->
 forall p,old=erase_tagged_tree p ->tagged_tree_runs impl rho w p after.
Proof.
 intro Run; induction Run; intros node Eq; destruct node; cbn in Eq; inversion Eq; subst;
 eauto 10 using TR_program,TR_sequence,TR_true,TR_false,TR_local,TR_while_false,TR_while_true,TR_rewrite.
Qed.
Theorem tagged_runs_erasure impl rho w p after :tagged_tree_runs impl rho w p after <->mixed_tree_runs impl rho w(erase_tagged_tree p)after.
Proof. split; [apply tagged_run_erases|intro Run; eapply tagged_run_from_erasure; [exact Run|reflexivity]]. Qed.
Lemma tagged_prefix_erasure impl rho guard initial count reached body :
 body_prefix(fun r w after=>tagged_tree_runs impl r w body after)rho guard initial count reached <->
 body_prefix(fun r w after=>mixed_tree_runs impl r w(erase_tagged_tree body)after)rho guard initial count reached.
Proof.
 split; intro Prefix; induction Prefix; [constructor| |constructor|]; econstructor; try eassumption.
 - apply tagged_run_erases,H1.
 - eapply tagged_run_from_erasure; [exact H1|reflexivity].
Qed.
Theorem tagged_safe_erasure p :forall impl rho w,
 tagged_tree_safe impl rho w p <->mixed_tree_safe impl rho w(erase_tagged_tree p).
Proof.
 induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd]; intros impl rho w; cbn.
 - reflexivity.
 - rewrite(IHa impl rho w); split; intros[Sa Sb]; split; [exact Sa| |exact Sa|].
   + intros middle Run; apply(proj1(IHb impl rho middle)),Sb; eapply tagged_run_from_erasure; [exact Run|reflexivity].
   + intros middle Run; apply(proj2(IHb impl rho middle)),Sb; apply tagged_run_erases,Run.
 - split; intros[v[Eval[Yes No]]]; exists v; split; [exact Eval| |exact Eval|]; split; intro Enabled.
   + apply(proj1(IHa impl rho w)),Yes,Enabled.
   + apply(proj1(IHb impl rho w)),No,Enabled.
   + apply(proj2(IHa impl rho w)),Yes,Enabled.
   + apply(proj2(IHb impl rho w)),No,Enabled.
 - split; intros[Exists All]; split; [exact Exists| |exact Exists|]; intros address entered Decl;
   destruct(All address entered Decl)as[Safe Leave]; split.
   + apply(proj1(IH impl rho entered)),Safe.
   + intros middle Run; apply Leave; eapply tagged_run_from_erasure; [exact Run|reflexivity].
   + apply(proj2(IH impl rho entered)),Safe.
   + intros middle Run; apply Leave; apply tagged_run_erases,Run.
 - split; intros All count reached Prefix.
   + apply tagged_prefix_erasure in Prefix; destruct(All count reached Prefix)as[Eval Safe]; split; [exact Eval|].
     intros v Guard NZ; apply(proj1(IH impl rho reached)); eapply Safe; eassumption.
   + apply tagged_prefix_erasure in Prefix; destruct(All count reached Prefix)as[Eval Safe]; split; [exact Eval|].
     intros v Guard NZ; apply(proj2(IH impl rho reached)); eapply Safe; eassumption.
 - reflexivity.
Qed.
