From HybridQCP Require Import CheckedSupportedProgram.
From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite StructuredProgram MixedAssertions MixedProgram MixedLoopRules.
From HybridQCP Require Import PartitionedSourceProgram TaggedSourceLoopOutcome ReadSourceAssertions.
From HybridQCP Require Import RecursiveReadPredicates ReadPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceTree NLFootprintSupport.
From HybridQCP Require Import SupportedProgramExec.
From HybridQCP Require Import CheckedSupportedProgram.
Section SupportedTree.
Variable demand:nl_demand.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Fixpoint exec_checked_supported_tree nl cert check wu cu du lu specs code (config:tagged_loop_configuration) s p n log (Q:nat->continuation) := match p with
  | TProgram p=>exec_checked_supported_program demand fuel canonical table nl cert check wu cu specs code s p n log Q
  | TSequence a b=>exec_checked_supported_tree nl cert check wu cu du lu specs code config s a n log
      (fun next out ll=>exec_checked_supported_tree nl cert check wu cu du lu specs code config out b next ll Q)
  | TConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_checked_supported_tree nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_checked_supported_tree nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))
  | TLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_checked_supported_tree nl cert check wu cu du lu specs code config entered body next ll
        (fun last out logs=>scope_leave_cps (recursive_read_predicates canonical table nl) check lu code out(capture_scope loc s T n)logs(Q last)))
  | TWhile loc inv g body=>let cfg:=config loc s in
      exec_tagged_loop_with fuel canonical check table nl cert(tagged_keep_body cfg)(tagged_keep_consume cfg)(tagged_modified cfg)(tagged_private cfg)loc
        (fun st next ll K=>exec_checked_supported_tree nl cert check wu cu du lu specs code config st body next ll K)s inv g n log Q
  | TRewrite loc lhs rhs select upd=>exec_rewrite (recursive_read_predicates canonical table nl) nl cert check upd code loc s lhs rhs(select s[]n)n log Q end.
Theorem exec_checked_supported_tree_keeps_log p : forall nl cert check wu cu du lu specs code config s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(exec_checked_supported_tree nl cert check wu cu du lu specs code config s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros nl cert check wu cu du lu specs code config s n log Q Keep v Member; cbn.
  - eapply exec_checked_supported_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
  - apply exec_tagged_loop_with_keeps; [intros st next ll K KK vc H; apply IH; assumption|exact Keep|exact Member].
  - apply exec_rewrite_keeps_log; assumption.
Qed.

End SupportedTree.
