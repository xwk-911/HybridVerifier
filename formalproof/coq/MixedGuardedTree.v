From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite StructuredProgram MixedAssertions MixedProgram MixedLoopRules.
From HybridQCP Require Import MixedTree MixedGuardedExit.
Import ListNotations.
Set Implicit Arguments.
Fixpoint exec_guarded_tree pred nl cert check wu cu du lu specs code (config:loop_configuration) s p n log (Q:nat->continuation) := match p with
  | MProgram p=>exec_mixed_program pred nl cert check wu cu specs code s p n log Q
  | MSequence a b=>exec_guarded_tree pred nl cert check wu cu du lu specs code config s a n log
      (fun next out ll=>exec_guarded_tree pred nl cert check wu cu du lu specs code config out b next ll Q)
  | MConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_guarded_tree pred nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_guarded_tree pred nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))
  | MLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_guarded_tree pred nl cert check wu cu du lu specs code config entered body next ll
        (fun last out logs=>scope_leave_cps pred check lu code out(capture_scope loc s T n)logs(Q last)))
  | MWhile loc inv g body=>let cfg:=config loc s in
      mixed_guarded_exec_loop pred nl cert check(loop_keep_body cfg)(loop_keep_consume cfg)(loop_keep_body cfg)(loop_modified cfg)(loop_select cfg)loc
        (fun st next ll K=>exec_guarded_tree pred nl cert check wu cu du lu specs code config st body next ll K)s inv g n log Q
  | MRewrite loc lhs rhs select upd=>exec_rewrite pred nl cert check upd code loc s lhs rhs(select s[]n)n log Q end.

Theorem exec_guarded_tree_keeps_log p : forall pred nl cert check wu cu du lu specs code config s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(exec_guarded_tree pred nl cert check wu cu du lu specs code config s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl cert check wu cu du lu specs code config s n log Q Keep v Member; cbn.
  - eapply exec_mixed_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
  - apply guarded_exec_loop_keeps_log; [intros st next ll K KK vc H; apply IH; assumption|exact Keep|exact Member].
  - apply exec_rewrite_keeps_log; assumption.
Qed.
