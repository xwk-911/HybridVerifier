From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite StructuredProgram MixedAssertions MixedProgram MixedLoopRules.
From HybridQCP Require Import PartitionedSourceProgram TaggedSourceLoopOutcome ReadSourceAssertions.
From HybridQCP Require Import RecursiveReadPredicates ReadPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeEffects CallPrefixSafety TaggedTreePrefixSafety PartitionedSourcePrefixProgram.
From HybridQCP Require Import PartitionedSourcePrefixReady.
Lemma tagged_tree_prefix_safe_agree p : forall specs impl rho rho' w,
  agree_on(tagged_tree_vars specs p)rho rho' ->tagged_tree_prefix_safe impl rho w p ->tagged_tree_prefix_safe impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros specs impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply partitioned_prefix_safe_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa specs impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb specs impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@tagged_tree_runs_agree specs(machine_returns impl)rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa specs impl rho rho' w)|apply(IHb specs impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@tagged_tree_runs_agree specs(machine_returns impl)rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
  - intros count reached Prefix.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(tagged_tree_vars specs body)rho rho')as Ab by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(body_prefix(fun r w after=>tagged_tree_runs(machine_returns impl) r w body after)rho g w count reached)as P0.
    { eapply body_prefix_agree; [|intros z Member; symmetry; apply Ag,Member|exact Prefix].
      intros before after Run; eapply(@tagged_tree_runs_agree specs(machine_returns impl)rho' rho); [exact Run|intros z Member; symmetry; apply Ab,Member]. }
    destruct(Safe count reached P0)as[[v Eval]Enabled]; split.
    + exists v; eapply cevaluates_agree; eassumption.
    + intros u Eval1 NZ; apply(IH specs impl rho rho' reached Ab),Enabled with(v:=u); [|exact NZ].
      eapply cevaluates_agree; [intros z Member; symmetry; apply Ag,Member|exact Eval1].
  - exact I.
Qed.
Definition tagged_tree_prefix_ready_safe pred nl specs impl body rho w :=
 tagged_tree_prefix_safe impl rho w body /\tagged_tree_calls_ready pred nl specs(machine_returns impl) rho w body.
Lemma tagged_tree_prefix_ready_safe_agrees pred nl specs impl body :
 body_agrees(tagged_tree_vars specs body)(tagged_tree_prefix_ready_safe pred nl specs impl body)
 (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after).
Proof.
 split.
 - intros rho rho' w Agree[Safe Ready]; split.
   + eapply tagged_tree_prefix_safe_agree; eassumption.
   + eapply tagged_tree_calls_ready_agree; eassumption.
 - intros rho rho' w after Agree Run; eapply tagged_tree_runs_agree; eassumption.
Qed.
Theorem partitioned_program_prefix_ready_body fuel canonical table nl impl cert check wu cu specs code p demand checker :
 partitioned_prefix_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q)
 (tagged_tree_vars specs(TProgram p))
 (tagged_tree_prefix_ready_safe(recursive_read_predicates canonical table nl)nl specs impl(TProgram p))
 (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w(TProgram p)after).
Proof.
 intros Interfaces s w rho n log Q final Model Wf Bound Bp Fin Keep Run Valid.
 destruct(@exec_partitioned_program_prefix_sound fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bound Bp Keep Run Valid)as[Safe All].
 split.
 - split; [exact Safe|].
   exact(@exec_partitioned_prefix_calls_ready fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
   Interfaces Model Wf Bound Bp Keep Run Valid).
 - intros after Actual; inversion Actual; subst; apply All; assumption.
Qed.
