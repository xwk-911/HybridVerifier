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
From HybridQCP Require Import RecursiveFunctionReturns.
From HybridQCP Require Import RecursiveEntrySafety ProgramContractReady CPSProgramContractReady CPSProgramSourceReady.
Fixpoint tree_contract_ready (call_pre:nat->list nat->world->Prop)(impl:function_semantics) rho w p : Prop := match p with
  | TProgram p=>program_contract_ready call_pre impl rho w p
  | TSequence a b=>tree_contract_ready call_pre impl rho w a /\forall middle,tagged_tree_runs impl  rho w a middle ->tree_contract_ready call_pre impl rho middle b
  | TConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->tree_contract_ready call_pre impl rho w a) /\(v=0 ->tree_contract_ready call_pre impl rho w b)
  | TLocal loc x T body=>(exists address entered,concrete_declare w x T address entered) /\
      forall address entered,concrete_declare w x T address entered ->tree_contract_ready call_pre impl rho entered body /\
        forall middle,tagged_tree_runs impl  rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after
  | TWhile _ _ g body=>forall count reached,
      body_prefix(fun rho w after=>tagged_tree_runs impl  rho w body after)rho g w count reached ->
      (exists v,cevaluates rho reached g v) /\forall v,cevaluates rho reached g v ->v<>0 ->tree_contract_ready call_pre impl rho reached body
  | TRewrite _ _ _ _ _=>True end.

Lemma tree_contract_ready_agree p : forall specs call_pre impl rho rho' w,
  agree_on(tagged_tree_vars specs p)rho rho' ->tree_contract_ready call_pre impl rho w p ->tree_contract_ready call_pre impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros specs call_pre impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply program_contract_ready_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa specs call_pre impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb specs call_pre impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa specs call_pre impl rho rho' w)|apply(IHb specs call_pre impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
  - intros count reached Prefix.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(tagged_tree_vars specs body)rho rho')as Ab by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(body_prefix(fun r w after=>tagged_tree_runs impl  r w body after)rho g w count reached)as P0.
    { eapply body_prefix_agree; [|intros z Member; symmetry; apply Ag,Member|exact Prefix].
      intros before after Run; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|intros z Member; symmetry; apply Ab,Member]. }
    destruct(Safe count reached P0)as[[v Eval]Enabled]; split.
    + exists v; eapply cevaluates_agree; eassumption.
    + intros u Eval1 NZ; apply(IH specs call_pre impl rho rho' reached Ab),Enabled with(v:=u); [|exact NZ].
      eapply cevaluates_agree; [intros z Member; symmetry; apply Ag,Member|exact Eval1].
  - exact I.
Qed.
Lemma body_prefix_fixed_map runs runs' rho guard initial count reached :
 (forall before after,runs rho before after ->runs' rho before after) ->
 body_prefix runs rho guard initial count reached ->body_prefix runs' rho guard initial count reached.
Proof. intros Map Prefix; induction Prefix; [constructor|]. econstructor; eauto. Qed.
Theorem tree_contract_recursive_ready pre rho functions p :forall w,
 tree_contract_ready pre(recursive_function_returns rho functions)rho w p <->recursive_tree_ready pre rho functions w p.
Proof.
 induction p; intro w; cbn.
 - apply program_contract_recursive_ready.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
 - setoid_rewrite IHp; reflexivity.
 - setoid_rewrite IHp; split; intros Ready count reached Prefix; apply(Ready count reached);
   eapply body_prefix_fixed_map; [intros before after Run; exact Run|exact Prefix|intros before after Run; exact Run|exact Prefix].
 - reflexivity.
Qed.
Definition tree_contract_source_ready pred nl specs call_pre impl body rho w :=
 tree_contract_ready call_pre impl rho w body /\tagged_tree_calls_ready pred nl specs impl  rho w body.
Lemma tree_contract_source_ready_agrees pred nl specs call_pre impl body :
 body_agrees(tagged_tree_vars specs body)(tree_contract_source_ready pred nl specs call_pre impl body)
 (fun rho w after=>tagged_tree_runs impl  rho w body after).
Proof.
 split.
 - intros rho rho' w Agree[Safe Ready]; split.
   + eapply tree_contract_ready_agree; eassumption.
   + eapply tagged_tree_calls_ready_agree; eassumption.
 - intros rho rho' w after Agree Run; eapply tagged_tree_runs_agree; eassumption.
Qed.
Theorem partitioned_program_contract_ready_body fuel canonical table nl impl cert check wu cu specs code p demand checker call_pre :
 partitioned_ready_interfaces canonical table call_pre nl cert check wu cu specs impl demand checker ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q)
 (tagged_tree_vars specs(TProgram p))
 (tree_contract_source_ready(recursive_read_predicates canonical table nl)nl specs call_pre impl(TProgram p))
 (fun rho w after=>tagged_tree_runs impl  rho w(TProgram p)after).
Proof.
 intros Interfaces s w rho n log Q final Model Wf Bound Bp Fin Keep Run Valid.
 destruct(@exec_partitioned_program_ready_sound fuel canonical table call_pre p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bound Bp Keep Run Valid)as[Safe All].
 split.
 - split; [exact Safe|].
   exact(@exec_partitioned_contract_calls_ready fuel canonical table call_pre p nl impl cert check wu cu specs code s w rho n log Q final demand checker
   Interfaces Model Wf Bound Bp Keep Run Valid).
 - intros after Actual; inversion Actual; subst; apply All; assumption.
Qed.
