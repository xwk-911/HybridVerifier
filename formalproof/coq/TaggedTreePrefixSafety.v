From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval
 TemplateCall ProgramExec DeclarationCPS ScopeExitCPS RecursiveLoopPrefixes TaggedSourceTree.
From HybridQCP Require Import CallPrefixSafety PartitionedSourcePrefixProgram.
Import ListNotations.
Set Implicit Arguments.
Fixpoint tagged_tree_prefix_safe impl rho w p : Prop := match p with
  | TProgram p=>program_prefix_safe impl rho w p
  | TSequence a b=>tagged_tree_prefix_safe impl rho w a /\forall middle,tagged_tree_runs(machine_returns impl) rho w a middle ->tagged_tree_prefix_safe impl rho middle b
  | TConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->tagged_tree_prefix_safe impl rho w a) /\(v=0 ->tagged_tree_prefix_safe impl rho w b)
  | TLocal loc x T body=>(exists address entered,concrete_declare w x T address entered) /\
      forall address entered,concrete_declare w x T address entered ->tagged_tree_prefix_safe impl rho entered body /\
        forall middle,tagged_tree_runs(machine_returns impl) rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after
  | TWhile _ _ g body=>forall count reached,
      body_prefix(fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after)rho g w count reached ->
      (exists v,cevaluates rho reached g v) /\forall v,cevaluates rho reached g v ->v<>0 ->tagged_tree_prefix_safe impl rho reached body
  | TRewrite _ _ _ _ _=>True end.

Lemma tree_body_prefix_compose runs rho guard initial n middle :body_prefix runs rho guard initial n middle ->
 forall m after,body_prefix runs rho guard middle m after ->body_prefix runs rho guard initial(n+m)after.
Proof.
 intros First m after Second; induction Second; [rewrite Nat.add_0_r; exact First|].
 rewrite Nat.add_succ_r; econstructor; eassumption.
Qed.
Lemma tagged_tree_prefix_safe_loop_tail M rho before loc inv guard body value middle :
 tagged_tree_prefix_safe M rho before(TWhile loc inv guard body) ->cevaluates rho before guard value ->value<>0 ->
 tagged_tree_runs(machine_returns M)rho before body middle ->
 tagged_tree_prefix_safe M rho middle(TWhile loc inv guard body).
Proof.
 intros Safe Eval Nonzero Run count after Prefix.
 apply(Safe(1+count)after).
 eapply tree_body_prefix_compose; [|exact Prefix].
 econstructor; [constructor|exact Eval|exact Nonzero|exact Run].
Qed.
