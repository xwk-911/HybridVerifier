From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval ProgramExec TaggedSourceTree SourceFunctionDispatch.
Import ListNotations.
Set Implicit Arguments.
Definition declared_callable(functions:nat->option source_function_code)fn arity :=
 exists f,functions fn=Some f /\arity=length(function_formals f).
Fixpoint program_calls_declared callable p :Prop :=match p with
 |PSkip|PAssign _ _ _ _=>True
 |PCall _ fn args _ _=>callable fn(length args)
 |PSeq a b|PIf _ a b=>program_calls_declared callable a /\program_calls_declared callable b end.
Fixpoint tree_calls_declared callable p :Prop :=match p with
 |TProgram p=>program_calls_declared callable p
 |TSequence a b|TConditional _ a b=>tree_calls_declared callable a /\tree_calls_declared callable b
 |TLocal _ _ _ body|TWhile _ _ _ body=>tree_calls_declared callable body
 |TRewrite _ _ _ _ _=>True end.
Fixpoint check_program_call_arguments functions p :bool :=match p with
 |PSkip|PAssign _ _ _ _=>true
 |PCall _ fn args _ _=>match functions fn with Some f=>Nat.eqb(length args)(length(function_formals f))|None=>false end
 |PSeq a b|PIf _ a b=>check_program_call_arguments functions a&&check_program_call_arguments functions b end.
Fixpoint check_tree_call_arguments functions p :bool :=match p with
 |TProgram p=>check_program_call_arguments functions p
 |TSequence a b|TConditional _ a b=>check_tree_call_arguments functions a&&check_tree_call_arguments functions b
 |TLocal _ _ _ body|TWhile _ _ _ body=>check_tree_call_arguments functions body
 |TRewrite _ _ _ _ _=>true end.
Theorem check_program_call_arguments_iff functions p :
 check_program_call_arguments functions p=true <->program_calls_declared(declared_callable functions)p.
Proof.
 induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|g a IHa b IHb]; cbn; try tauto.
 - unfold declared_callable; destruct(functions fn)as[f|]eqn:Found; cbn.
   + rewrite Nat.eqb_eq; split; [intro Equal; exists f; auto|intros[f'[Same Equal]]; assert(f'=f)by congruence; subst f'; exact Equal].
   + split; [discriminate|intros[f[Same Equal]]; congruence].
 - rewrite andb_true_iff,IHa,IHb; tauto.
 - rewrite andb_true_iff,IHa,IHb; tauto.
Qed.
Theorem check_tree_call_arguments_iff functions p :
 check_tree_call_arguments functions p=true <->tree_calls_declared(declared_callable functions)p.
Proof.
 induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd]; cbn.
 - apply check_program_call_arguments_iff.
 - rewrite andb_true_iff,IHa,IHb; tauto.
 - rewrite andb_true_iff,IHa,IHb; tauto.
 - exact IH.
 - exact IH.
 - tauto.
Qed.
