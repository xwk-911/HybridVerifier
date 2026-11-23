From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState MemoryFrame AssignmentCPS TemplateCall ProgramExec DeclarationCPS.
Set Implicit Arguments.
Definition functions_preserve_finiteness (impl : function_semantics) :=
  forall fn args before result after,finite_world before ->impl fn args before result after ->finite_world after.
Lemma write_preserves_finiteness before a T v after : concrete_write before a T v after ->finite_world before ->finite_world after.
Proof.
  intros Actual[b Bound]; inversion Actual; subst; exists(S(Nat.max b a)); intros z Big.
  destruct(Bound z ltac:(lia))as[Mem Own]; split; [|exact Own].
  cbn; unfold write; destruct(Nat.eq_dec z a); [exfalso; lia|exact Mem].
Qed.
Theorem program_preserves_finiteness impl rho before p after :
  functions_preserve_finiteness impl ->program_runs impl rho before p after ->finite_world before ->finite_world after.
Proof.
  intros Calls Actual; induction Actual; intro Fin; try assumption; try(eauto; fail).
  - destruct H as[a[v[A[E Write]]]]; eapply write_preserves_finiteness; eauto.
  - eapply write_preserves_finiteness; [exact H2|]. eapply Calls; eauto.
Qed.
