From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  QuantifiedAssertions QuantifiedSupport Expand ControlExpansion ControlElaboration
  BoundReadExpressions BoundReadExpansion SourceExamples ParameterExamples.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import FreshReadGuards.

(* The inner witness is 3 and the outer pointer is 10. Resolving the
   outer index must not capture it as the inner witness. *)
Definition bound_pointer_test := BBinary Nat.add
  (BRead(BValue(QBound 1))0)(BValue(QBound 0)).
Example nested_pointer_resolves : resolve_bound_expr[Lit 3;Lit 10]bound_pointer_test=
  Some(CBinary Nat.add(CRead(CAtom(EValue(Lit 10)))0)(CAtom(EValue(Lit 3)))).
Proof. reflexivity. Qed.
Example nested_pointer_evaluates :
  bound_evaluates parameter_example_rho[3;10]parameter_entered bound_pointer_test 10.
Proof.
  apply BE_binary with(v:=7)(u:=3).
  - eapply BE_read with(p:=10).
    + constructor; reflexivity.
    + left; left; reflexivity.
    + discriminate.
    + reflexivity.
  - constructor; reflexivity.
Qed.
Definition bound_twice_local := BBinary Nat.add(BRead(BLocal 0 0)0)(BRead(BLocal 0 0)0).
Example bound_reads_share_one_object :
  In(PathExpansion twice_expansion (fresh_guards(h(freeze parameter_example_state))(Lit 10)))
    (expand_bound_control no_solver parameter_example_state[]bound_twice_local 2).
Proof. vm_compute; tauto. Qed.
Example bound_local_retains_parameter_storage :
  expand_bound_control no_solver parameter_example_state[Lit 3](BLocal 0 0)2=
  [PathExpansion(Expansion(Lit 10)2[])[]].
Proof. reflexivity. Qed.

(* A null read in the skipped arm is syntactically well scoped, and is
   never required by the concrete semantics of the selected arm. *)
Definition bound_short_circuit := BIf(BValue(QBound 0))(BRead(BValue(QFree(Lit 0)))0)(BValue(QFree(Lit 5))).
Example bound_skipped_null_evaluates :
  bound_evaluates parameter_example_rho[0]parameter_entered bound_short_circuit 5.
Proof. eapply BE_false; constructor; reflexivity. Qed.
Example bound_out_of_scope_rejected :
  resolve_bound_expr[Lit 3]bound_pointer_test=None /\
  expand_bound_control no_solver parameter_example_state[Lit 3]bound_pointer_test 2=[].
Proof. split; reflexivity. Qed.
Example bound_invalid_keeps_prior_checks log :
  eval_bound Consuming no_solver parameter_example_state[Lit 3]bound_pointer_test 2 log(fun _=>(true,[]))=(false,log).
Proof. reflexivity. Qed.
