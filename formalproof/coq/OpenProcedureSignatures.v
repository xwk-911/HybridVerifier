From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval ProgramExec TaggedSourceTree SourceFunctionDispatch.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import DeclaredCallArguments.
From HybridQCP Require Import ReadSourceAssertions ParameterContractAbstraction CanonicalParameterEntry CheckedScopedRecursiveSoundness.
Record source_procedure_signature := SourceProcedureSignature {
 signature_formals:list(nat*nat);
 signature_require:read_formula;
 signature_ensure:read_formula
}.
Definition code_signature f :=SourceProcedureSignature(function_formals f)(function_require f)(function_ensure f).
Definition open_procedure_signature functions(externals:nat->option source_procedure_signature)fn :=match functions fn with
 |Some f=>Some(code_signature f)|None=>externals fn end.
Definition external_declared(externals:nat->option source_procedure_signature)fn :=exists signature,externals fn=Some signature.
Definition open_declared_callable functions externals fn arity :=exists signature,
 open_procedure_signature functions externals fn=Some signature /\arity=length(signature_formals signature).
Definition signature_pre origin signature :=abstract_parameter_contract(canonical_call_parameters(signature_formals signature)origin)0(signature_require signature).
Definition signature_post origin signature :=abstract_parameter_contract(canonical_call_parameters(signature_formals signature)origin)1(signature_ensure signature).
Definition open_source_pre functions externals(origins:nat->nat)fn :=match open_procedure_signature functions externals fn with
 |Some signature=>signature_pre(origins fn)signature|None=>ReadAtom(ReadPure(fun _=>False))[] end.
Definition open_source_post functions externals(origins:nat->nat)fn :=match open_procedure_signature functions externals fn with
 |Some signature=>signature_post(origins fn)signature|None=>ReadAtom ReadEmp[] end.
Lemma open_source_pre_internal functions externals origins fn f :functions fn=Some f ->
 open_source_pre functions externals origins fn=checked_function_pre(origins fn)f.
Proof. intro Found; unfold open_source_pre,open_procedure_signature; rewrite Found; reflexivity. Qed.
Lemma open_source_post_internal functions externals origins fn f :functions fn=Some f ->
 open_source_post functions externals origins fn=checked_function_post(origins fn)f.
Proof. intro Found; unfold open_source_post,open_procedure_signature; rewrite Found; reflexivity. Qed.
Fixpoint check_open_program_call_arguments functions externals p :bool :=match p with
 |PSkip|PAssign _ _ _ _=>true
 |PCall _ fn args _ _=>match open_procedure_signature functions externals fn with Some f=>Nat.eqb(length args)(length(signature_formals f))|None=>false end
 |PSeq a b|PIf _ a b=>check_open_program_call_arguments functions externals a&&check_open_program_call_arguments functions externals b end.
Fixpoint check_open_tree_call_arguments functions externals p :bool :=match p with
 |TProgram p=>check_open_program_call_arguments functions externals p
 |TSequence a b|TConditional _ a b=>check_open_tree_call_arguments functions externals a&&check_open_tree_call_arguments functions externals b
 |TLocal _ _ _ body|TWhile _ _ _ body=>check_open_tree_call_arguments functions externals body
 |TRewrite _ _ _ _ _=>true end.
Theorem check_open_program_call_arguments_iff functions externals p :
 check_open_program_call_arguments functions externals p=true <->program_calls_declared(open_declared_callable functions externals)p.
Proof.
 induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|g a IHa b IHb]; cbn; try tauto.
 - unfold open_declared_callable; destruct(open_procedure_signature functions externals fn)as[f|]eqn:Found; cbn.
   + rewrite Nat.eqb_eq; split; [intro Equal; exists f; auto|intros[f'[Same Equal]]; assert(f'=f)by congruence; subst f'; exact Equal].
   + split; [discriminate|intros[f[Same Equal]]; congruence].
 - rewrite andb_true_iff,IHa,IHb; tauto.
 - rewrite andb_true_iff,IHa,IHb; tauto.
Qed.
Theorem check_open_tree_call_arguments_iff functions externals p :
 check_open_tree_call_arguments functions externals p=true <->tree_calls_declared(open_declared_callable functions externals)p.
Proof.
 induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd]; cbn.
 - apply check_open_program_call_arguments_iff.
 - rewrite andb_true_iff,IHa,IHb; tauto.
 - rewrite andb_true_iff,IHa,IHb; tauto.
 - exact IH.
 - exact IH.
 - tauto.
Qed.
