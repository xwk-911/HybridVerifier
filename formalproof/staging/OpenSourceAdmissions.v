From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ReadSourceAssertions NLFootprintSupport
 ParameterInitialization DeclarationCPS TemplateCall SourceFunctionDispatch CallPrefixSafety CallParameterBinding FiniteExecution
 ObservedAdmissionContext DeclaredCallArguments.
From HybridQCPWork Require Import OpenProcedureSignatures.
Import ListNotations.
Set Implicit Arguments.
Definition open_source_admission pred nl demand ambient functions externals origins fn values before :=
 finite_world before /\exists signature,open_procedure_signature functions externals fn=Some signature /\
 length values=length(signature_formals signature) /\exists logical,
 subperm logical(wperm before) /\read_source_meaning pred(supported_nl nl demand(wperm before))ambient values before(open_source_pre functions externals origins fn)logical.
Lemma open_source_admission_context pred nl demand ambient functions externals origins vars :
 observed_admission_context pred nl demand(open_declared_callable functions externals)
 (open_source_admission pred nl demand ambient functions externals origins)(open_source_pre functions externals origins)(open_source_post functions externals origins)ambient vars.
Proof.
 intros fn arity[signature[Found Arity]]Vars values before logical Count Fin Sub Pre.
 split; [exact Fin|]. exists signature; split; [exact Found|]. split; [congruence|]. exists logical; auto.
Qed.
Lemma open_source_admission_internal pred nl demand ambient functions externals origins fn values before f :
 functions fn=Some f ->open_source_admission pred nl demand ambient functions externals origins fn values before ->
 length values=length(function_formals f) /\exists bs,bind_call_parameters(function_formals f)values=Some bs /\
 exists entry addresses,parameters_run ambient before bs entry addresses.
Proof.
 intros Found[Fin[signature[Signature[Count Pre]]]].
 unfold open_procedure_signature in Signature; rewrite Found in Signature; inversion Signature; subst signature.
 change(length values=length(function_formals f))in Count; split; [exact Count|].
 assert(exists bs,bind_call_parameters(function_formals f)values=Some bs)as[bs Bind]by(apply bind_call_parameters_exists; symmetry; exact Count).
 exists bs; split; [exact Bind|]. apply parameters_progress,Fin.
Qed.
