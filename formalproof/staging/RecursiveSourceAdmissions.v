From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ReadSourceAssertions NLFootprintSupport
 ParameterInitialization DeclarationCPS TemplateCall SourceFunctionDispatch RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineCompleteness
 CallPrefixSafety CallParameterBinding FiniteExecution CheckedScopedRecursiveSoundness.
From HybridQCPWork Require Import DeclaredCallArguments ObservedAdmissionContext.
Import ListNotations.
Set Implicit Arguments.
Definition recursive_source_admission pred nl demand ambient functions origins fn values before :=
 finite_world before /\exists f,functions fn=Some f /\length values=length(function_formals f) /\exists logical,
 subperm logical(wperm before) /\read_source_meaning pred(supported_nl nl demand(wperm before))ambient values before(checked_recursive_pre functions origins fn)logical.
Lemma recursive_source_admission_context pred nl demand ambient functions origins vars :
 observed_admission_context pred nl demand(declared_callable functions)
 (recursive_source_admission pred nl demand ambient functions origins)(checked_recursive_pre functions origins)(checked_recursive_post functions origins)ambient vars.
Proof.
 intros fn arity[f[Found Arity]]Vars values before logical Count Fin Sub Pre.
 split; [exact Fin|]. exists f; split; [exact Found|]. split; [congruence|]. exists logical; auto.
Qed.
Lemma recursive_source_admission_parameters pred nl demand ambient functions origins fn values before :
 recursive_source_admission pred nl demand ambient functions origins fn values before ->exists f bs,
 functions fn=Some f /\bind_call_parameters(function_formals f)values=Some bs /\exists entry addresses,parameters_run ambient before bs entry addresses.
Proof.
 intros[Fin[f[Found[Count Rest]]]].
 assert(exists bs,bind_call_parameters(function_formals f)values=Some bs)as[bs Bind]by(apply bind_call_parameters_exists; symmetry; exact Count).
 exists f,bs; split; [exact Found|]. split; [exact Bind|]. apply parameters_progress,Fin.
Qed.
Lemma recursive_returns_preserve_finiteness ambient functions :functions_preserve_finiteness(recursive_function_returns ambient functions).
Proof.
 intros fn values before value after Fin Actual; eapply recursive_machine_returns_finite; [exact Fin|].
 apply recursive_machine_returns_complete,Actual.
Qed.
