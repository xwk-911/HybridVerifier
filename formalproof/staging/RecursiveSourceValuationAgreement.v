From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 CallPrefixSafety ProductionBinders QuantifiedAssertions QuantifiedSupport TemplateCall ProgramExec SourceExec BorrowedProgram BorrowedSourceProgramSound BorrowedTree TaggedSourceTree
 InitializedReturningEntry ParameterCleanupEntry FunctionReturnCleanup FunctionReturnAgreement ParameterInitialization ParameterCleanupCPS ParameterInitializationSlots
 CallParameterBinding SourceFunctionDispatch RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness RecursiveSourceMachineCompleteness.
Import ListNotations.
Set Implicit Arguments.
Lemma literal_parameter_execution_agree formals values bs rho rho' before entry addresses :
 bind_call_parameters formals values=Some bs ->parameters_run rho before bs entry addresses ->parameters_run rho' before bs entry addresses.
Proof.
 intros Bind Params; eapply parameters_run_agree; [|exact Params].
 rewrite(@bind_call_parameters_variables formals values bs Bind); intros x H; contradiction.
Qed.
Lemma literal_return_cleanup_agree rho rho' before expression slots saved value after :
 agree_on(cexpr_vars expression)rho rho' ->
 return_cleanup_executes rho before expression(literal_cleanup_slots slots)saved value after ->
 return_cleanup_executes rho' before expression(literal_cleanup_slots slots)saved value after.
Proof.
 intros Agree Actual; eapply return_cleanup_agree; [|exact Actual].
 assert(forall ss,cleanup_slot_vars(literal_cleanup_slots ss)=[])as NoVariables.
 { intros ss; induction ss as[|[a T]ss IH]; cbn; auto. }
 rewrite NoVariables,app_nil_r; exact Agree.
Qed.
(* All source terms remain available. Only interpretations of the actual free
   source symbols must agree; fresh proof-only symbols may change arbitrarily. *)
Theorem recursive_returns_source_agree pre post rho rho' functions :
 (forall fn f,functions fn=Some f ->agree_on(borrowed_tree_vars pre post(function_body f)++cexpr_vars(function_return f))rho rho') ->
 forall fn values before value after,recursive_function_returns rho functions fn values before value after ->
 recursive_function_returns rho' functions fn values before value after.
Proof.
 intro SourceAgree; apply recursive_function_returns_least.
 intros fn values before value after f bs entry addresses middle Found Bind Params Body Return.
 pose proof(SourceAgree fn f Found)as Agree; apply agree_app in Agree as[BodyAgree ReturnAgree].
 eapply Recursive_function_return; [exact Found|exact Bind| | |].
 - eapply literal_parameter_execution_agree; eassumption.
 - eapply(@borrowed_tree_runs_agree pre post); [exact Body|exact BodyAgree].
 - eapply literal_return_cleanup_agree; eassumption.
Qed.
Theorem recursive_machine_returns_source_agree pre post rho rho' functions :
 (forall fn f,functions fn=Some f ->agree_on(borrowed_tree_vars pre post(function_body f)++cexpr_vars(function_return f))rho rho') ->
 forall fn values before value after,machine_returns(recursive_source_machine rho functions)fn values before value after ->
 machine_returns(recursive_source_machine rho' functions)fn values before value after.
Proof.
 intros Agree fn values before value after Actual; apply recursive_machine_returns_complete.
 eapply recursive_returns_source_agree; [exact Agree|apply recursive_machine_returns_sound,Actual].
Qed.
Theorem recursive_returns_fresh_extension pre post origin rho rho' functions :
 (forall fn f,functions fn=Some f ->below origin(borrowed_tree_vars pre post(function_body f)) /\below origin(cexpr_vars(function_return f))) ->
 agrees_below origin rho rho' ->forall fn values before value after,
 recursive_function_returns rho functions fn values before value after ->recursive_function_returns rho' functions fn values before value after.
Proof.
 intros Bounds Agree; apply(@recursive_returns_source_agree pre post rho rho' functions).
 intros fn f Found; destruct(Bounds fn f Found)as[B E]; apply(@bounded_agreement origin _ rho rho'); [apply below_app; auto|exact Agree].
Qed.
