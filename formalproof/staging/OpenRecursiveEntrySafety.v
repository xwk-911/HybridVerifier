From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
From HybridQCP Require Import LoopBackedge WellFormedCPS PartitionedSourceProgram.

From HybridQCP Require Import LoopBodyInterface DeclarationCPS RecursiveLoopPrefixes.
From HybridQCP Require Import TaggedSourceLoopGuard.
From HybridQCP Require Import FiniteExecution.
From HybridQCP Require Import TaggedSourceLoopBody.
From HybridQCP Require Import TaggedSourceLoopPrefixes LoopControl Havoc.
From HybridQCP Require Import TaggedSourceLoopEntry.
From HybridQCP Require Import HavocExit.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceLoopExit.
From HybridQCP Require Import SourceCall TaggedSourceLoopOutcome DeclarationCPS ScopeExitCPS LexicalStack FreshCall FiniteExecution ResourceRewrite PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTree TaggedSourceLoopFrameOutcome.
Import ListNotations.
Unset Implicit Arguments.
From HybridQCP Require Import TaggedSourceTreeSoundness TaggedSourceTreeEffects PartitionedSourcePreconditions.
From HybridQCP Require Import TaggedSourceTreeReadiness TaggedSourceSyntaxResources.
From HybridQCP Require Import TaggedSourceSyntaxSoundness.
From HybridQCP Require Import TaggedSourceEntryResources.
From HybridQCP Require Import CallPrefixSafety TaggedTreePrefixSafety PartitionedSourcePrefixProgram.
From HybridQCP Require Import PartitionedSourcePrefixReady TaggedSourcePrefixAgreement TaggedSourcePartialTreeInterface.
From HybridQCP Require Import TaggedSourcePartialTreeSoundness FunctionReturnCleanup FunctionReturnSourcePost ParameterCleanup ParameterCleanupCPS.
From HybridQCP Require Import FunctionReturnAgreement.
From HybridQCP Require Import TaggedSourceWellFormed.
From HybridQCP Require Import TaggedReturningBody TaggedReturningMachine CallMachineReturnBind.
From HybridQCP Require Import ParameterInitialization ParameterVerify ParameterCleanupEntry.
From HybridQCP Require Import TaggedReturningEntry ParameterInitializationSlots.
From HybridQCP Require Import InitializedReturningEntry SourceEntryWorldTransfer ParameterSourcePrecondition.
From HybridQCP Require Import ParameterContractAbstraction.
From HybridQCP Require Import ParameterContractTyping AbstractedParameterReturning.
From HybridQCP Require Import CallMachineEntryBind CheckedParameterFunction.
From HybridQCP Require Import CallParameterBinding ParameterReturningMachine.
From HybridQCP Require Import ActualParameterCall.
From HybridQCP Require Import TaggedTreePrefixMachine.
From HybridQCP Require Import SourceFunctionDispatch.
From HybridQCP Require Import RecursiveFunctionReturns.
From HybridQCP Require Import RecursiveSourceMachine.
From HybridQCP Require Import RecursiveSourceMachineSoundness.
From HybridQCP Require Import RecursiveSourceMachineCompleteness.
From HybridQCP Require Import LoopPrefixes.
From HybridQCP Require Import ProgramContractReady TreeContractReady.
From HybridQCPWork Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineCompleteness.
Fixpoint open_recursive_program_ready (pre:nat->list nat->world->Prop) rho functions external_names E w p :Prop :=match p with
 |PSkip=>True
 |PAssign _ lhs rhs T=>exists after,assignment_executes rho w lhs rhs T after
 |PCall _ fn es x T=>exists values address,arguments_evaluate rho w es values /\wenv w x=Some address /\pre fn values w /\
   forall value middle,open_recursive_returns rho functions external_names E fn values w value middle ->exists after,concrete_write middle address T value after
 |PSeq a b=>open_recursive_program_ready pre rho functions external_names E w a /\forall middle,program_runs(open_recursive_returns rho functions external_names E)rho w a middle ->open_recursive_program_ready pre rho functions external_names E middle b
 |PIf g a b=>exists v,cevaluates rho w g v /\(v<>0 ->open_recursive_program_ready pre rho functions external_names E w a) /\(v=0 ->open_recursive_program_ready pre rho functions external_names E w b)end.
Fixpoint open_recursive_tree_ready pre rho functions external_names E w p :Prop :=match p with
 |TProgram p=>open_recursive_program_ready pre rho functions external_names E w p
 |TSequence a b=>open_recursive_tree_ready pre rho functions external_names E w a /\forall middle,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho w a middle ->open_recursive_tree_ready pre rho functions external_names E middle b
 |TConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->open_recursive_tree_ready pre rho functions external_names E w a) /\(v=0 ->open_recursive_tree_ready pre rho functions external_names E w b)
 |TLocal _ x T body=>(exists address entered,concrete_declare w x T address entered) /\
   forall address entered,concrete_declare w x T address entered ->open_recursive_tree_ready pre rho functions external_names E entered body /\
    forall middle,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after
 |TWhile _ _ g body=>forall count reached,
   body_prefix(fun rho w after=>tagged_tree_runs(open_recursive_returns rho functions external_names E)rho w body after)rho g w count reached ->
   (exists v,cevaluates rho reached g v) /\forall v,cevaluates rho reached g v ->v<>0 ->open_recursive_tree_ready pre rho functions external_names E reached body
 |TRewrite _ _ _ _ _=>True end.
Definition open_recursive_entry_certificate pre rho functions external_names E :=forall fn args before,pre fn args before ->
 match functions fn with
 |Some f=>exists bs,bind_call_parameters(function_formals f)args=Some bs /\
 (exists entry addresses,parameters_run rho before bs entry addresses) /\
 forall entry addresses,parameters_run rho before bs entry addresses ->
 open_recursive_tree_ready pre rho functions external_names E entry(function_body f) /\
 forall middle,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho entry(function_body f)middle ->
 exists value after,return_cleanup_executes rho middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after
 |None=>external_names fn /\machine_call_safe E fn args before end.
Lemma open_recursive_ready_loop_tail pre rho functions external_names E before loc inv guard body value middle :
 open_recursive_tree_ready pre rho functions external_names E before(TWhile loc inv guard body) ->cevaluates rho before guard value ->value<>0 ->
 tagged_tree_runs(open_recursive_returns rho functions external_names E)rho before body middle ->open_recursive_tree_ready pre rho functions external_names E middle(TWhile loc inv guard body).
Proof.
 intros Safe Eval Nonzero Run count after Prefix; apply(Safe(1+count)after).
 eapply tree_body_prefix_compose; [|exact Prefix]. econstructor; [constructor|exact Eval|exact Nonzero|exact Run].
Qed.
Fixpoint open_recursive_stack_safe pre rho functions external_names E stack control :Prop :=match stack with
 |[]=>match control with RC_value _ _=>True|_=>False end
 |frame::rest=>match frame,control with
  |RF_tree_next p,RC_tree_done w=>open_recursive_tree_ready pre rho functions external_names E w p /\forall after,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho w p after ->open_recursive_stack_safe pre rho functions external_names E rest(RC_tree_done after)
  |RF_program_next p,RC_program_done w=>open_recursive_program_ready pre rho functions external_names E w p /\forall after,program_runs(open_recursive_returns rho functions external_names E)rho w p after ->open_recursive_stack_safe pre rho functions external_names E rest(RC_program_done after)
  |RF_program_tree,RC_program_done w=>open_recursive_stack_safe pre rho functions external_names E rest(RC_tree_done w)
  |RF_local_leave a T saved,RC_tree_done w=>(exists after,concrete_leave w a T saved after) /\forall after,concrete_leave w a T saved after ->open_recursive_stack_safe pre rho functions external_names E rest(RC_tree_done after)
  |RF_function_return expression slots saved,RC_tree_done w=>(exists value after,return_cleanup_executes rho w expression(literal_cleanup_slots slots)saved value after) /\forall value after,return_cleanup_executes rho w expression(literal_cleanup_slots slots)saved value after ->open_recursive_stack_safe pre rho functions external_names E rest(RC_value value after)
  |RF_call_write a T,RC_value value w=>(exists after,concrete_write w a T value after) /\forall after,concrete_write w a T value after ->open_recursive_stack_safe pre rho functions external_names E rest(RC_program_done after)
  |_,_=>False end end.
Definition open_internal_configuration_safe pre rho functions external_names E(c:recursive_configuration) :=let '(control,stack):=c in match control with
 |RC_dispatch fn args w=>pre fn args w /\forall value after,open_recursive_returns rho functions external_names E fn args w value after ->open_recursive_stack_safe pre rho functions external_names E stack(RC_value value after)
 |RC_tree p w=>open_recursive_tree_ready pre rho functions external_names E w p /\forall after,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho w p after ->open_recursive_stack_safe pre rho functions external_names E stack(RC_tree_done after)
 |RC_program p w=>open_recursive_program_ready pre rho functions external_names E w p /\forall after,program_runs(open_recursive_returns rho functions external_names E)rho w p after ->open_recursive_stack_safe pre rho functions external_names E stack(RC_program_done after)
 |_=>open_recursive_stack_safe pre rho functions external_names E stack control end.
Theorem open_internal_configuration_preservation pre rho functions external_names E :open_recursive_entry_certificate pre rho functions external_names E ->
 forall initial next,recursive_step rho functions initial next ->open_internal_configuration_safe pre rho functions external_names E initial ->open_internal_configuration_safe pre rho functions external_names E next.
Proof.
 intros Entries initial next Step; destruct Step; cbn; intro Safe.
 - destruct Safe as[Pre Rest]; pose proof(Entries fn args before Pre)as EntryData; rewrite H in EntryData.
   destruct EntryData as[bs'[Bound[Progress Entry]]]. assert(bs'=bs)by congruence; subst bs'.
   destruct(Entry entry addresses H1)as[Body Return]; split; [exact Body|].
   intros middle Run; split; [apply Return,Run|]. intros value after Cleanup; apply Rest; econstructor; eassumption.
 - destruct Safe as[Ready Rest]; split; [exact Ready|]. intros after Run; apply Rest; apply TR_program; exact Run.
 - destruct Safe as[[A B]Rest]; split; [exact A|]. intros middle Run; split; [apply B,Run|]. intros after Tail; apply Rest; eapply TR_sequence; eassumption.
 - destruct Safe as[[value[Eval[Yes No]]]Rest]. assert(value=v)by(eapply cevaluates_deterministic; eauto); subst value.
   split; [apply Yes,H0|]. intros after Run; apply Rest; eapply TR_true; eassumption.
 - destruct Safe as[[value[Eval[Yes No]]]Rest]. assert(value=0)by(eapply cevaluates_deterministic; eauto); subst value.
   split; [apply No; reflexivity|]. intros after Run; apply Rest; eapply TR_false; eassumption.
 - destruct Safe as[[Progress All]Rest]; destruct(All a entered H)as[Body Leave]; split; [exact Body|].
   intros middle Run; split; [apply Leave,Run|]. intros after Exit; apply Rest; eapply TR_local; eassumption.
 - destruct Safe as[Ready Rest]; destruct(Ready 0 w(BP_zero _ _ _ _))as[Guard Body].
   split; [apply(Body v H H0)|]. intros middle Run; split.
   + exact(@open_recursive_ready_loop_tail pre rho functions external_names E w loc inv g p v middle Ready H H0 Run).
   + intros after Tail; apply Rest; eapply TR_while_true; eassumption.
 - destruct Safe as[Ready Rest]; apply Rest; apply TR_while_false; exact H.
 - destruct Safe as[Ready Rest]; apply Rest; apply TR_rewrite.
 - destruct Safe as[Ready Rest]; apply Rest; apply PR_skip.
 - destruct Safe as[Ready Rest]; apply Rest; apply PR_assign; exact H.
 - destruct Safe as[(vs & address & Args & Env & Pre & Write)Rest].
   assert(vs=values)by(eapply arguments_evaluate_deterministic; eauto); subst vs.
   assert(address=a)by congruence; subst address. split; [exact Pre|].
   intros value middle Call; split; [apply Write,Call|]. intros after Store; apply Rest; eapply PR_call; eassumption.
 - destruct Safe as[[A B]Rest]; split; [exact A|]. intros middle Run; split; [apply B,Run|]. intros after Tail; apply Rest; eapply PR_seq; eassumption.
 - destruct Safe as[[value[Eval[Yes No]]]Rest]. assert(value=v)by(eapply cevaluates_deterministic; eauto); subst value.
   split; [apply Yes,H0|]. intros after Run; apply Rest; eapply PR_if_true; eassumption.
 - destruct Safe as[[value[Eval[Yes No]]]Rest]. assert(value=0)by(eapply cevaluates_deterministic; eauto); subst value.
   split; [apply No; reflexivity|]. intros after Run; apply Rest; eapply PR_if_false; eassumption.
 - exact Safe.
 - exact Safe.
 - exact Safe.
 - destruct Safe as[Progress All]; apply All,H.
 - destruct Safe as[Progress All]; apply All,H.
 - destruct Safe as[Progress All]; apply All,H.
Qed.
Theorem open_internal_configuration_progress pre rho functions external_names E :open_recursive_entry_certificate pre rho functions external_names E ->
 forall c,open_internal_configuration_safe pre rho functions external_names E c ->
 (exists value after,recursive_outcome c=Some(value,after)) \/
 (recursive_outcome c=None /\exists next,open_recursive_step rho functions external_names E(OR_internal c)next).
Proof.
 intros Entries[control stack]Safe; destruct control as[fn args w|p w|p w|w|w|value w]; cbn in Safe.
 - destruct Safe as[Pre Rest]; pose proof(Entries fn args w Pre)as Data.
   destruct(functions fn)as[f|]eqn:Found.
   + destruct Data as[bs[Bound[[entry[addresses Params]]All]]].
     right; split; [reflexivity|].
     exists(OR_internal(RC_tree(function_body f)entry,RF_function_return(function_return f)(initialized_parameter_slots bs addresses)(wenv w)::stack)).
     apply ORS_internal; eapply RS_dispatch; eassumption.
   + destruct Data as[Declared ExternalSafe]; right; split; [reflexivity|].
     exists(OR_external fn args w(call_initial E fn args w)stack); apply ORS_enter; assumption.
 - right; split; [reflexivity|]. destruct Safe as[Ready Rest]; destruct p as[p|a b|g a b|loc x T body|loc inv g body|loc lhs rhs select upd].
   + exists(OR_internal(RC_program p w,RF_program_tree::stack)); apply ORS_internal; constructor.
   + exists(OR_internal(RC_tree a w,RF_tree_next b::stack)); apply ORS_internal; constructor.
   + destruct Ready as[v[Eval Branch]]; destruct(Nat.eq_dec v 0)as[Zero|NZ].
     * subst v; exists(OR_internal(RC_tree b w,stack)); apply ORS_internal; apply RS_tree_false; exact Eval.
     * exists(OR_internal(RC_tree a w,stack)); apply ORS_internal; eapply RS_tree_true; eassumption.
   + destruct Ready as[[address[entered Decl]]All]; exists(OR_internal(RC_tree body entered,RF_local_leave address T(wenv w)::stack)); apply ORS_internal; constructor; exact Decl.
   + destruct(Ready 0 w(BP_zero _ _ _ _))as[[v Eval]Body]; destruct(Nat.eq_dec v 0)as[Zero|NZ].
     * subst v; exists(OR_internal(RC_tree_done w,stack)); apply ORS_internal; apply RS_while_false; exact Eval.
     * exists(OR_internal(RC_tree body w,RF_tree_next(TWhile loc inv g body)::stack)); apply ORS_internal; eapply RS_while_true; eassumption.
   + exists(OR_internal(RC_tree_done w,stack)); apply ORS_internal; constructor.
 - right; split; [reflexivity|]. destruct Safe as[Ready Rest]; destruct p as[|loc lhs rhs T|loc fn es x T|a b|g a b].
   + exists(OR_internal(RC_program_done w,stack)); apply ORS_internal; constructor.
   + destruct Ready as[after Assign]; exists(OR_internal(RC_program_done after,stack)); apply ORS_internal; constructor; exact Assign.
   + destruct Ready as(values & address & Args & Env & Pre & Write).
     exists(OR_internal(RC_dispatch fn values w,RF_call_write address T::stack)); apply ORS_internal; constructor; assumption.
   + exists(OR_internal(RC_program a w,RF_program_next b::stack)); apply ORS_internal; constructor.
   + destruct Ready as[v[Eval Branch]]; destruct(Nat.eq_dec v 0)as[Zero|NZ].
     * subst v; exists(OR_internal(RC_program b w,stack)); apply ORS_internal; apply RS_program_false; exact Eval.
     * exists(OR_internal(RC_program a w,stack)); apply ORS_internal; eapply RS_program_true; eassumption.
 - destruct stack as[|frame stack]; [contradiction|]. right; split; [reflexivity|].
   destruct frame as[p|p| |a T saved|expression slots saved|a T]; cbn in Safe; try contradiction.
   + exists(OR_internal(RC_tree p w,stack)); apply ORS_internal; constructor.
   + destruct Safe as[[after Leave]All]; exists(OR_internal(RC_tree_done after,stack)); apply ORS_internal; constructor; exact Leave.
   + destruct Safe as[[value[after Return]]All]; exists(OR_internal(RC_value value after,stack)); apply ORS_internal; constructor; exact Return.
 - destruct stack as[|frame stack]; [contradiction|]. right; split; [reflexivity|].
   destruct frame as[p|p| |a T saved|expression slots saved|a T]; cbn in Safe; try contradiction.
   + exists(OR_internal(RC_program p w,stack)); apply ORS_internal; constructor.
   + exists(OR_internal(RC_tree_done w,stack)); apply ORS_internal; constructor.
 - destruct stack as[|frame stack].
   + left; exists value,w; reflexivity.
   + right; split; [reflexivity|]. destruct frame as[p|p| |a T saved|expression slots saved|a T]; cbn in Safe; try contradiction.
     destruct Safe as[[after Write]All]; exists(OR_internal(RC_program_done after,stack)); apply ORS_internal; constructor; exact Write.
Qed.
Definition open_recursive_configuration_safe pre rho functions external_names E(c:open_recursive_configuration E) :=match c with
 |OR_internal c=>open_internal_configuration_safe pre rho functions external_names E c
 |OR_external fn args before current stack=>call_machine_safe E current /\
  forall count reached value after,call_prefix E count current reached ->call_outcome E reached=Some(value,after) ->
  open_recursive_stack_safe pre rho functions external_names E stack(RC_value value after)
 end.
Theorem open_recursive_configuration_preservation pre rho functions external_names E :
 open_recursive_entry_certificate pre rho functions external_names E ->forall initial next,
 open_recursive_step rho functions external_names E initial next ->
 open_recursive_configuration_safe pre rho functions external_names E initial ->
 open_recursive_configuration_safe pre rho functions external_names E next.
Proof.
 intros Entries initial next Step; destruct Step; cbn; intro Safe.
 - eapply open_internal_configuration_preservation; eassumption.
 - destruct Safe as[Pre Rest]; pose proof(Entries fn args before Pre)as Data; rewrite H in Data.
   destruct Data as[Declared ExternalSafe]; split; [exact ExternalSafe|].
   intros count reached value after Prefix Done; apply Rest; eapply Open_external_return; [exact H|exact H0|].
   exists count,reached; auto.
 - destruct Safe as[Safe Rest]; split.
   + eapply call_machine_safe_after_prefix; [exact Safe|].
     econstructor; [exact H|exact H0|constructor].
   + intros count reached value after Prefix Done; eapply(Rest(S count)reached value after); [|exact Done].
     econstructor; eassumption.
 - destruct Safe as[Safe Rest]; eapply(Rest 0 current value after); [constructor|exact H].
Qed.
Theorem open_recursive_configuration_progress pre rho functions external_names E :
 open_recursive_entry_certificate pre rho functions external_names E ->forall c,
 open_recursive_configuration_safe pre rho functions external_names E c ->
 (exists value after,open_recursive_outcome E c=Some(value,after)) \/
 (open_recursive_outcome E c=None /\exists next,open_recursive_step rho functions external_names E c next).
Proof.
 intros Entries[c|fn args before current stack]Safe.
 - exact(open_internal_configuration_progress pre rho functions external_names E Entries c Safe).
 - destruct Safe as[Safe Rest]; destruct(Safe 0 current(CP_zero E current))as[[value[after Done]]|[Pending[next Step]]].
   + right; split; [reflexivity|]. exists(OR_internal(RC_value value after,stack)); apply ORS_return; exact Done.
   + right; split; [reflexivity|]. exists(OR_external fn args before next stack); apply ORS_external; assumption.
Qed.
Theorem open_recursive_entry_certified_safe pre rho functions external_names E fn args before :
 open_recursive_entry_certificate pre rho functions external_names E ->pre fn args before ->
 machine_call_safe(open_recursive_machine rho functions external_names E)fn args before.
Proof.
 intros Entries Pre n reached Prefix; apply(open_recursive_configuration_progress pre rho functions external_names E Entries).
 eapply(@call_prefix_invariant(open_recursive_machine rho functions external_names E)
  (open_recursive_configuration_safe pre rho functions external_names E)n
  (call_initial(open_recursive_machine rho functions external_names E)fn args before)reached).
 - split; [exact Pre|intros value after Run; exact I].
 - intros c next Safe Pending Step; eapply open_recursive_configuration_preservation; eassumption.
 - exact Prefix.
Qed.
Theorem program_contract_open_ready pre rho functions external_names E p :forall w,
 program_contract_ready pre(open_recursive_returns rho functions external_names E)rho w p <->
 open_recursive_program_ready pre rho functions external_names E w p.
Proof.
 induction p; intro w; cbn; try reflexivity.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
Qed.
Theorem tree_contract_open_ready pre rho functions external_names E p :forall w,
 tree_contract_ready pre(open_recursive_returns rho functions external_names E)rho w p <->
 open_recursive_tree_ready pre rho functions external_names E w p.
Proof.
 induction p; intro w; cbn.
 - apply program_contract_open_ready.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
 - setoid_rewrite IHp1; setoid_rewrite IHp2; reflexivity.
 - setoid_rewrite IHp; reflexivity.
 - setoid_rewrite IHp; split; intros Ready count reached Prefix; apply(Ready count reached);
   eapply body_prefix_fixed_map; [intros before after Run; exact Run|exact Prefix|intros before after Run; exact Run|exact Prefix].
 - reflexivity.
Qed.
