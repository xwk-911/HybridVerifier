From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval
 TemplateCall ProgramExec SourceExec AssignmentCPS MemoryFrame CallArguments.
From HybridQCP Require Import CallPrefixSafety CallWritebackSafety PartitionedSourcePrefixProgram.
Import ListNotations.
Set Implicit Arguments.

Inductive program_configuration(M:call_machine) :=
 | PC_run(p:program)(w:world)(todo:list program)
 | PC_call(c:call_configuration M+world)(address T:nat)(todo:list program)
 | PC_done(w:world).
Arguments PC_run {M}.
Arguments PC_call {M}.
Arguments PC_done {M}.
Inductive program_transition (M:call_machine)(rho:valuation) :program_configuration M->program_configuration M->Prop :=
 | PT_skip w :@program_transition M rho(PC_run PSkip w[])(PC_done w)
 | PT_next w p todo :@program_transition M rho(PC_run PSkip w(p::todo))(PC_run p w todo)
 | PT_assign w after loc lhs rhs T todo :assignment_executes rho w lhs rhs T after ->
   @program_transition M rho(PC_run(PAssign loc lhs rhs T)w todo)(PC_run PSkip after todo)
 | PT_call w loc fn args x T values address todo :arguments_evaluate rho w args values ->wenv w x=Some address ->
   @program_transition M rho(PC_run(PCall loc fn args x T)w todo)
    (PC_call(inl(call_initial M fn values w))address T todo)
 | PT_sequence a b w todo :@program_transition M rho(PC_run(PSeq a b)w todo)(PC_run a w(b::todo))
 | PT_true g a b w todo value :cevaluates rho w g value ->value<>0 ->
   @program_transition M rho(PC_run(PIf g a b)w todo)(PC_run a w todo)
 | PT_false g a b w todo :cevaluates rho w g 0 ->
   @program_transition M rho(PC_run(PIf g a b)w todo)(PC_run b w todo)
 | PT_call_step c next address T todo :writeback_step M address T c next ->
   @program_transition M rho(PC_call c address T todo)(PC_call next address T todo)
 | PT_call_done after address T todo :@program_transition M rho(PC_call(inr after)address T todo)(PC_run PSkip after todo).
Definition program_operational_machine M rho p :call_machine :=
 @CallMachine(program_configuration M)(fun _ _ w=>PC_run p w[])(@program_transition M rho)
 (fun c=>match c with PC_done w=>Some(0,w)|_=>None end).
Fixpoint program_stack_safe M rho w(todo:list program) :Prop :=match todo with
 |[]=>True
 |p::rest=>program_prefix_safe M rho w p /\forall after,program_runs(machine_returns M)rho w p after ->program_stack_safe M rho after rest end.
Definition program_configuration_safe M rho(c:program_configuration M) :=match c with
 |PC_run p w todo=>program_prefix_safe M rho w p /\forall after,program_runs(machine_returns M)rho w p after ->program_stack_safe M rho after todo
 |PC_call c address T todo=>call_machine_safe(writeback_machine M address T)c /\
   forall n reached value after,call_prefix(writeback_machine M address T)n c reached ->
     call_outcome(writeback_machine M address T)reached=Some(value,after) ->program_stack_safe M rho after todo
 |PC_done _=>True end.

Lemma program_configuration_preservation M rho c next :
 @program_configuration_safe M rho c ->@program_transition M rho c next ->@program_configuration_safe M rho next.
Proof.
 intros Safe Step; destruct Step; cbn in Safe|-*.
 - exact I.
 - destruct Safe as[_ Rest]; apply Rest; constructor.
 - destruct Safe as[_ Rest]; split; [exact I|]. intros actual Run; inversion Run; subst.
   apply Rest; constructor; assumption.
 - destruct Safe as[(values0 & address0 & Args & Address & CallSafe) Rest].
   assert(values0=values)by(eapply arguments_evaluate_deterministic; eauto); subst values0.
   assert(address0=address)by congruence; subst address0.
   split; [exact CallSafe|]. intros n reached value after Prefix Returned.
   assert(machine_returns(writeback_machine M address T)fn values w value after)as Actual by(exists n,reached; auto).
   destruct(writeback_returns_sound Actual)as[Zero[v[middle[Call Write]]]].
   apply Rest; econstructor; eauto.
 - destruct Safe as[[A B] Rest]; split; [exact A|]. intros middle Run; split; [apply B,Run|].
   intros after Tail; apply Rest; econstructor; eassumption.
 - destruct Safe as[[v[Eval[Yes No]]]Rest].
   assert(v=value)by(eapply cevaluates_deterministic; eauto); subst v.
   split; [apply Yes,H0|]. intros after Run; apply Rest; eapply PR_if_true; eassumption.
 - destruct Safe as[[v[Eval[Yes No]]]Rest].
   assert(v=0)by(eapply cevaluates_deterministic; eauto); subst v.
   split; [apply No; reflexivity|]. intros after Run; apply Rest; eapply PR_if_false; eassumption.
 - destruct Safe as[Safe Rest].
   assert(call_outcome(writeback_machine M address T)c=None)as Pending by(inversion H; reflexivity).
   assert(call_prefix(writeback_machine M address T)1 c next)as One by(econstructor; [exact Pending|exact H|constructor]).
   split; [eapply call_machine_safe_after_prefix; eassumption|].
   intros n reached value after Prefix Returned; eapply Rest; [eapply call_prefix_compose; [exact One|exact Prefix]|exact Returned].
 - destruct Safe as[Safe Rest]; split; [exact I|]. intros actual Run; inversion Run; subst.
   eapply Rest; [constructor|reflexivity].
Qed.

Lemma program_configuration_progress M rho p c :@program_configuration_safe M rho c ->
 (exists value after,call_outcome(program_operational_machine M rho p)c=Some(value,after)) \/
 (call_outcome(program_operational_machine M rho p)c=None /\exists next,@program_transition M rho c next).
Proof.
 destruct c as[p0 w todo|c address T todo|w]; intro Safe.
 - right; split; [reflexivity|]. destruct Safe as[Safe Rest]; destruct p0.
   + destruct todo as[|p0 todo]; [exists(PC_done w); constructor|exists(PC_run p0 w todo); constructor].
   + destruct Safe as[after Run]; exists(PC_run PSkip after todo); constructor; assumption.
   + destruct Safe as(values & address & Args & Address & CallSafe).
     exists(PC_call(inl(call_initial M fn values w))address T todo); constructor; assumption.
   + exists(PC_run p0_1 w(p0_2::todo)); constructor.
   + destruct Safe as[value[Eval Branches]]; destruct(Nat.eq_dec value 0)as[Zero|Nonzero].
     * subst value; exists(PC_run p0_2 w todo); apply PT_false; assumption.
     * exists(PC_run p0_1 w todo); eapply PT_true; eassumption.
 - right; split; [reflexivity|]. destruct Safe as[Safe Rest].
   destruct c as[c|after]; [|exists(PC_run PSkip after todo); constructor].
   destruct(Safe 0(inl c)(CP_zero(writeback_machine M address T)(inl c)))as[[v[w Bad]]|[Pending[next Step]]]; [discriminate|].
   exists(PC_call next address T todo); constructor; exact Step.
 - left; exists 0,w; reflexivity.
Qed.

Theorem program_prefix_safe_operational M rho w p :program_prefix_safe M rho w p ->
 machine_call_safe(program_operational_machine M rho p)0[]w.
Proof.
 intros Safe n reached Prefix.
 apply program_configuration_progress.
 eapply(@call_prefix_invariant(program_operational_machine M rho p)(@program_configuration_safe M rho)); [| |exact Prefix].
 - split; [exact Safe|intros after Run; exact I].
 - intros c next Inv Pending Step; eapply program_configuration_preservation; eassumption.
Qed.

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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceProgram.
From HybridQCP Require Import CallPrefixSafety CallWritebackSafety PartitionedSourcePartialContract PartitionedSourceCallPrefix.


Section OperationalSoundness.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Theorem exec_partitioned_program_operational_sound p : forall nl impl cert check wu cu specs code s w rho n log Q final demand checker,
  partitioned_prefix_interfaces canonical table nl cert check wu cu specs impl demand checker ->
  models (recursive_read_predicates canonical table nl) nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (partitioned_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q = (true,final) -> log_valid (recursive_read_predicates canonical table nl) nl final ->
  machine_call_safe(program_operational_machine impl rho p)0[]w /\
  forall after,program_runs(machine_returns impl)rho w p after ->
    program_post(recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros nl impl cert check wu cu specs code s w rho n log Q final demand checker Interfaces Model Wf Bound Vars Keep Run Valid.
 destruct(@exec_partitioned_program_prefix_sound fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bound Vars Keep Run Valid)as[Safe All].
 split; [apply program_prefix_safe_operational,Safe|exact All].
Qed.
End OperationalSoundness.
