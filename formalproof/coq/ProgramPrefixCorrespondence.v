From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval
 TemplateCall ProgramExec SourceExec AssignmentCPS MemoryFrame CallArguments.
From HybridQCP Require Import CallPrefixSafety CallWritebackSafety ProgramPrefixMachine.
Import ListNotations.
Set Implicit Arguments.
Fixpoint program_stack_runs M rho before(todo:list program)after :Prop :=match todo with
 |[]=>before=after
 |p::rest=>exists middle,program_runs(machine_returns M)rho before p middle /\program_stack_runs M rho middle rest after end.
Definition configuration_finishes M rho(c:program_configuration M)after :=match c with
 |PC_run p before todo=>exists middle,program_runs(machine_returns M)rho before p middle /\program_stack_runs M rho middle todo after
 |PC_call c address T todo=>exists n reached value written,
  call_prefix(writeback_machine M address T)n c reached /\call_outcome(writeback_machine M address T)reached=Some(value,written) /\
  program_stack_runs M rho written todo after
 |PC_done before=>before=after end.
Lemma configuration_step_back M rho c next after :@program_transition M rho c next ->
 @configuration_finishes M rho next after ->@configuration_finishes M rho c after.
Proof.
 intros Step Finish; destruct Step; cbn in Finish|-*.
 - exists w; split; [constructor|exact Finish].
 - exists w; split; [constructor|exact Finish].
 - destruct Finish as[middle[Skip Rest]]; inversion Skip; subst.
   exists middle; split; [constructor; assumption|exact Rest].
 - destruct Finish as(n & reached & value & written & Prefix & Returned & Rest).
   assert(machine_returns(writeback_machine M address T)fn values w value written)as Actual by(exists n,reached; auto).
   destruct(writeback_returns_sound Actual)as[Zero[v[middle[Call Write]]]].
   exists written; split; [econstructor; eauto|exact Rest].
 - destruct Finish as[middle[A[final[B Rest]]]]. exists final; split; [econstructor; eassumption|exact Rest].
 - destruct Finish as[middle[Run Rest]]; exists middle; split; [eapply PR_if_true; eassumption|exact Rest].
 - destruct Finish as[middle[Run Rest]]; exists middle; split; [eapply PR_if_false; eassumption|exact Rest].
 - destruct Finish as(n & reached & value & written & Prefix & Returned & Rest).
   exists(S n),reached,value,written; split; [|auto].
   econstructor; [inversion H; reflexivity|exact H|exact Prefix].
 - destruct Finish as[middle[Skip Rest]]; inversion Skip; subst.
   exists 0,(inr middle),0,middle; split; [constructor|auto].
Qed.
Lemma configuration_prefix_back M rho root n initial reached after :
 call_prefix(program_operational_machine M rho root)n initial reached ->
 @configuration_finishes M rho reached after ->@configuration_finishes M rho initial after.
Proof.
 intro Prefix; induction Prefix; intro Finish; [exact Finish|].
 eapply configuration_step_back; [exact H0|apply IHPrefix; exact Finish].
Qed.
Theorem program_machine_returns_sound M rho p before value after :
 machine_returns(program_operational_machine M rho p)0[]before value after ->
 value=0 /\program_runs(machine_returns M)rho before p after.
Proof.
 intros(n & reached & Prefix & Returned).
 assert(value=0)as Zero by(destruct reached; inversion Returned; reflexivity).
 split; [exact Zero|].
 assert(@configuration_finishes M rho(PC_run p before[])after)as Finish.
 { assert(@configuration_finishes M rho reached after)as Last by(destruct reached; inversion Returned; reflexivity).
   eapply configuration_prefix_back; [exact Prefix|exact Last]. }
 destruct Finish as[middle[Run Equal]]; cbn in Equal; subst middle; exact Run.
Qed.
Lemma program_lifts_call_prefix M rho root address T todo n initial reached :
 call_prefix(writeback_machine M address T)n initial reached ->
 call_prefix(program_operational_machine M rho root)n(PC_call initial address T todo)(PC_call reached address T todo).
Proof.
 intro Prefix; induction Prefix; [constructor|].
 econstructor; [reflexivity|apply PT_call_step; exact H0|exact IHPrefix].
Qed.

Lemma program_run_machine_prefix M rho root before p after :program_runs(machine_returns M)rho before p after ->
 forall todo,exists n,call_prefix(program_operational_machine M rho root)n(PC_run p before todo)(PC_run PSkip after todo).
Proof.
 intro Run; induction Run; intro todo.
 - exists 0; constructor.
 - exists 1; econstructor; [reflexivity|constructor; exact H|constructor].
 - destruct(writeback_returns_complete H1 H2)as(n & reached & Prefix & Returned).
   destruct reached as[c|written]; [discriminate|]; inversion Returned; subst written.
   exists(S(n+1)); econstructor; [reflexivity|eapply PT_call; eassumption|].
   eapply call_prefix_compose; [apply program_lifts_call_prefix; exact Prefix|].
   econstructor; [reflexivity|apply PT_call_done|constructor].
 - destruct(IHRun1(b::todo))as[n First]; destruct(IHRun2 todo)as[m Second].
   exists(S(n+S m)); econstructor; [reflexivity|apply PT_sequence|].
   eapply call_prefix_compose; [exact First|].
   econstructor; [reflexivity|apply PT_next|exact Second].
 - destruct(IHRun todo)as[n Branch]; exists(S n); econstructor; [reflexivity|eapply PT_true; eassumption|exact Branch].
 - destruct(IHRun todo)as[n Branch]; exists(S n); econstructor; [reflexivity|eapply PT_false; eassumption|exact Branch].
Qed.
Theorem program_machine_returns_complete M rho p before after :program_runs(machine_returns M)rho before p after ->
 machine_returns(program_operational_machine M rho p)0[]before 0 after.
Proof.
 intro Run; destruct(@program_run_machine_prefix M rho p before p after Run[])as[n Prefix].
 exists(n+1),(PC_done after); split; [|reflexivity].
 eapply call_prefix_compose; [exact Prefix|].
 econstructor; [reflexivity|apply PT_skip|constructor].
Qed.
Theorem program_machine_returns_iff M rho p before value after :
 machine_returns(program_operational_machine M rho p)0[]before value after <->
 value=0 /\program_runs(machine_returns M)rho before p after.
Proof.
 split; [apply program_machine_returns_sound|]. intros[-> Run]; apply program_machine_returns_complete,Run.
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

From HybridQCP Require Import PartitionedSourcePrefixProgram.
Section MachineSoundness.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Theorem exec_partitioned_program_machine_sound p : forall nl impl cert check wu cu specs code s w rho n log Q final demand checker,
  partitioned_prefix_interfaces canonical table nl cert check wu cu specs impl demand checker ->
  models (recursive_read_predicates canonical table nl) nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (partitioned_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q = (true,final) -> log_valid (recursive_read_predicates canonical table nl) nl final ->
  machine_call_safe(program_operational_machine impl rho p)0[]w /\
  forall value after,machine_returns(program_operational_machine impl rho p)0[]w value after ->
    program_post(recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros nl impl cert check wu cu specs code s w rho n log Q final demand checker Interfaces Model Wf Bound Vars Keep Run Valid.
 destruct(@exec_partitioned_program_operational_sound fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bound Vars Keep Run Valid)as[Safe All].
 split; [exact Safe|]. intros value after Returned.
 apply All; exact(proj2(program_machine_returns_sound Returned)).
Qed.
End MachineSoundness.
