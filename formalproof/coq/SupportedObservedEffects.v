From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall TemplateCall CallArguments SourceCall AssignmentCPS
  ProgramExec StorageShape CallBoundary HybridCallBoundary HybridEffects MixedAssertions MixedContractKinds MixedCallBoundary MixedTemplateCall
  MixedProgram MixedPreconditions.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RecursiveReadPredicates PartitionedSourceProgram PartitionedSourceTemplateCall ReadSourceAssertions MixedEffects.
From HybridQCP Require Import PartitionedSourcePreconditions.
From HybridQCP Require Import NLFootprintSupport ObservedSupportedCallFrame SupportedObservedSourceCall SupportedObservedProgram ObservedReadPartition ObservedProgramFrameSound.

Lemma supported_contract_call_frame pred nl demand impl fn pre post rho values before logical value after :
 observed_supported_partial_contract pred nl demand impl fn pre post ->subperm logical(wperm before) ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical ->
 impl fn values before value after ->call_frame_effect before logical after.
Proof.
 intros Contract Included Pre Actual.
 destruct(Contract rho values before logical(subtract_perm(wperm before)logical)value after Included
 ltac:(intros a H; exact(proj1 H))ltac:(intros a Own[Private Away]; exact(Away Own))Pre Actual)as[Effect Post].
 destruct Effect as[Mem Perm Env]; constructor; assumption.
Qed.
Lemma supported_call_trace before logical after :call_frame_effect before logical after ->
 traced_frame[Called false logical(fun _=>False)]before after /\traced_storage[Called false logical(fun _=>False)]before after.
Proof.
 intros[Memory Permissions Env]; split.
 - constructor; [exact Env|]. intros a Own Away; pose proof(Forall_inv Away)as Outside; cbn in Outside.
   split; [apply Permissions; split; assumption|apply Memory; split; assumption].
 - intros a T init Away[Own[Nonzero Shape]]; pose proof(Forall_inv Away)as Outside; cbn in Outside.
   split; [apply Permissions; split; assumption|]. split; [exact Nonzero|].
   rewrite <-(Memory a ltac:(split; assumption)); exact Shape.
Qed.
Inductive supported_effect_run pred nl demand(pre:nat->read_formula)(impl:function_semantics)rho :world->program->world->list memory_event->Prop :=
 |SPE_skip w:supported_effect_run pred nl demand pre impl rho w PSkip w[]
 |SPE_assign w after loc lhs rhs T a v:addresses rho w lhs a ->cevaluates rho w rhs v ->concrete_write w a T v after ->
 supported_effect_run pred nl demand pre impl rho w(PAssign loc lhs rhs T)after[Wrote a]
 |SPE_call w middle after loc fn es x T values a v logical:
 arguments_evaluate rho w es values ->wenv w x=Some a ->subperm logical(wperm w) ->
 read_source_meaning pred(supported_nl nl demand(wperm w))rho values w(pre fn)logical ->impl fn values w v middle ->
 call_frame_effect w logical middle ->concrete_write middle a T v after ->
 supported_effect_run pred nl demand pre impl rho w(PCall loc fn es x T)after[Called false logical(fun _=>False);Wrote a]
 |SPE_seq w middle after a b ea eb:supported_effect_run pred nl demand pre impl rho w a middle ea ->
 supported_effect_run pred nl demand pre impl rho middle b after eb ->supported_effect_run pred nl demand pre impl rho w(PSeq a b)after(ea++eb)
 |SPE_true w after g a b v events:cevaluates rho w g v ->v<>0 ->supported_effect_run pred nl demand pre impl rho w a after events ->
 supported_effect_run pred nl demand pre impl rho w(PIf g a b)after events
 |SPE_false w after g a b events:cevaluates rho w g 0 ->supported_effect_run pred nl demand pre impl rho w b after events ->
 supported_effect_run pred nl demand pre impl rho w(PIf g a b)after events.
Lemma supported_effect_is_actual pred nl demand pre impl rho w p after events :
 supported_effect_run pred nl demand pre impl rho w p after events ->program_runs impl rho w p after.
Proof. intro Run; induction Run; try(econstructor; eauto; fail). constructor; exists a,v; auto. Qed.
Theorem supported_effects_preserve pred nl demand pre impl rho w p after events :
 supported_effect_run pred nl demand pre impl rho w p after events ->traced_frame events w after /\traced_storage events w after.
Proof.
 intro Run; induction Run.
 - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
 - split; [eapply traced_write_frame|eapply traced_write_storage]; eauto.
 - destruct(supported_call_trace H4)as[CallFrame CallStorage]; split.
   + eapply(@traced_frame_trans[Called false logical(fun _=>False)][Wrote a]w middle after); [exact CallFrame|eapply traced_write_frame; exact H5].
   + eapply(@traced_storage_trans[Called false logical(fun _=>False)][Wrote a]w middle after); [exact CallStorage|eapply traced_write_storage; exact H5].
 - destruct IHRun1 as[Fa Sa]; destruct IHRun2 as[Fb Sb]; split; [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
 - exact IHRun.
 - exact IHRun.
Qed.
Fixpoint supported_program_calls_ready pred nl demand pre impl rho w p:Prop :=match p with
 |PSkip|PAssign _ _ _ _=>True
 |PCall _ fn es _ _=>forall values,arguments_evaluate rho w es values ->exists logical,
 subperm logical(wperm w) /\read_source_meaning pred(supported_nl nl demand(wperm w))rho values w(pre fn)logical
 |PSeq a b=>supported_program_calls_ready pred nl demand pre impl rho w a /\forall middle,
 program_runs impl rho w a middle ->supported_program_calls_ready pred nl demand pre impl rho middle b
 |PIf g a b=>forall v,cevaluates rho w g v ->(v<>0 ->supported_program_calls_ready pred nl demand pre impl rho w a) /\
 (v=0 ->supported_program_calls_ready pred nl demand pre impl rho w b)end.
Theorem actual_supported_program_has_effects pred nl demand pre post impl rho w p after :
 (forall fn,observed_supported_partial_contract pred nl demand impl fn(pre fn)(post fn)) ->
 program_runs impl rho w p after ->supported_program_calls_ready pred nl demand pre impl rho w p ->
 exists events,supported_effect_run pred nl demand pre impl rho w p after events.
Proof.
 intros Contracts Run; induction Run; intro Ready; cbn in Ready.
 - exists[]; constructor.
 - destruct H as[a[v[Address[Eval Write]]]]; eexists; eapply SPE_assign; eassumption.
 - destruct(Ready values H)as[logical[Included Pre]]; eexists; eapply SPE_call; try eassumption.
   eapply supported_contract_call_frame; [apply Contracts|exact Included|exact Pre|exact H1].
 - destruct Ready as[A B]; destruct(IHRun1 A)as[ea Ea]; destruct(IHRun2(B _ Run1))as[eb Eb]; exists(ea++eb); eapply SPE_seq; eassumption.
 - destruct(IHRun(proj1(Ready v H)H0))as[events E]; exists events; eapply SPE_true; eassumption.
 - destruct(IHRun(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply SPE_false; eassumption.
Qed.
