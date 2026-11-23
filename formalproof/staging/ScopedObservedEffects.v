From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval QuantifiedSupport ProductionBinders
 ReadSourceAssertions NLFootprintSupport PredicateConsume StructuredEffects MemoryFrame TemplateCall CallBoundary HybridCallBoundary ProgramExec BorrowedProgram BorrowedSourceProgramSound
 StructuredProgram BorrowedTree TaggedSourceTree RecursiveLoopPrefixes SupportedObservedEffects SupportedObservedTreeEffects.
From HybridQCPWork Require Import ObservedContractValuation.
Import ListNotations.
Set Implicit Arguments.
Lemma supported_contract_at_frame pred nl demand impl rho fn pre post values before logical value after :
 observed_contract_at pred nl demand impl rho fn pre post ->subperm logical(wperm before) ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical ->
 impl fn values before value after ->call_frame_effect before logical after.
Proof.
 intros Contract Included Pre Actual.
 destruct(Contract values before logical(subtract_perm(wperm before)logical)value after Included
 ltac:(intros a H; exact(proj1 H))ltac:(intros a Own[Private Away]; exact(Away Own))Pre Actual)as[Effect Post].
 destruct Effect as[Mem Perm Env]; constructor; assumption.
Qed.
Theorem actual_supported_program_has_effects_at pred nl demand pre post impl rho w p after :
 program_runs impl rho w p after ->
 observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post p) ->
 supported_program_calls_ready pred nl demand pre impl rho w p ->exists events,supported_effect_run pred nl demand pre impl rho w p after events.
Proof.
 intro Run; induction Run; intros Context Ready; cbn in Ready.
 - exists[]; constructor.
 - destruct H as[a[v[Address[Eval Write]]]]; eexists; eapply SPE_assign; eassumption.
 - destruct(Ready values H)as[logical[Included Pre]]; eexists; eapply SPE_call; try eassumption.
   eapply supported_contract_at_frame; [|exact Included|exact Pre|exact H1].
   apply Context; intros z V; cbn; apply in_or_app; right; exact V.
 - destruct Ready as[A B].
   destruct(IHRun1 ltac:(eapply observed_context_append_left; exact Context)A)as[ea Ea].
   destruct(IHRun2 ltac:(eapply observed_context_append_right; exact Context)(B _ Run1))as[eb Eb].
   exists(ea++eb); eapply SPE_seq; eassumption.
 - destruct(IHRun ltac:(eapply observed_context_restrict; [|exact Context]; intros z V; cbn; apply in_or_app; right; apply in_or_app; left; exact V)(proj1(Ready v H)H0))as[events E].
   exists events; eapply SPE_true; eassumption.
 - destruct(IHRun ltac:(eapply observed_context_restrict; [|exact Context]; intros z V; cbn; apply in_or_app; right; apply in_or_app; right; exact V)(proj2(Ready 0 H)eq_refl))as[events E].
   exists events; eapply SPE_false; eassumption.
Qed.
Theorem actual_supported_tree_run_has_effects_at pred nl demand pre post impl rho w p after :
 tagged_tree_runs impl rho w p after ->
 observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post p) ->
 supported_tree_calls_ready pred nl demand pre impl rho w p ->exists events,supported_tree_effect_run pred nl demand pre impl rho w p after events.
Proof.
 intro Run; induction Run; intros Context Ready; cbn in Ready.
 - destruct(@actual_supported_program_has_effects_at pred nl demand pre post impl rho w p after H Context Ready)as[events E].
   exists(map Existing events); constructor; exact E.
 - destruct Ready as[A B].
   destruct(IHRun1 ltac:(eapply observed_context_append_left; exact Context)A)as[ea Ea].
   destruct(IHRun2 ltac:(eapply observed_context_append_right; exact Context)(B _ Run1))as[eb Eb].
   exists(ea++eb); eapply STE_sequence; eassumption.
 - destruct(IHRun ltac:(eapply observed_context_restrict; [|exact Context]; intros z V; cbn; apply in_or_app; right; apply in_or_app; left; exact V)(proj1(Ready v H)H0))as[events E].
   exists events; eapply STE_true; eassumption.
 - destruct(IHRun ltac:(eapply observed_context_restrict; [|exact Context]; intros z V; cbn; apply in_or_app; right; apply in_or_app; right; exact V)(proj2(Ready 0 H)eq_refl))as[events E].
   exists events; eapply STE_false; eassumption.
 - destruct(IHRun Context(Ready address entered H))as[events E]; eexists; eapply STE_local; eassumption.
 - exists[]; constructor; exact H.
 - assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post body))as BodyContext.
   { eapply observed_context_restrict; [|exact Context]. intros z V; cbn; apply in_or_app; right; apply in_or_app; right; exact V. }
   destruct(IHRun1 BodyContext(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
   assert(supported_tree_calls_ready pred nl demand pre impl rho middle(TWhile loc inv g body))as Tail.
   { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ); eapply body_prefix_prepend; eassumption. }
   destruct(IHRun2 Context Tail)as[eb Eb]; exists(ea++eb); eapply STE_while_true; eassumption.
 - exists[]; constructor.
Qed.
