From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 SourceExec CallArguments ProgramExec HybridEffects ReadSourceAssertions NLFootprintSupport BorrowedProgram BorrowedTree BorrowedLoopCutpoints
 SourceEntryWorldTransfer BorrowedSourceProgramSound StructuredProgram RecursiveLoopPrefixes.
From HybridQCPWork Require Import SupportedObservedEffects SupportedObservedCallReadiness SupportedObservedTreeEffects.
Import ListNotations.
Set Implicit Arguments.
Lemma supported_effect_run_agree pred nl demand pre post impl rho w p after events :
 supported_effect_run pred nl demand pre impl rho w p after events ->forall rho',
 agree_on(source_access_program_vars pre post p)rho rho' ->supported_effect_run pred nl demand pre impl rho' w p after events.
Proof.
 intro Run; induction Run; intros rho' Agree; cbn in Agree.
 - constructor.
 - eapply SPE_assign; [| |exact H1].
   + eapply addresses_agree; [|exact H]. intros z V; apply Agree,in_or_app; left; exact V.
   + eapply cevaluates_agree; [|exact H0]. intros z V; apply Agree,in_or_app; right; exact V.
 - eapply SPE_call; try eassumption.
   + eapply arguments_evaluate_agree; [|exact H]. intros z V; apply Agree,in_or_app; left; exact V.
   + apply(@read_source_agree(pre fn)pred(supported_nl nl demand(wperm w))rho rho' values w logical); [|exact H2]. intros z V; apply Agree,in_or_app; right; apply in_or_app; left; exact V.
 - eapply SPE_seq; [apply IHRun1|apply IHRun2]; intros z V; apply Agree,in_or_app; auto.
 - eapply SPE_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun]; intros z V; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply SPE_false; [eapply cevaluates_agree; [|exact H]|apply IHRun]; intros z V; apply Agree; repeat rewrite in_app_iff; auto.
Qed.
Lemma supported_tree_effect_run_agree pred nl demand pre post impl rho w p after events :
 supported_tree_effect_run pred nl demand pre impl rho w p after events ->forall rho',
 agree_on(borrowed_tree_vars pre post p)rho rho' ->supported_tree_effect_run pred nl demand pre impl rho' w p after events.
Proof.
 intro Run; induction Run; intros rho' Agree; cbn[borrowed_tree_vars]in Agree.
 - constructor; eapply supported_effect_run_agree; eassumption.
 - eapply STE_sequence; [apply IHRun1|apply IHRun2]; intros z V; apply Agree,in_or_app; auto.
 - eapply STE_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun]; intros z V; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply STE_false; [eapply cevaluates_agree; [|exact H]|apply IHRun]; intros z V; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply STE_local; [exact H|apply IHRun,Agree|exact H0].
 - constructor; eapply cevaluates_agree; [|exact H]. intros z V; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply STE_while_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun1|apply IHRun2];
   intros z V; apply Agree; cbn[borrowed_tree_vars]in V; repeat rewrite in_app_iff in *; tauto.
 - constructor.
Qed.
Lemma supported_tree_calls_ready_agree p :forall pred nl demand pre post impl rho rho' w,
 agree_on(borrowed_tree_vars pre post p)rho rho' ->supported_tree_calls_ready pred nl demand pre impl rho w p ->
 supported_tree_calls_ready pred nl demand pre impl rho' w p.
Proof.
 induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
 intros pred nl demand pre post impl rho rho' w Agree Ready; cbn[borrowed_tree_vars]in Agree; cbn[supported_tree_calls_ready]in Ready|-*.
 - eapply supported_program_calls_ready_agree; eassumption.
 - destruct Ready as[A B]; split.
   + eapply(IHa pred nl demand pre post impl rho rho'); [intros z V; apply Agree,in_or_app; auto|exact A].
   + intros middle Run; eapply(IHb pred nl demand pre post impl rho rho'); [intros z V; apply Agree,in_or_app; auto|apply B].
     eapply(@borrowed_tree_runs_agree pre post impl rho' rho); [exact Run|intros z V; symmetry; apply Agree,in_or_app; auto].
 - intros v Eval; assert(cevaluates rho w g v)as E.
   { eapply cevaluates_agree; [|exact Eval]. intros z V; symmetry; apply Agree; repeat rewrite in_app_iff; auto. }
   destruct(Ready v E)as[A B]; split; intro Enabled; [eapply(IHa pred nl demand pre post impl rho rho')|eapply(IHb pred nl demand pre post impl rho rho')];
   try(intros z V; apply Agree; repeat rewrite in_app_iff; auto); auto.
 - intros address entered Decl; eapply(IH pred nl demand pre post impl rho rho'); [exact Agree|apply Ready with(address:=address); exact Decl].
 - intros count reached Prefix v Eval NZ.
   assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z V; apply Agree; repeat rewrite in_app_iff; auto).
   assert(agree_on(borrowed_tree_vars pre post body)rho rho')as Ab by(intros z V; apply Agree; repeat rewrite in_app_iff; auto).
   apply(IH pred nl demand pre post impl rho rho' reached Ab).
   refine(Ready count reached _ v _ NZ).
   + eapply body_prefix_agree; [|intros z V; symmetry; apply Ag,V|exact Prefix].
     intros before after Run; eapply(@borrowed_tree_runs_agree pre post impl rho' rho); [exact Run|intros z V; symmetry; apply Ab,V].
   + eapply cevaluates_agree; [intros z V; symmetry; apply Ag,V|exact Eval].
 - exact I.
Qed.
