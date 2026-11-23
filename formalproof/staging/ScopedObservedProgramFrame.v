From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 QuantifiedSupport ProductionBinders AssignmentCPS ProgramExec TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound HeapWellFormed ProduceCPS.
From HybridQCP Require Import BorrowedProgram.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import ReadSourceAssertions.
From HybridQCP Require Import BorrowedSourceProgramSound BorrowedWriteEffect HybridCallBoundary.
From HybridQCP Require Import ObservedReadPartition.
Definition observed_program_post pred nl rho n after borrowed(Q:access_continuation) :=
 exists rho' next out tags owned ll lf,
 agrees_below n rho rho' /\n<=next /\models pred nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd tags=h(freeze out) /\observed_access_model pred rho' after tags owned borrowed /\
 Q tags next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma observed_program_post_weaken pred nl rho rho1 n n1 after borrowed Q :
 agrees_below n rho rho1 ->n<=n1 ->observed_program_post pred nl rho1 n1 after borrowed Q ->
 observed_program_post pred nl rho n after borrowed Q.
Proof.
 intros Agree Le(rho2 & next & out & tags & owned & ll & lf & A2 & L2 & Rest).
 exists rho2,next,out,tags,owned,ll,lf; split; [intros x Lt; rewrite(A2 x ltac:(lia)); exact(Agree x Lt)|].
 split; [lia|exact Rest].
Qed.

From HybridQCP Require Import ObservedProgramFrameSound SupportedObservedProgram.
From HybridQCPWork Require Import ObservedContractValuation ScopedObservedSourceCall.
From HybridQCP Require Import BorrowedTree.
Definition observed_context_leaf_correct pred nl demand impl pre post p(run:access_tree_executor) :=
 forall rho w after tags s n log Q final owned protected,
 observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post p) ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(source_access_program_vars pre post p) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 program_runs impl rho w p after ->observed_framed_post pred nl rho n w after protected Q.
Theorem exec_scoped_observed_access_program_preserves pred nl demand impl pre post check assign call :
 symcheck_sound check ->access_assignment_keeps assign ->access_call_keeps call ->
 (forall loc lhs rhs T,observed_leaf_correct pred nl impl pre post(PAssign loc lhs rhs T)(assign loc lhs rhs T)) ->
 (forall loc fn args x T,observed_context_leaf_correct pred nl demand impl pre post(PCall loc fn args x T)(call loc fn args x T)) ->
 forall p rho w after tags s n log Q final owned borrowed,
 observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post p) ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(source_access_program_vars pre post p) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->exec_access_program check assign call tags s p n log Q=(true,final) ->log_valid pred nl final ->
 program_runs impl rho w p after ->observed_framed_post pred nl rho n w after borrowed Q.
Proof.
 intros Sound AssignKeep CallKeep Assign Call.
 induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|guard yes IHy no IHn];
 intros rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual.
 - inversion Actual; subst. split.
   2:{ constructor; [intros z H; reflexivity|intros z H; apply(proj2(observed_access_protected Access)); exact H|reflexivity]. }
   exists rho,n,s,tags,owned,log,final; split; [intros x Lt; reflexivity|].
   split; [lia|]. split; [exact Model|]. split; [exact Wf|]. split; [exact Bound|]. split; [exact Shape|]. split; [exact Access|].
   split; [exact Run|]. split; [eapply continuation_input_valid; [apply Keep|exact Run|exact Valid]|exact Valid].
 - eapply Assign; eassumption.
 - eapply Call; eassumption.
 - assert(observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post a))as CtxA
     by(eapply observed_context_append_left; exact Context).
   assert(observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post b))as CtxB
     by(eapply observed_context_append_right; exact Context).
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Va Vb].
   inversion Actual; subst.
   destruct(IHa rho w w1 tags s n log
     (fun tags1 n1 s1 ll=>exec_access_program check assign call tags1 s1 b n1 ll Q)final owned borrowed
     CtxA Model Wf Bound Va Shape Access
     ltac:(intros tags1 n1 s1 ll; apply exec_access_program_keeps; assumption)Run Valid H2)
    as[First Effect1].
   destruct First as(rho1 & n1 & s1 & tags1 & owned1 & ll & lf & Agree & Le & M1 & W1 & B1 & S1 & A1 & Step & Vl & Vf);
   assert(program_runs impl rho1 w1 b after)as Rb1 by
     (eapply source_access_program_runs_agree; [exact H4|exact(bounded_agreement Vb Agree)]);
   destruct(IHb rho1 w1 after tags1 s1 n1 ll Q lf owned1 borrowed
   ltac:(eapply observed_context_agree; [exact(bounded_agreement Vb Agree)|exact CtxB])M1 W1 B1
   (@below_mono n n1 _ Le Vb)S1 A1 Keep Step Vf Rb1)as[Post Effect2].
   split; [eapply observed_program_post_weaken; eassumption|eapply protected_effect_compose; eassumption].
 - assert(observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post yes))as CtxYes.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_contract_context pred nl demand impl pre post rho(source_access_program_vars pre post no))as CtxNo.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   cbn[exec_access_program]in Run.
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
    (fun st ll=>exec_access_program check assign call tags st yes(next_symbol out)ll Q)
    (fun st ll=>exec_access_program check assign call tags st no(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KKeep.
   { intros out v Member; unfold K; apply branch_keeps_log;
     [intros st ll; apply exec_access_program_keeps; assumption|intros st ll; apply exec_access_program_keeps; assumption|exact Member]. }
   destruct(@ceval_sound_same_heap_wf guard pred nl rho Executing check s w n log K final Sound Model Wf Bound Vg
     ltac:(discriminate)KKeep Run Valid)
    as(rho1 & evaluated & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(observed_access_model pred rho1 w tags owned borrowed)as A1.
   { eapply observed_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]. }
   assert(map snd tags=h(freeze(output_state evaluated)))as S1 by congruence.
   unfold K in Branch.
   inversion Actual; subst.
   + match goal with E:cevaluates rho w guard ?v,N:?v<>0|-_=>
     assert(denote rho1(output_value evaluated)=v)as Value by(eapply cevaluates_deterministic; [exact Eval|exact E]);
     assert(prop_meaning(truthy(output_value evaluated))rho1)as Truth by(exact(eq_ind_r(fun z=>z<>0)N Value)) end.
     destruct(@branch_true_sound pred nl rho1(output_state evaluated)w check(truthy(output_value evaluated))
       (fun st ll=>exec_access_program check assign call tags st yes(next_symbol evaluated)ll Q)
       (fun st ll=>exec_access_program check assign call tags st no(next_symbol evaluated)ll Q)
       (output_log evaluated)done Sound M1 Truth
       ltac:(intros st ll; apply exec_access_program_keeps; assumption)Branch BranchValid)
       as[lf[Step[Good ModelBranch]]].
     eapply observed_framed_post_weaken; [exact Agree|exact Le|].
     eapply IHy; [eapply observed_context_agree; [exact(bounded_agreement Vy Agree)|exact CtxYes]|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vy)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply source_access_program_runs_agree; [eassumption|exact(bounded_agreement Vy Agree)].
   + match goal with E:cevaluates rho w guard 0|-_=>
     assert(denote rho1(output_value evaluated)=0)as Value by(eapply cevaluates_deterministic; [exact Eval|exact E])end.
     assert(~prop_meaning(truthy(output_value evaluated))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound pred nl rho1(output_state evaluated)w check(truthy(output_value evaluated))
       (fun st ll=>exec_access_program check assign call tags st yes(next_symbol evaluated)ll Q)
       (fun st ll=>exec_access_program check assign call tags st no(next_symbol evaluated)ll Q)
       (output_log evaluated)done Sound M1 FalseGuard Branch BranchValid)
       as[before[lf[Step[Good ModelBranch]]]].
     eapply observed_framed_post_weaken; [exact Agree|exact Le|].
     eapply IHn; [eapply observed_context_agree; [exact(bounded_agreement Vn Agree)|exact CtxNo]|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vn)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply source_access_program_runs_agree; [eassumption|exact(bounded_agreement Vn Agree)].
Qed.
