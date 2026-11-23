From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 QuantifiedSupport ProductionBinders AssignmentCPS ProgramExec TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound HeapWellFormed ProduceCPS.
From HybridQCP Require Import BorrowedProgram.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import ReadSourceAssertions.
Fixpoint source_access_program_vars (pre post:nat->read_formula) p :=match p with
 |PSkip=>[] |PAssign _ lhs rhs _=>lvalue_vars lhs++cexpr_vars rhs
 |PCall _ fn es _ _=>flat_map cexpr_vars es++read_formula_vars(pre fn)++read_formula_vars(post fn)
 |PSeq a b=>source_access_program_vars pre post a++source_access_program_vars pre post b
 |PIf g a b=>cexpr_vars g++source_access_program_vars pre post a++source_access_program_vars pre post b end.
Lemma source_access_program_runs_agree pre post impl rho rho' w p w' : program_runs impl rho w p w' ->
  agree_on (source_access_program_vars pre post p) rho rho' -> program_runs impl rho' w p w'.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor.
  - constructor; eapply assignment_agree; eauto.
  - econstructor; [eapply CallArguments.arguments_evaluate_agree; [|exact H]|exact H0|exact H1|exact H2].
    intros z Hz; apply Agree,in_or_app; auto.
  - econstructor; [apply IHRun1|apply IHRun2]; intros z Hz; apply Agree,in_or_app; auto.
  - eapply PR_if_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply PR_if_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
Qed.
Definition source_access_leaf_correct pred nl impl pre post p
 (run:tagged_resources->state->nat->list hybrid_vc->access_continuation->bool*list hybrid_vc) :=
 forall rho w after tags s n log Q final owned borrowed,
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(source_access_program_vars pre post p) ->
 map snd tags=h(freeze s) ->tagged_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 program_runs impl rho w p after ->access_program_post pred nl rho n after borrowed Q.
Theorem exec_source_access_program_preserves pred nl impl pre post check assign call :
 symcheck_sound check ->access_assignment_keeps assign ->access_call_keeps call ->
 (forall loc lhs rhs T,source_access_leaf_correct pred nl impl pre post(PAssign loc lhs rhs T)(assign loc lhs rhs T)) ->
 (forall loc fn args x T,source_access_leaf_correct pred nl impl pre post(PCall loc fn args x T)(call loc fn args x T)) ->
 forall p rho w after tags s n log Q final owned borrowed,
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(source_access_program_vars pre post p) ->
 map snd tags=h(freeze s) ->tagged_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->exec_access_program check assign call tags s p n log Q=(true,final) ->log_valid pred nl final ->
 program_runs impl rho w p after ->access_program_post pred nl rho n after borrowed Q.
Proof.
 intros Sound AssignKeep CallKeep Assign Call.
 induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|guard yes IHy no IHn];
 intros rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
 - inversion Actual; subst. exists rho,n,s,tags,owned,log,final; split; [intros x Lt; reflexivity|].
   split; [lia|]. split; [exact Model|]. split; [exact Wf|]. split; [exact Bound|]. split; [exact Shape|]. split; [exact Access|].
   split; [exact Run|]. split; [eapply continuation_input_valid; [apply Keep|exact Run|exact Valid]|exact Valid].
 - eapply Assign; eassumption.
 - eapply Call; eassumption.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Va Vb].
   inversion Actual; subst.
   destruct(IHa rho w w1 tags s n log
     (fun tags1 n1 s1 ll=>exec_access_program check assign call tags1 s1 b n1 ll Q)final owned borrowed
     Model Wf Bound Va Shape Access
     ltac:(intros tags1 n1 s1 ll; apply exec_access_program_keeps; assumption)Run Valid H2)
    as(rho1 & n1 & s1 & tags1 & owned1 & ll & lf & Agree & Le & M1 & W1 & B1 & S1 & A1 & Step & Vl & Vf);
   assert(program_runs impl rho1 w1 b after)as Rb1 by
     (eapply source_access_program_runs_agree; [exact H4|exact(bounded_agreement Vb Agree)]);
   eapply access_program_post_weaken; [exact Agree|exact Le|];
   eapply IHb; [exact M1|exact W1|exact B1|exact(@below_mono n n1 _ Le Vb)|exact S1|exact A1|exact Keep|exact Step|exact Vf|exact Rb1]
   .
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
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
   assert(tagged_access_model pred rho1 w tags owned borrowed)as A1.
   { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]. }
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
     eapply access_program_post_weaken; [exact Agree|exact Le|].
     eapply IHy; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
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
     eapply access_program_post_weaken; [exact Agree|exact Le|].
     eapply IHn; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vn)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply source_access_program_runs_agree; [eassumption|exact(bounded_agreement Vn Agree)].
Qed.
