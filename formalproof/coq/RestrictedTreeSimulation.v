From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions ConditionalEval ProgramExec TemplateCall MemoryFrame DeclarationCPS ScopeExitCPS
 TaggedSourceTree TreeContractReady RecursiveLoopPrefixes StructuredProgram RestrictedWorldSteps ProjectedCallRelation FunctionReturnAgreement.
From HybridQCP Require Import RestrictedProgramSimulation.
Import ListNotations.
Set Implicit Arguments.
Lemma contract_ready_loop_tail pre impl rho before loc inv guard body value middle :
 tree_contract_ready pre impl rho before(TWhile loc inv guard body) ->cevaluates rho before guard value ->value<>0 ->
 tagged_tree_runs impl rho before body middle ->tree_contract_ready pre impl rho middle(TWhile loc inv guard body).
Proof.
 intros Ready Eval Nonzero Run count after Prefix; apply(Ready(S count)after).
 eapply body_prefix_prepend; eassumption.
Qed.
Theorem tagged_tree_runs_projected frame impl pre rho :
 (forall fn args small full value after,frame_restricted_world frame small full ->pre fn args small ->
 impl fn args full value after ->subperm frame(wperm after)) ->
 forall full body after,tagged_tree_runs impl rho full body after ->forall small,
 frame_restricted_world frame small full ->tree_contract_ready pre(frame_projected_returns frame impl)rho small body ->
 exists small_after,tagged_tree_runs(frame_projected_returns frame impl)rho small body small_after /\frame_restricted_world frame small_after after.
Proof.
 intros Calls full body after Run; induction Run; intros small Rel Ready.
 - destruct(@program_runs_projected frame impl pre rho Calls w p after H small Rel Ready)as[last[Actual Related]].
   exists last; split; [constructor; exact Actual|exact Related].
 - destruct Ready as[A B]; destruct(IHRun1 small Rel A)as[mid[First Related]].
   destruct(IHRun2 mid Related(B mid First))as[last[Second LastRel]].
   exists last; split; [eapply TR_sequence; eassumption|exact LastRel].
 - destruct Ready as[value[Eval[Yes No]]].
   assert(value=v)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact H]); subst value.
   destruct(IHRun small Rel(Yes H0))as[last[Actual Related]].
   exists last; split; [eapply TR_true; eassumption|exact Related].
 - destruct Ready as[value[Eval[Yes No]]].
   assert(value=0)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact H]); subst value.
   destruct(IHRun small Rel(No eq_refl))as[last[Actual Related]].
   exists last; split; [eapply TR_false; eassumption|exact Related].
 - destruct Ready as[Progress All].
   destruct(@restricted_declare_step frame small w x T address entered Rel H)as[small_entered[Declare EnterRel]].
   destruct(All address small_entered Declare)as[Body Leave].
   destruct(IHRun small_entered EnterRel Body)as[mid[BodyRun MidRel]].
   destruct(Leave mid BodyRun)as[last SmallLeave].
   assert(concrete_leave mid address T(wenv w)last)as SameLeave by(rewrite <-(restricted_environment Rel); exact SmallLeave).
   assert(wperm mid address)as Own by(inversion SameLeave; assumption).
   destruct(@restricted_leave_step frame mid middle address T(wenv w)after MidRel Own H0)as[matched[Matched LastRel]].
   assert(last=matched)by(eapply concrete_leave_unique; eassumption); subst matched.
   exists last; split; [eapply TR_local; eassumption|exact LastRel].
 - destruct(Ready 0 small ltac:(constructor))as[[value Eval]Body].
   assert(value=0)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact H]); subst value.
   exists small; split; [constructor; exact Eval|exact Rel].
 - destruct(Ready 0 small ltac:(constructor))as[[value Eval]Body].
   assert(value=v)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact H]); subst value.
   destruct(IHRun1 small Rel(Body v Eval H0))as[mid[BodyRun MidRel]].
   assert(tree_contract_ready pre(frame_projected_returns frame impl)rho mid(TWhile loc inv g body))as Tail.
   { eapply contract_ready_loop_tail; eassumption. }
   destruct(IHRun2 mid MidRel Tail)as[last[TailRun LastRel]].
   exists last; split; [eapply TR_while_true; eassumption|exact LastRel].
 - exists small; split; [constructor|exact Rel].
Qed.
