From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions ConditionalEval AssignmentCPS CallArguments ProgramExec TemplateCall MemoryFrame
 ProgramContractReady ReturnPermissionRestriction RestrictedWorldSteps ProjectedCallRelation SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Lemma restricted_cevaluation frame small full rho e value :frame_restricted_world frame small full ->
 cevaluates rho small e value ->cevaluates rho full e value.
Proof.
 intros Rel Eval; destruct Rel as[Own Mem Env Perm].
 eapply cevaluates_permission_extension; [exact Mem| |exact Env|exact Eval].
 intros a Owned; exact(proj1(proj1(Perm a)Owned)).
Qed.
Lemma restricted_arguments frame small full rho es values :frame_restricted_world frame small full ->
 arguments_evaluate rho small es values ->arguments_evaluate rho full es values.
Proof.
 intros Rel Args; induction Args; constructor; [eapply restricted_cevaluation; eassumption|exact IHArgs].
Qed.
Lemma restricted_address frame small full rho lhs address :frame_restricted_world frame small full ->
 addresses rho small lhs address ->addresses rho full lhs address.
Proof.
 intros Rel Addr; induction Addr.
 - constructor; rewrite <-(restricted_environment Rel); assumption.
 - constructor; eapply restricted_cevaluation; eassumption.
 - constructor; exact IHAddr.
 - constructor; eapply restricted_cevaluation; eassumption.
Qed.
Lemma restricted_write_results frame small full address T value small_after after :
 frame_restricted_world frame small full ->concrete_write small address T value small_after ->concrete_write full address T value after ->
 frame_restricted_world frame small_after after.
Proof.
 intros Rel Small Full; assert(wperm small address)as Own by(inversion Small; assumption).
 destruct(@restricted_write_step frame small full address T value after Rel Own Full)as[matched[Write Related]].
 assert(small_after=matched)by(eapply concrete_write_deterministic; eassumption); subst matched; exact Related.
Qed.
Lemma restricted_assignment_results frame small full rho lhs rhs T small_after after :
 frame_restricted_world frame small full ->assignment_executes rho small lhs rhs T small_after ->assignment_executes rho full lhs rhs T after ->
 frame_restricted_world frame small_after after.
Proof.
 intros Rel[a[v[Addr[Eval Write]]]][a1[v1[Addr1[Eval1 Write1]]]].
 assert(a=a1)by(eapply addresses_deterministic; [eapply restricted_address; eassumption|exact Addr1]); subst a1.
 assert(v=v1)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact Eval1]); subst v1.
 eapply restricted_write_results; eassumption.
Qed.
Theorem program_runs_projected frame impl pre rho :
 (forall fn args small full value after,frame_restricted_world frame small full ->pre fn args small ->
 impl fn args full value after ->subperm frame(wperm after)) ->
 forall full p after,program_runs impl rho full p after ->forall small,
 frame_restricted_world frame small full ->program_contract_ready pre(frame_projected_returns frame impl)rho small p ->
 exists small_after,program_runs(frame_projected_returns frame impl)rho small p small_after /\frame_restricted_world frame small_after after.
Proof.
 intros Calls full p after Run; induction Run; intros small Rel Ready; cbn in Ready.
 - exists small; split; [constructor|exact Rel].
 - destruct Ready as[small_after Small]; exists small_after; split; [constructor; exact Small|eapply restricted_assignment_results; eassumption].
 - destruct Ready as[values1[address1[Args[Addr[Pre Returns]]]]].
   assert(values1=values)by(eapply arguments_evaluate_deterministic; [eapply restricted_arguments; eassumption|exact H]); subst values1.
   assert(address1=address)by(rewrite (restricted_environment Rel)in Addr; congruence); subst address1.
   assert(frame_restricted_world frame(world_without_permission middle frame)middle)as Middle.
   { apply restrict_world_initial; eapply Calls; eassumption. }
   assert(frame_projected_returns frame impl fn values small result(world_without_permission middle frame))as Call.
   { exists w,middle; split; [exact Rel|]. split; assumption. }
   destruct(Returns result(world_without_permission middle frame)Call)as[small_after Write].
   exists small_after; split.
   + eapply PR_call; eassumption.
   + eapply restricted_write_results; eassumption.
 - destruct Ready as[A B]; destruct(IHRun1 small Rel A)as[middle[First Related]].
   destruct(IHRun2 middle Related(B middle First))as[last[Second LastRel]].
   exists last; split; [eapply PR_seq; eassumption|exact LastRel].
 - destruct Ready as[value[Eval[Yes No]]].
   assert(value=v)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact H]); subst value.
   destruct(IHRun small Rel(Yes H0))as[last[Body Related]].
   exists last; split; [eapply PR_if_true; eassumption|exact Related].
 - destruct Ready as[value[Eval[Yes No]]].
   assert(value=0)by(eapply cevaluates_deterministic; [eapply restricted_cevaluation; eassumption|exact H]); subst value.
   destruct(IHRun small Rel(No eq_refl))as[last[Body Related]].
   exists last; split; [eapply PR_if_false; eassumption|exact Related].
Qed.
