From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds ConsumeBounds WriteBounds
 MemoryFrame ProgramExec HybridContracts ResourceRewrite TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedHeapRestore BorrowedProgram HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedRewrite ObservedReadPartition ObservedProgramFrameSound.
(* Resource rewrite is an identity concrete step. Its output ownership must
   come from the original owned footprint, for EVERY nonprecise witness. *)
Definition rewrite_subowned_goal pred old delta :valuation->world->Prop :=fun rho w=>
 forall owned seen,tagged_access_model pred rho w old owned seen ->
 exists new_owned,heap_meaning pred rho delta(wmem w)new_owned /\subperm new_owned owned.
Lemma rewrite_subowned_access pred rho w old delta owned seen :
 tagged_access_model pred rho w old owned seen ->rewrite_subowned_goal pred old delta rho w ->
 exists new_owned,tagged_access_model pred rho w(rewrite_access_tags old delta)new_owned seen /\subperm new_owned owned.
Proof.
 intros Access Goal; destruct(Goal owned seen Access)as[new_owned[Heap Included]].
 destruct Access as[Owned[Seen[Apart Sub]]]. exists new_owned; split; [|exact Included].
 unfold tagged_access_model,rewrite_access_tags; rewrite !partition_side_app,!partition_side_repeated; cbn; rewrite app_nil_r.
 split; [exact Heap|]. split; [exact Seen|]. split.
 - intros x Own; apply Apart,Included,Own.
 - intros x[Own|Read]; apply Sub; [left; apply Included,Own|right; exact Read].
Qed.
Definition rewrite_observed_finish pred select old loc next out log(Q:access_continuation) :=
 let delta:=filter(select out)(h(freeze out))in
 let '(checked,logs):=addcheck out loc(rewrite_subowned_goal pred old delta)log in
 Q(rewrite_access_tags old delta)next(restore_access_heap(rewrite_access_tags old delta)checked)logs.
Definition exec_observed_rewrite pred nl cert check upd code loc select tags s lhs rhs plan n log Q :=
 exec_rewrite pred nl cert check upd code loc s lhs rhs plan n log(fun next out ll=>rewrite_observed_finish pred select tags loc next out ll Q).
Lemma rewrite_observed_finish_keeps pred select old loc next out log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(rewrite_observed_finish pred select old loc next out log Q)).
Proof. intros Keep v Member; apply Keep; right; exact Member. Qed.
Lemma exec_observed_rewrite_keeps pred nl cert check upd code loc select tags s lhs rhs plan n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(exec_observed_rewrite pred nl cert check upd code loc select tags s lhs rhs plan n log Q)).
Proof. intros Keep; apply exec_rewrite_keeps_log; intros next out ll; apply rewrite_observed_finish_keeps,Keep. Qed.
Theorem exec_observed_rewrite_sound pred nl rho cert check upd code loc select tags s lhs rhs plan n log Q final w owned borrowed :
 symcheck_sound check ->policy_sound pred cert ->rewrite_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(qformula_vars lhs) ->below n(qformula_vars rhs) ->below n(plan_vars plan) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_observed_rewrite pred nl cert check upd code loc select tags s lhs rhs plan n log Q=(true,final) ->log_valid pred nl final ->
 (exists pc,subperm pc(wperm w) /\formula_meaning pred rho[]lhs(wmem w)pc) /\
 observed_program_post pred nl rho n w borrowed Q /\protected_call_effect w borrowed w.
Proof.
 intros Sound Policy Scoped Model Wf Bound L R Plan Shape[seen[Access[Apart ProtectedSub]]]Keep Run Valid.
 destruct(@exec_rewrite_sound pred nl rho cert check upd code loc s lhs rhs plan n log
 (fun next out ll=>rewrite_observed_finish pred select tags loc next out ll Q)final w
 Sound Policy Scoped Model Wf Bound L R Plan
 ltac:(intros next out ll; apply rewrite_observed_finish_keeps,Keep)Run Valid)
 as[Pre(rho1 & next & out & logs & done & Agree & Le & M & W & B & Finish & Vl & Vf)].
 set(delta:=filter(select out)(h(freeze out)))in *.
 set(vc:=HVC loc(freeze out)(rewrite_subowned_goal pred tags delta)).
 set(checked:=State(freeze out)(vc::vcs out)).
 change(Q(rewrite_access_tags tags delta)next(restore_access_heap(rewrite_access_tags tags delta)checked)(vc::logs)=(true,done))in Finish.
 assert(log_valid pred nl(vc::logs))as CheckedValid.
 { eapply valid_sublog; [|exact Vf]. intros v Member; pose proof(Keep(rewrite_access_tags tags delta)next(restore_access_heap(rewrite_access_tags tags delta)checked)(vc::logs)v Member)as Kept.
   rewrite Finish in Kept; exact Kept. }
 assert(tagged_access_model pred rho1 w tags owned seen)as Access1.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]. }
 destruct(@rewrite_subowned_access pred rho1 w tags delta owned seen Access1(Forall_inv CheckedValid rho1 w M))as[new_owned[New Included]].
 assert(observed_access_model pred rho1 w(rewrite_access_tags tags delta)new_owned borrowed)as Observed.
 { exists seen; split; [exact New|]. split; [intros x Own; apply Apart,Included,Own|exact ProtectedSub]. }
 assert(below next(access_vars(rewrite_access_tags tags delta)))as TagBound.
 { apply rewrite_access_tags_bound; [eapply below_mono; [exact Le|unfold access_vars; rewrite Shape; apply bound_h,Bound]|apply filtered_resources_bounded,bound_h,B]. }
 split; [exact Pre|]. split.
 - exists rho1,next,(restore_access_heap(rewrite_access_tags tags delta)checked),(rewrite_access_tags tags delta),new_owned,(vc::logs),done.
   split; [exact Agree|]. split; [exact Le|]. split; [apply restore_access_heap_models with(owned:=new_owned)(borrowed:=seen); assumption|].
   split; [exact W|]. split; [apply restore_access_heap_bounded; assumption|]. split; [reflexivity|]. split; [exact Observed|]. split; [exact Finish|]. split; assumption.
 - constructor; [intros a H; reflexivity|intros a H; apply ProtectedSub,H|reflexivity].
Qed.
