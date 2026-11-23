From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume BranchCPS MemoryFrame
 ScopeExitCPS TaggedHeapPartition.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessScope.
Import ListNotations.
Set Implicit Arguments.
Definition leave_tagged_slot_cps pred check upd code loc bindings index tags s log(Q:tagged_resources->continuation) :=
 match nth_error tags index with
 |Some(true,Storage c)=>leave_one_cps pred check upd code s(LeaveEvent loc(address c)(ctype c)bindings)log(Q(remove_tagged_index index tags))
 |_ =>(false,log) end.
Lemma leave_tagged_slot_keeps pred check upd code loc bindings index tags s log Q :
 (forall out_tags,preserves_log(Q out_tags)) ->forall v,In v log ->
 In v(snd(leave_tagged_slot_cps pred check upd code loc bindings index tags s log Q)).
Proof.
 intros Keep v Member; unfold leave_tagged_slot_cps.
 destruct(nth_error tags index)as[[[|]r]|]; try exact Member; destruct r; [apply leave_one_keeps_log; [apply Keep|exact Member]|exact Member].
Qed.
Theorem leave_tagged_slot_sound pred nl rho check upd code loc bindings index tags s w log Q final address T content saved n owned borrowed :
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(term_vars address) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 tagged_access_model pred rho w tags owned borrowed ->nth_error tags index=Some(true,Storage(Cell address T content)) ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 leave_tagged_slot_cps pred check upd code loc bindings index tags s log Q=(true,final) ->log_valid pred nl final ->
 exists after out logs remaining,
 concrete_leave w(denote rho address)T saved after /\models pred nl rho out after /\heap_wf(freeze out) /\bounded_state n out /\
 tagged_access_model pred rho after(remove_tagged_index index tags)remaining borrowed /\
 (forall a,remaining a <->owned a /\a<>denote rho address) /\
 Q(remove_tagged_index index tags)out logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Sound Local Update Scoped Model Wf Bound Addr Bindings Env Access Selected Keep Run Valid.
 unfold leave_tagged_slot_cps in Run; rewrite Selected in Run.
 destruct(@leave_one_cps_sound pred nl rho check upd code s w(LeaveEvent loc address T bindings)saved n log
 (Q(remove_tagged_index index tags))final Sound Local Update Scoped Model Wf Bound Addr Bindings Env
 (Keep(remove_tagged_index index tags))Run Valid)
 as(after & out & logs & Leave & Out & OutWf & OutBound & End & LogValid).
 destruct(@borrowed_release_selected_access pred rho w tags owned borrowed index address T content saved after
 Local Access Selected Leave)as[remaining[After Remaining]].
 exists after,out,logs,remaining; split; [exact Leave|]. split; [exact Out|]. split; [exact OutWf|]. split; [exact OutBound|].
 split; [exact After|]. split; [exact Remaining|]. split; assumption.
Qed.
