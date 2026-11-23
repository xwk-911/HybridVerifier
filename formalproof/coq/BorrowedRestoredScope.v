From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume BranchCPS MemoryFrame
 ScopeExitCPS TaggedHeapPartition.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessScope.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedScopeCPS BorrowedAccessBounds.
From HybridQCP Require Import BorrowedHeapRestore.
Definition leave_restored_slot_cps pred check upd code loc bindings index tags s log(Q:tagged_resources->continuation) :=
 leave_tagged_slot_cps pred check upd code loc bindings index tags s log
 (fun out_tags out ll=>Q out_tags(restore_access_heap out_tags out)ll).
Lemma leave_restored_slot_keeps pred check upd code loc bindings index tags s log Q :
 (forall out_tags,preserves_log(Q out_tags)) ->forall v,In v log ->
 In v(snd(leave_restored_slot_cps pred check upd code loc bindings index tags s log Q)).
Proof. intros Keep; apply leave_tagged_slot_keeps; intros out_tags out ll; apply Keep. Qed.
Theorem leave_restored_slot_sound pred nl rho check upd code loc bindings index tags s w log Q final address T content saved n owned borrowed :
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(term_vars address) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 map snd tags=h(freeze s) ->tagged_access_model pred rho w tags owned borrowed ->nth_error tags index=Some(true,Storage(Cell address T content)) ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 leave_restored_slot_cps pred check upd code loc bindings index tags s log Q=(true,final) ->log_valid pred nl final ->
 exists after out logs remaining,
 concrete_leave w(denote rho address)T saved after /\models pred nl rho out after /\heap_wf(freeze out) /\bounded_state n out /\
 tagged_access_model pred rho after(remove_tagged_index index tags)remaining borrowed /\
 (forall a,remaining a <->owned a /\a<>denote rho address) /\
 map snd(remove_tagged_index index tags)=h(freeze out) /\
 below n(access_vars(remove_tagged_index index tags)) /\
 Q(remove_tagged_index index tags)out logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Sound Local Update Scoped Model Wf Bound Addr Bindings Env Shape Access Selected Keep Run Valid.
 destruct(@leave_tagged_slot_sound pred nl rho check upd code loc bindings index tags s w log
 (fun out_tags out ll=>Q out_tags(restore_access_heap out_tags out)ll)final address T content saved n owned borrowed
 Sound Local Update Scoped Model Wf Bound Addr Bindings Env Access Selected
 ltac:(intros out_tags out ll; apply Keep)Run Valid)
 as(after & out & logs & remaining & Leave & Mout & Wout & Bout & Aout & Remaining & End & Vl).
 assert(below n(access_vars(remove_tagged_index index tags)))as TagsBound.
 { apply removed_access_bounded; unfold access_vars; rewrite Shape; apply bound_h,Bound. }
 exists after,(restore_access_heap(remove_tagged_index index tags)out),logs,remaining.
 split; [exact Leave|]. split; [eapply restore_access_heap_models; eassumption|].
 split; [apply restore_access_heap_wf,Wout|]. split; [apply restore_access_heap_bounded; assumption|].
 split; [exact Aout|]. split; [exact Remaining|]. split; [reflexivity|]. split; [exact TagsBound|]. split; assumption.
Qed.
