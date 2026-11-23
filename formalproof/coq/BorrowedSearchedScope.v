From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume BranchCPS MemoryFrame
 ScopeExitCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedSlotSearch.
From HybridQCP Require Import BorrowedRestoredScope.
Import ListNotations.
Set Implicit Arguments.
Definition leave_searched_slot_cps pred check upd code loc bindings address T tags s log Q :=
 match find_owned_storage check(pi(freeze s))(Cell address T None)tags with
 |Some index=>leave_restored_slot_cps pred check upd code loc bindings index tags s log Q
 |None=>(false,log) end.
Lemma leave_searched_slot_keeps pred check upd code loc bindings address T tags s log Q :
 (forall out_tags,preserves_log(Q out_tags)) ->forall v,In v log ->
 In v(snd(leave_searched_slot_cps pred check upd code loc bindings address T tags s log Q)).
Proof.
 intros Keep v Member; unfold leave_searched_slot_cps; destruct(find_owned_storage check(pi(freeze s))(Cell address T None)tags);
 [apply leave_restored_slot_keeps; [exact Keep|exact Member]|exact Member].
Qed.
Theorem leave_searched_slot_sound pred nl rho check upd code loc bindings address T tags s w log Q final saved n owned borrowed :
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 map snd tags=h(freeze s) ->tagged_access_model pred rho w tags owned borrowed ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 leave_searched_slot_cps pred check upd code loc bindings address T tags s log Q=(true,final) ->log_valid pred nl final ->
 exists after out logs remaining out_tags,
 concrete_leave w(denote rho address)T saved after /\models pred nl rho out after /\heap_wf(freeze out) /\bounded_state n out /\
 tagged_access_model pred rho after out_tags remaining borrowed /\
 (forall a,remaining a <->owned a /\a<>denote rho address) /\
 map snd out_tags=h(freeze out) /\below n(access_vars out_tags) /\
 Q out_tags out logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Sound Local Update Scoped Model Wf Bound Bindings Env Shape Access Keep Run Valid.
 unfold leave_searched_slot_cps in Run.
 destruct(find_owned_storage check(pi(freeze s))(Cell address T None)tags)as[index|]eqn:Found; [|discriminate].
 destruct(@owned_storage_search_sound rho check(pi(freeze s))address T tags index Sound
 (proj1(proj2(proj2(proj2 Model))))Found)as[old_address[content[Selected Alias]]].
 assert(below n(term_vars old_address))as Addr.
 { intros z Member; apply(bound_h Bound); rewrite <-Shape; apply in_flat_map.
   exists(Storage(Cell old_address T content)); split.
   - apply in_map_iff; exists(true,Storage(Cell old_address T content)); split; [reflexivity|apply nth_error_In in Selected; exact Selected].
   - cbn; apply in_or_app; left; exact Member. }
 destruct(@leave_restored_slot_sound pred nl rho check upd code loc bindings index tags s w log Q final old_address T content saved n owned borrowed
 Sound Local Update Scoped Model Wf Bound Addr Bindings Env Shape Access Selected Keep Run Valid)
 as(after & out & logs & remaining & Leave & Mout & Wout & Bout & Aout & Remaining & ShapeOut & TagsBound & End & Vl).
 exists after,out,logs,remaining,(remove_tagged_index index tags); rewrite Alias.
 split; [exact Leave|]. split; [exact Mout|]. split; [exact Wout|]. split; [exact Bout|].
 split; [exact Aout|]. split; [exact Remaining|]. split; [exact ShapeOut|]. split; [exact TagsBound|]. split; assumption.
Qed.
