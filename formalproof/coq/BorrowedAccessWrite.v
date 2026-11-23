From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume MemoryFrame
 WriteCPS TaggedHeapPartition HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.
(* The entire heap remains available for reads. Only the true side grants
   exclusive write authority; the false side records borrowed resources. *)
Definition tagged_access_model pred rho w tags owned borrowed :=
 heap_meaning pred rho(partition_side true tags)(wmem w)owned /\
 heap_meaning pred rho(partition_side false tags)(wmem w)borrowed /\
 disjoint owned borrowed /\subperm(union_perm owned borrowed)(wperm w).
Lemma tagged_access_full_heap pred rho w tags owned borrowed :
 tagged_access_model pred rho w tags owned borrowed ->
 heap_meaning pred rho(map snd tags)(wmem w)(union_perm owned borrowed).
Proof.
 intros[Owned[Borrowed[Apart Sub]]]; eapply partition_heap_join; [exact Owned|exact Borrowed|exact Apart|intro a; reflexivity].
Qed.
Definition owned_heap_address pred tags address :valuation->world->Prop :=fun rho w=>
 forall owned,heap_meaning pred rho(partition_side true tags)(wmem w)owned ->owned(denote rho address).
Definition borrowed_write_cps pred tags check upd code before s event log Q :=
 let '(_,logs):=addcheck s(write_location event)(owned_heap_address pred tags(write_address event))log in
 write_cps pred check upd code before s event logs Q.
Lemma borrowed_write_keeps pred tags check upd code before s event log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(borrowed_write_cps pred tags check upd code before s event log Q)).
Proof. intros Keep v Member; apply write_cps_keeps_log; [exact Keep|right; exact Member]. Qed.
Theorem borrowed_write_ownership pred nl tags check upd code before s event log Q final rho w owned borrowed :
 models pred nl rho s w ->tagged_access_model pred rho w tags owned borrowed ->preserves_log Q ->
 borrowed_write_cps pred tags check upd code before s event log Q=(true,final) ->log_valid pred nl final ->
 owned(denote rho(write_address event)) /\~borrowed(denote rho(write_address event)).
Proof.
 intros Model[Owned[Borrowed[Apart Sub]]]Keep Run Valid.
 set(vc:=HVC(write_location event)(freeze s)(owned_heap_address pred tags(write_address event))).
 change(write_cps pred check upd code before s event(vc::log)Q=(true,final))in Run.
 pose proof(@write_cps_keeps_log pred check upd code before s event(vc::log)Q Keep vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member; apply Forall_forall with(x:=vc)in Valid; [|exact Member].
 assert(owned(denote rho(write_address event)))as Own by(exact(Valid rho w Model owned Owned)).
 split; [exact Own|exact(Apart _ Own)].
Qed.
Theorem borrowed_write_sound pred nl tags rho check upd code before s w event log Q final owned borrowed :
 symcheck_sound check ->predicates_local pred ->write_updater_sound pred nl upd ->
 models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->
 tagged_access_model pred rho w tags owned borrowed ->preserves_log Q ->
 borrowed_write_cps pred tags check upd code before s event log Q=(true,final) ->log_valid pred nl final ->
 exists out after logs,
 concrete_write w(denote rho(write_address event))(write_type event)(denote rho(write_value event))after /\
 models pred nl rho out after /\heap_wf(freeze out) /\
 protected_call_effect w borrowed after /\
 heap_meaning pred rho(partition_side false tags)(wmem after)borrowed /\
 Q out logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Sound Local Update Before Model Wf Access Keep Run Valid.
 destruct(@borrowed_write_ownership pred nl tags check upd code before s event log Q final rho w owned borrowed
 Model Access Keep Run Valid)as[Own Away].
 destruct Access as[Owned[Borrowed[Apart Sub]]].
 destruct(@write_cps_sound pred nl rho check upd code before s w event
 (HVC(write_location event)(freeze s)(owned_heap_address pred tags(write_address event))::log)Q final
 Sound Local Update Before Model Wf Keep Run Valid)
 as(out & after & logs & Write & Out & OutWf & Stored & End & ValidLogs).
 assert(memory_agrees borrowed(wmem w)(wmem after))as Mem.
 { inversion Write; subst. apply write_away; intros a InBorrow Eq; subst a; exact(Away InBorrow). }
 exists out,after,logs; split; [exact Write|]. split; [exact Out|]. split; [exact OutWf|]. split.
 - constructor.
   + exact Mem.
   + inversion Write; subst; intros a InBorrow; apply Sub; right; exact InBorrow.
   + inversion Write; reflexivity.
 - split.
   + eapply heap_local; [exact Local|exact Mem|exact Borrowed].
   + split; assumption.
Qed.
