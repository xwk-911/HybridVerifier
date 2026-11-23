From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume MemoryFrame WriteCPS TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import EvalModes WriteBounds.
From HybridQCP Require Import BorrowedWriteCPS.
Theorem write_tagged_slot_sound_bounded pred nl rho check upd code before index tags s w event n log Q final old_address T content owned borrowed :
 symcheck_sound check ->predicates_local pred ->write_updater_sound pred nl upd ->write_updater_scoped upd ->
 models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->
 bounded_state n before ->bounded_state n s ->below n(term_vars(write_address event)) ->below n(term_vars(write_value event)) ->
 tagged_access_model pred rho w tags owned borrowed ->nth_error tags index=Some(true,Storage(Cell old_address T content)) ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 write_tagged_slot_cps pred check upd code before index tags s event log Q=(true,final) ->log_valid pred nl final ->
 exists out after logs,
 concrete_write w(denote rho(write_address event))(write_type event)(denote rho(write_value event))after /\
 models pred nl rho out after /\heap_wf(freeze out) /\bounded_state n out /\
 tagged_access_model pred rho after(written_access_tags index tags(write_address event)(write_type event)(write_value event))owned borrowed /\
 Q(written_access_tags index tags(write_address event)(write_type event)(write_value event))out logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Sound Local Update Scope Before Model Wf Bbefore Bs Baddress Bvalue Access Selected Keep Run Valid.
 unfold write_tagged_slot_cps in Run; rewrite Selected in Run.
 set(vc:=HVC(write_location event)(freeze s)(fun rho _=>denote rho(write_address event)=denote rho old_address /\write_type event=T)).
 set(next_tags:=written_access_tags index tags(write_address event)(write_type event)(write_value event)).
 change(write_cps pred check upd code before s event(vc::log)(Q next_tags)=(true,final))in Run.
 pose proof(@write_cps_keeps_log pred check upd code before s event(vc::log)(Q next_tags)(Keep next_tags)vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member.
 assert(denote rho(write_address event)=denote rho old_address /\write_type event=T)as[Address Types].
 { pose proof Valid as VCValid; apply Forall_forall with(x:=vc)in VCValid; [exact(VCValid rho w Model)|exact Member]. }
 destruct(@write_cps_sound_bounded pred nl rho check upd code before s w event n(vc::log)(Q next_tags)final
 Sound Local Update Scope Before Model Wf Bbefore Bs Baddress Bvalue(Keep next_tags)Run Valid)
 as(out & after & logs & Write & Out & OutWf & Bound & Stored & End & LogValid).
 exists out,after,logs; split; [exact Write|]. split; [exact Out|]. split; [exact OutWf|]. split; [exact Bound|]. split.
 - subst T; eapply borrowed_write_selected_access; [exact Local|exact Access|exact Selected|exact Address|exact Write].
 - split; assumption.
Qed.
