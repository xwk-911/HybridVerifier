From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume MemoryFrame WriteCPS TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags.
Import ListNotations.
Set Implicit Arguments.
Definition write_tagged_slot_cps pred check upd code before index tags s event log(Q:tagged_resources->continuation) :=
 match nth_error tags index with
 |Some(true,Storage c)=>
   let '(_,logs):=addcheck s(write_location event)(fun rho _=>denote rho(write_address event)=denote rho(address c) /\write_type event=ctype c)log in
   write_cps pred check upd code before s event logs
   (Q(written_access_tags index tags(write_address event)(write_type event)(write_value event)))
 |_ =>(false,log) end.
Lemma write_tagged_slot_keeps pred check upd code before index tags s event log Q :
 (forall out_tags,preserves_log(Q out_tags)) ->forall v,In v log ->
 In v(snd(write_tagged_slot_cps pred check upd code before index tags s event log Q)).
Proof.
 intros Keep v Member; unfold write_tagged_slot_cps.
 destruct(nth_error tags index)as[[[|]r]|]; try exact Member; destruct r; [apply write_cps_keeps_log; [apply Keep|right; exact Member]|exact Member].
Qed.
Theorem write_tagged_slot_sound pred nl rho check upd code before index tags s w event log Q final old_address T content owned borrowed :
 symcheck_sound check ->predicates_local pred ->write_updater_sound pred nl upd ->
 models pred nl rho before w ->models pred nl rho s w ->heap_wf(freeze s) ->
 tagged_access_model pred rho w tags owned borrowed ->nth_error tags index=Some(true,Storage(Cell old_address T content)) ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 write_tagged_slot_cps pred check upd code before index tags s event log Q=(true,final) ->log_valid pred nl final ->
 exists out after logs,
 concrete_write w(denote rho(write_address event))(write_type event)(denote rho(write_value event))after /\
 models pred nl rho out after /\heap_wf(freeze out) /\
 tagged_access_model pred rho after(written_access_tags index tags(write_address event)(write_type event)(write_value event))owned borrowed /\
 Q(written_access_tags index tags(write_address event)(write_type event)(write_value event))out logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Sound Local Update Before Model Wf Access Selected Keep Run Valid.
 unfold write_tagged_slot_cps in Run; rewrite Selected in Run.
 set(vc:=HVC(write_location event)(freeze s)(fun rho _=>denote rho(write_address event)=denote rho old_address /\write_type event=T)).
 set(next_tags:=written_access_tags index tags(write_address event)(write_type event)(write_value event)).
 change(write_cps pred check upd code before s event(vc::log)(Q next_tags)=(true,final))in Run.
 pose proof(@write_cps_keeps_log pred check upd code before s event(vc::log)(Q next_tags)(Keep next_tags)vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member.
 assert(denote rho(write_address event)=denote rho old_address /\write_type event=T)as[Address Types].
 { pose proof Valid as VCValid; apply Forall_forall with(x:=vc)in VCValid; [exact(VCValid rho w Model)|exact Member]. }
 destruct(@write_cps_sound pred nl rho check upd code before s w event(vc::log)(Q next_tags)final
 Sound Local Update Before Model Wf(Keep next_tags)Run Valid)
 as(out & after & logs & Write & Out & OutWf & Stored & End & LogValid).
 exists out,after,logs; split; [exact Write|]. split; [exact Out|]. split; [exact OutWf|]. split.
 - subst T; eapply borrowed_write_selected_access; [exact Local|exact Access|exact Selected|exact Address|exact Write].
 - split; assumption.
Qed.
