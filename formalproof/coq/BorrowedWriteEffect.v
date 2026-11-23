From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume MemoryFrame WriteCPS
 TaggedHeapPartition BorrowedAccessWrite BorrowedWriteTags BorrowedWriteCPS HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.
Lemma protected_effect_restrict before after private smaller :
 subperm smaller private ->protected_call_effect before private after ->protected_call_effect before smaller after.
Proof. intros Sub[Mem Perm Env]; constructor; [intros a H; apply Mem,Sub,H|intros a H; apply Perm,Sub,H|exact Env]. Qed.
Lemma protected_effect_compose before middle after private :
 protected_call_effect before private middle ->protected_call_effect middle private after ->protected_call_effect before private after.
Proof.
 intros[M1 P1 E1][M2 P2 E2]; constructor; [intros a H; rewrite(M1 a H); apply M2,H|exact P2|congruence].
Qed.
Theorem owned_concrete_write_effect w after owned borrowed a T v :
 disjoint owned borrowed ->subperm borrowed(wperm w) ->owned a ->concrete_write w a T v after ->
 protected_call_effect w borrowed after.
Proof.
 intros Apart Sub Own Write; inversion Write; subst; constructor.
 - apply write_away; intros b Borrow Eq; subst b; exact(Apart _ Own Borrow).
 - exact Sub.
 - reflexivity.
Qed.
Theorem write_tagged_slot_owned pred nl rho check upd code before index tags s w event log Q final old_address T content owned borrowed :
 models pred nl rho s w ->tagged_access_model pred rho w tags owned borrowed ->
 nth_error tags index=Some(true,Storage(Cell old_address T content)) ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 write_tagged_slot_cps pred check upd code before index tags s event log Q=(true,final) ->log_valid pred nl final ->
 owned(denote rho(write_address event)).
Proof.
 intros Model Access Selected Keep Run Valid.
 unfold write_tagged_slot_cps in Run; rewrite Selected in Run.
 set(vc:=HVC(write_location event)(freeze s)(fun rho _=>denote rho(write_address event)=denote rho old_address /\write_type event=T)).
 set(next_tags:=written_access_tags index tags(write_address event)(write_type event)(write_value event)).
 change(write_cps pred check upd code before s event(vc::log)(Q next_tags)=(true,final))in Run.
 pose proof(@write_cps_keeps_log pred check upd code before s event(vc::log)(Q next_tags)(Keep next_tags)vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member.
 apply Forall_forall with(x:=vc)in Valid; [|exact Member].
 destruct(Valid rho w Model)as[Equal Types].
 destruct(@selected_owned_storage_frame pred rho tags(wmem w)owned index old_address T content(proj1 Access)Selected)
 as(cell & remaining & Cell & Rest & Apart & Join & Own).
 apply Join; left; apply Own,Equal.
Qed.
Theorem write_tagged_slot_effect pred nl rho check upd code before index tags s w event log Q final old_address T content owned borrowed after :
 models pred nl rho s w ->tagged_access_model pred rho w tags owned borrowed ->
 nth_error tags index=Some(true,Storage(Cell old_address T content)) ->
 (forall out_tags,preserves_log(Q out_tags)) ->
 write_tagged_slot_cps pred check upd code before index tags s event log Q=(true,final) ->log_valid pred nl final ->
 concrete_write w(denote rho(write_address event))(write_type event)(denote rho(write_value event))after ->
 protected_call_effect w borrowed after.
Proof.
 intros Model Access Selected Keep Run Valid Write.
 eapply owned_concrete_write_effect; [exact(proj1(proj2(proj2 Access)))| | |exact Write].
 - intros a H; apply(proj2(proj2(proj2 Access))); right; exact H.
 - eapply write_tagged_slot_owned; eassumption.
Qed.
