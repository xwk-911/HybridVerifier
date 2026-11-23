From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS MemoryFrame ReturnCall TemplateCall NLFootprintSupport ProjectedCallRelation.
From HybridQCP Require Import ProjectedUpdaterSupport CheckedCacheSupport.
Import ListNotations.
Set Implicit Arguments.
Definition checked_projected_update demand upd code before event out log Q :=
 check_cache_support demand before(call_location event)log(fun _ before_log=>
 check_cache_support demand(update_call upd code before event out)(call_location event)before_log Q).
Lemma checked_projected_update_keeps demand upd code before event out log Q :preserves_log Q ->forall v,In v log ->
 In v(snd(checked_projected_update demand upd code before event out log Q)).
Proof.
 intros Keep; apply check_cache_support_keeps; intros st ll v Member; apply check_cache_support_keeps; assumption.
Qed.
Theorem checked_projected_update_sound pred nl demand impl upd frame code before event out rho small middle written log Q final :
 predicates_local pred ->nl_demand_sound nl demand ->call_updater_sound pred nl(interpreted_call impl)upd ->
 models pred nl rho before small ->interpreted_call(frame_projected_returns frame impl)rho event small middle ->
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))written ->
 symbolic_models pred rho(freeze out)written ->preserves_log Q ->
 checked_projected_update demand upd code before event out log Q=(true,final) ->log_valid pred nl final ->
 models pred nl rho(update_call upd code before event out)written /\
 nl_atoms_supported demand rho written(upd code before event out) /\
 exists logs,Q(update_call upd code before event out)logs=(true,final) /\log_valid pred nl logs.
Proof.
 intros Local Demand Update Before Call Write After Keep Run Valid.
 assert(symbolic_models pred rho(freeze before)small)as SymbolicBefore.
 { destruct Before as[A[B[C[D E]]]]; split; [exact A|]. split; [exact B|]. split; assumption. }
 assert(nl_atoms_supported demand rho small(eta(freeze before)))as BeforeSupport.
 { eapply(@checked_cache_support_reflects pred nl demand before(call_location event)log
   (fun _ before_log=>check_cache_support demand(update_call upd code before event out)(call_location event)before_log Q)final rho small).
   - exact SymbolicBefore.
   - intros st ll v Member; apply check_cache_support_keeps; assumption.
   - exact Run.
   - exact Valid. }
 set(before_log:=snd(addcheck(with_eta before[])(call_location event)(fun rho w=>nl_atoms_supported demand rho w(eta(freeze before)))log)).
 set(updated:=update_call upd code before event out).
 change(check_cache_support demand updated(call_location event)before_log Q=(true,final))in Run.
 assert(symbolic_models pred rho(freeze updated)written)as SymbolicUpdated by exact After.
 pose proof(@checked_cache_support_reflects pred nl demand updated(call_location event)before_log Q final rho written SymbolicUpdated Keep Run Valid)as Support.
 change(nl_atoms_supported demand rho written(upd code before event out))in Support.
 split.
 - apply reattach_updated_nl; [exact After|].
   eapply projected_call_updater_case; eassumption.
 - split; [exact Support|].
   set(logs:=snd(addcheck(with_eta updated[])(call_location event)(fun rho w=>nl_atoms_supported demand rho w(eta(freeze updated)))before_log)).
   exists logs; change(Q updated logs=(true,final))in Run; split; [exact Run|].
   eapply valid_sublog; [|exact Valid]. intros vc Member; pose proof(Keep updated logs vc Member)as Kept; rewrite Run in Kept; exact Kept.
Qed.
