From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ProduceCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders ReadAddressExposure ExactLoadFootprint.
Import ListNotations.
Set Implicit Arguments.
Definition storage_exposure_goal s addresses :=fun rho (_:world)=>
 trace_addresses_visible rho(h(freeze s))(terms_denote rho addresses).
Definition check_storage_exposure s addresses loc log (Q:continuation) :=
 let '(out,ll):=addcheck s loc(storage_exposure_goal s addresses)log in Q out ll.
Lemma check_storage_exposure_keeps s addresses loc log Q :preserves_log Q ->forall v,In v log ->
 In v(snd(check_storage_exposure s addresses loc log Q)).
Proof. intros Keep v Member; apply Keep; cbn; auto. Qed.
Theorem check_storage_exposure_sound pred nl rho s w addresses loc log Q final :
 models pred nl rho s w ->preserves_log Q ->check_storage_exposure s addresses loc log Q=(true,final) ->
 log_valid pred nl final ->exists out ll,freeze out=freeze s /\
 trace_addresses_visible rho(h(freeze s))(terms_denote rho addresses) /\
 Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
 intros Model Keep Run Valid.
 set(out:=fst(addcheck s loc(storage_exposure_goal s addresses)log)).
 set(ll:=snd(addcheck s loc(storage_exposure_goal s addresses)log)).
 assert(Q out ll=(true,final))as Step by exact Run.
 pose proof(@continuation_input_valid pred nl Q out ll final Keep Step Valid)as Input.
 exists out,ll; split; [reflexivity|]. split; [|auto].
 exact(@addcheck_log_requires_frozen_goal pred nl s loc(storage_exposure_goal s addresses)log Input rho w Model).
Qed.
Lemma visible_addresses_expose rho hs old addresses :trace_addresses_visible rho hs addresses ->
 trace_addresses_exposed rho hs old addresses.
Proof. intros Visible a Member Own; unfold trace_addresses_visible in Visible; rewrite Forall_forall in Visible; exact(Visible a Member). Qed.
Theorem checked_exposure_load_exact pred nl rho check s w a T start value owned loc log Q final :
 symcheck_sound check ->models pred nl rho s w ->bounded_state start s ->below start(term_vars a) ->
 heap_meaning pred rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 wperm w(denote rho a) ->denote rho a<>0 ->wmem w(denote rho a)=Some(T,Some value) ->
 preserves_log Q ->check_storage_exposure s[a]loc log Q=(true,final) ->log_valid pred nl final ->
 exists out ll,freeze out=freeze s /\Q out ll=(true,final) /\log_valid pred nl ll /\
 exact_load_run pred nl rho check out w a T start value owned.
Proof.
 intros Sound Model Bound Address Heap Sub Own NZ Read Keep Run Valid.
 destruct(@check_storage_exposure_sound pred nl rho s w[a]loc log Q final Model Keep Run Valid)
 as[out[ll[Freeze[Visible[Step Input]]]]].
 exists out,ll; split; [exact Freeze|]. split; [exact Step|]. split; [exact Input|].
 apply exposed_load_exact; try assumption.
 - unfold models; rewrite Freeze; exact Model.
 - unfold bounded_state; rewrite Freeze; exact Bound.
 - rewrite Freeze; exact Heap.
 - rewrite Freeze; apply trace_exposure_load,visible_addresses_expose; exact Visible.
Qed.
