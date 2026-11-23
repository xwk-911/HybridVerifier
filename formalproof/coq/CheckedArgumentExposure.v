From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ProduceCPS PredicateConsume
 QuantifiedSupport ProductionBinders BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure ExposedArgumentFootprint GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.
(* The VC quantifies over actual traces and actual ordinary-heap footprints.
   Reads outside that footprint need no existing storage chunk. *)
Definition argument_exposure_goal pred s env es :=fun rho w=>
 argument_locals_covered(gamma(freeze s))env es /\
 forall owned values reads,heap_meaning pred rho(h(freeze s))(wmem w)owned ->
 argument_reads rho env w es values reads ->trace_addresses_exposed rho(h(freeze s))owned reads.
Definition check_argument_exposure pred s env es loc log(Q:continuation) :=
 let '(out,ll):=addcheck s loc(argument_exposure_goal pred s env es)log in Q out ll.
Lemma check_argument_exposure_keeps pred s env es loc log Q :preserves_log Q ->forall v,In v log ->
 In v(snd(check_argument_exposure pred s env es loc log Q)).
Proof. intros Keep v Member; apply Keep; cbn; auto. Qed.
Theorem check_argument_exposure_sound pred nl rho s w env es loc log Q final :
 models pred nl rho s w ->preserves_log Q ->check_argument_exposure pred s env es loc log Q=(true,final) ->
 log_valid pred nl final ->exists out ll,freeze out=freeze s /\argument_exposure_goal pred s env es rho w /\
 Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
 intros Model Keep Run Valid.
 set(out:=fst(addcheck s loc(argument_exposure_goal pred s env es)log)).
 set(ll:=snd(addcheck s loc(argument_exposure_goal pred s env es)log)).
 assert(Q out ll=(true,final))as Step by exact Run.
 pose proof(@continuation_input_valid pred nl Q out ll final Keep Step Valid)as Input.
 exists out,ll; split; [reflexivity|]. split; [|auto].
 exact(@addcheck_log_requires_frozen_goal pred nl s loc(argument_exposure_goal pred s env es)log Input rho w Model).
Qed.
Theorem checked_arguments_exact pred nl rho check s w env es start owned values reads loc log Q final :
 symcheck_sound check ->models pred nl rho s w ->bounded_state start s ->below start(terms_vars env) ->below start(arguments_vars es) ->
 heap_meaning pred rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->argument_reads rho env w es values reads ->
 preserves_log Q ->check_argument_exposure pred s env es loc log Q=(true,final) ->log_valid pred nl final ->
 exists out ll rho' path,freeze out=freeze s /\Q out ll=(true,final) /\log_valid pred nl ll /\
 agrees_below start rho rho' /\In path(expand_refining_arguments check out env es start) /\refined_arguments_hold rho' path /\
 models pred nl rho'(refined_context path)w /\terms_denote rho'(refined_arguments path)=values /\
 heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)(trace_footprint owned reads) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))reads.
Proof.
 intros Sound Model Bound Env Vars Heap Sub Trace Keep Run Valid.
 destruct(@check_argument_exposure_sound pred nl rho s w env es loc log Q final Model Keep Run Valid)
 as[out[ll[Freeze[[Locals Coverage][Step Input]]]]].
 destruct(@refining_arguments_exposed_footprint es pred nl rho check out w env start values reads owned Sound
  ltac:(unfold models; rewrite Freeze; exact Model)ltac:(unfold bounded_state; rewrite Freeze; exact Bound)Env Vars
  ltac:(rewrite Freeze; exact(Coverage owned values reads Heap Trace))ltac:(rewrite Freeze; exact Locals)Trace
  ltac:(rewrite Freeze; exact Heap)Sub)as[rho'[path[Agree[Member Rest]]]].
 exists out,ll,rho',path; split; [exact Freeze|]. split; [exact Step|]. split; [exact Input|].
 split; [exact Agree|]. split; [exact Member|exact Rest].
Qed.
Lemma storage_arguments_exposure pred s env es :Forall storage_resource(h(freeze s)) ->
 argument_locals_covered(gamma(freeze s))env es ->forall rho w,argument_exposure_goal pred s env es rho w.
Proof.
 intros Shape Locals rho w; split; [exact Locals|]. intros owned values reads Heap Trace a Member Own.
 exact(@storage_heap_owns_cell pred rho(h(freeze s))(wmem w)owned a Shape Heap Own).
Qed.
