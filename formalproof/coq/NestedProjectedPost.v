From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame ReadSourceAssertions
 NLFootprintSupport SourceEntryWorldTransfer RestrictedWorldSteps.
Set Implicit Arguments.
Theorem nested_restriction_extension outer inner witness target full :
 subperm outer inner ->frame_restricted_world inner witness full ->frame_restricted_world outer target full ->
 subperm(wperm witness)(wperm target) /\(forall a,wmem witness a=wmem target a) /\wenv witness=wenv target.
Proof.
 intros Include Inner Outer; split.
 - intros a Own; apply(restricted_permissions Outer a).
   destruct(proj1(restricted_permissions Inner a)Own)as[Full Away]; split; [exact Full|].
   intro Out; apply Away,Include,Out.
 - split.
   + intro a; rewrite(restricted_memory Inner a),(restricted_memory Outer a); reflexivity.
   + rewrite(restricted_environment Inner),(restricted_environment Outer); reflexivity.
Qed.
Theorem supported_post_nested_projection f pred nl demand rho values witness target full owned outer inner :
 predicates_local pred ->nl_demand_sound nl demand ->subperm outer inner ->
 frame_restricted_world inner witness full ->frame_restricted_world outer target full ->
 subperm owned(wperm witness) ->
 read_source_meaning pred(supported_nl nl demand(wperm witness))rho values witness f owned ->
 read_source_meaning pred nl rho values target f owned /\subperm owned(wperm target) /\disjoint owned inner.
Proof.
 intros Local Demand Include Inner Outer Sub Meaning.
 destruct(nested_restriction_extension Include Inner Outer)as[Permissions[Mem Env]].
 split.
 - eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Meaning].
   split; [exact Permissions|]. split; [intros a Own; apply Mem|].
   intros x Member a Binding; rewrite <-Env; exact Binding.
 - split.
   + intros a Own; apply Permissions,Sub,Own.
   + intros a Own; exact(proj2(proj1(restricted_permissions Inner a)(Sub a Own))).
Qed.
