From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame ReadSourceAssertions SourceValueReadTrace SourceEntryWorldTransfer NLFootprintSupport.
From HybridQCP Require Import RestrictedWorldSteps SourceTraceWorldTransfer.
Import ListNotations.
Set Implicit Arguments.
Theorem restricted_source_precondition f pred nl demand rho values small full logical frame :
 predicates_local pred ->nl_demand_sound nl demand ->frame_restricted_world frame small full ->
 subperm logical(wperm small) ->read_source_meaning pred(supported_nl nl demand(wperm small))rho values small f logical ->
 read_source_meaning pred nl rho values full f logical /\subperm logical(wperm full).
Proof.
 intros Local Demand Rel Sub Meaning; destruct Rel as[Frame Mem Env Perm]; split.
 - eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Meaning].
   split; [intros a Own; exact(proj1(proj1(Perm a)Own))|]. split; [intros a Own; apply Mem|].
   intros x Member a Binding; rewrite <-Env; exact Binding.
 - intros a Own; exact(proj1(proj1(Perm a)(Sub a Own))).
Qed.
Theorem restricted_source_postcondition f pred nl demand rho values small full returned reads frame protected retained :
 predicates_local pred ->nl_demand_sound nl demand ->frame_restricted_world frame small full ->
 source_value_trace pred(supported_nl nl demand(wperm small))rho values full f returned reads ->Forall(wperm small)reads ->
 subperm returned(wperm full) ->disjoint returned frame ->disjoint returned protected ->subperm retained protected ->
 read_source_meaning pred nl rho values small f returned /\subperm returned(wperm small) /\disjoint returned retained.
Proof.
 intros Local Demand Rel Trace Reads Sub ApartFrame ApartProtected Include; destruct Rel as[Frame Mem Env Perm]; split.
 - eapply source_value_trace_erases.
   eapply source_value_trace_transfer; [exact Local|exact Demand| | | |exact Trace|exact Reads].
   + intro a; symmetry; apply Mem.
   + symmetry; exact Env.
   + intros a Own; exact(proj1(proj1(Perm a)Own)).
 - split.
   + intros a Own; apply Perm; split; [apply Sub,Own|exact(ApartFrame a Own)].
   + intros a Own InRetained; apply(ApartProtected a Own),Include,InRetained.
Qed.
