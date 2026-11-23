From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadSourceAssertions NLFootprintSupport MemoryFrame HybridCallBoundary TemplateCall
 PartitionedSourceProgram PartitionedSourcePartialContract ProjectedSourceAssertions RestrictedWorldSteps ProjectedCallRelation ProgramExec ProgramContractReady.
From HybridQCP Require Import RestrictedProgramSimulation.
Import ListNotations.
Set Implicit Arguments.
Theorem source_contracts_preserve_projected_frame pred nl demand specs impl pre frame :
 predicates_local pred ->nl_demand_sound nl demand ->
 (forall fn,source_partial_contract pred nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 (forall fn args small,pre fn args small ->exists rho logical,subperm logical(wperm small) /\
 read_source_meaning pred(supported_nl nl demand(wperm small))rho args small(ps_requires(specs fn))logical) ->
 (forall fn args small full,frame_restricted_world frame small full ->pre fn args small ->subperm frame(ps_private(specs fn)args full)) ->
 forall fn args small full value after,frame_restricted_world frame small full ->pre fn args small ->impl fn args full value after ->subperm frame(wperm after).
Proof.
 intros Local Demand Contracts Source Protected fn args small full value after Rel Pre Actual.
 destruct(Source fn args small Pre)as[rho[logical[Sub Meaning]]].
 destruct(@restricted_source_precondition(ps_requires(specs fn))pred nl demand rho args small full logical frame Local Demand Rel Sub Meaning)as[FullPre FullSub].
 destruct(Contracts fn rho args full logical FullSub FullPre value after Actual)as[returned[Effect Rest]].
 intros a Own; apply(protected_permission Effect); apply(Protected fn args small full Rel Pre),Own.
Qed.
Corollary source_contracts_project_program pred nl demand specs impl pre frame rho :
 predicates_local pred ->nl_demand_sound nl demand ->
 (forall fn,source_partial_contract pred nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 (forall fn args small,pre fn args small ->exists valuation logical,subperm logical(wperm small) /\
 read_source_meaning pred(supported_nl nl demand(wperm small))valuation args small(ps_requires(specs fn))logical) ->
 (forall fn args small full,frame_restricted_world frame small full ->pre fn args small ->subperm frame(ps_private(specs fn)args full)) ->
 forall full p after,program_runs impl rho full p after ->forall small,
 frame_restricted_world frame small full ->program_contract_ready pre(frame_projected_returns frame impl)rho small p ->
 exists small_after,program_runs(frame_projected_returns frame impl)rho small p small_after /\frame_restricted_world frame small_after after.
Proof.
 intros Local Demand Contracts Source Protected; apply program_runs_projected.
 eapply source_contracts_preserve_projected_frame; eassumption.
Qed.
