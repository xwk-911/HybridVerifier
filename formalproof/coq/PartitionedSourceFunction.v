From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
From HybridQCP Require Import PartitionedSourceProgram.
From HybridQCP Require Import MixedVerify.
From HybridQCP Require Import TaggedSourceWellFormed.
Import ListNotations.
Set Implicit Arguments.
Record partitioned_source_function := PartitionedSourceFunction {
 source_requires : read_formula;
 source_ensures : read_formula;
 source_body : program
}.
Definition partitioned_function_vars specs f :=read_formula_vars(source_requires f) ++
 partitioned_program_vars specs(source_body f) ++read_formula_vars(source_ensures f).
Definition partitioned_function_post fuel canonical table nl cert f next out log :=
 consume_tagged_source_exit fuel canonical table nl cert(fun _=>true)out[](source_ensures f)next 0 log(fun _ ll=>(true,ll)).
Definition verify_partitioned_after_pre fuel canonical check table nl cert wu cu specs code initial f next pre log :=
 let '(wellformed,checked_log):=well_formed_tagged_source fuel canonical check table nl
 (mixed_ensure_check_base initial pre)[](source_ensures f)next 0 log(fun _ _ ll=>(true,ll))in
 let '(executed,final_log):=exec_partitioned_program fuel canonical table nl cert check wu cu specs code pre(source_body f)next checked_log
 (partitioned_function_post fuel canonical table nl cert f)in(wellformed && executed,final_log).
Definition verify_partitioned_function_raw fuel canonical check table nl cert wu cu specs code initial f n log :=
 well_formed_tagged_source fuel canonical check table nl initial[](source_requires f)n 0 log
 (verify_partitioned_after_pre fuel canonical check table nl cert wu cu specs code initial f).
Definition verify_partitioned_function fuel canonical check table nl cert wu cu specs code initial f n checker :=
 let '(ok,log):=verify_partitioned_function_raw fuel canonical check table nl cert wu cu specs code(State(freeze initial)[])f n[] in
 ok && forallb checker log.
Definition partitioned_function_correct pred nl impl rho w f :=
 program_safe impl rho w(source_body f) /\
 (exists after,program_runs impl rho w(source_body f)after) /\
 forall after,program_runs impl rho w(source_body f)after ->
 exists owned,subperm owned(wperm after) /\read_source_meaning pred nl rho[]after(source_ensures f)owned.
Lemma partitioned_function_post_keeps fuel canonical table nl cert f next :
 preserves_log(partitioned_function_post fuel canonical table nl cert f next).
Proof. intros out log v H; apply consume_tagged_source_exit_keeps; [intros s ll u Hu; exact Hu|exact H]. Qed.
Lemma verify_partitioned_after_pre_keeps fuel canonical check table nl cert wu cu specs code initial f next :
 preserves_log(verify_partitioned_after_pre fuel canonical check table nl cert wu cu specs code initial f next).
Proof.
 intros pre log v Member; unfold verify_partitioned_after_pre.
 pose proof(@well_formed_tagged_source_keeps fuel canonical check table nl(mixed_ensure_check_base initial pre)[](source_ensures f)next 0 log
 (fun _ _ ll=>(true,ll))ltac:(intros n s ll u H; exact H)v Member)as Kept.
 destruct(well_formed_tagged_source fuel canonical check table nl(mixed_ensure_check_base initial pre)[](source_ensures f)next 0 log
 (fun _ _ ll=>(true,ll)))as[ok ll].
 cbn in Kept; pose proof(@exec_partitioned_program_keeps_log fuel canonical table(source_body f)nl cert check wu cu specs code pre next ll
 (partitioned_function_post fuel canonical table nl cert f)(partitioned_function_post_keeps fuel canonical table nl cert f)v Kept)as BodyKeep.
 destruct(exec_partitioned_program fuel canonical table nl cert check wu cu specs code pre(source_body f)next ll
 (partitioned_function_post fuel canonical table nl cert f)); exact BodyKeep.
Qed.
Lemma verify_partitioned_function_keeps fuel canonical check table nl cert wu cu specs code initial f n log :
 forall v,In v log ->In v(snd(verify_partitioned_function_raw fuel canonical check table nl cert wu cu specs code initial f n log)).
Proof. apply well_formed_tagged_source_keeps; apply verify_partitioned_after_pre_keeps. Qed.
Lemma verify_partitioned_after_pre_checks_ensure fuel canonical check table nl cert wu cu specs code initial f next pre log final :
 verify_partitioned_after_pre fuel canonical check table nl cert wu cu specs code initial f next pre log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists checked_log,
 well_formed_tagged_source fuel canonical check table nl(mixed_ensure_check_base initial pre)[](source_ensures f)next 0 log
 (fun _ _ ll=>(true,ll))=(true,checked_log) /\
 log_valid(recursive_read_predicates canonical table nl)nl checked_log.
Proof.
 unfold verify_partitioned_after_pre; intros Run Valid.
 destruct(well_formed_tagged_source fuel canonical check table nl(mixed_ensure_check_base initial pre)[](source_ensures f)next 0 log
 (fun _ _ ll=>(true,ll)))as[wellformed checked_log]eqn:Check.
 destruct(exec_partitioned_program fuel canonical table nl cert check wu cu specs code pre(source_body f)next checked_log
 (partitioned_function_post fuel canonical table nl cert f))as[executed final_log]eqn:Body.
 injection Run as Accepted Eq; subst final_log; apply andb_true_iff in Accepted as[-> ->].
 exists checked_log; split; [reflexivity|].
 eapply valid_sublog; [|exact Valid]; intros v H.
 pose proof(@exec_partitioned_program_keeps_log fuel canonical table(source_body f)nl cert check wu cu specs code pre next checked_log
 (partitioned_function_post fuel canonical table nl cert f)(partitioned_function_post_keeps fuel canonical table nl cert f)v H)as Kept.
 rewrite Body in Kept; exact Kept.
Qed.
Theorem verify_partitioned_function_raw_sound fuel canonical check table nl cert wu cu specs code initial f n log final demand checker impl rho w private logical :
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(partitioned_function_vars specs f) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w(source_requires f)logical ->subperm logical(wperm w) ->disjoint logical private ->
 verify_partitioned_function_raw fuel canonical check table nl cert wu cu specs code initial f n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 partitioned_function_correct(recursive_read_predicates canonical table nl)nl impl rho w f.
Proof.
 intros Interfaces Model Wf Bound Vars Private SubPrivate Pre SubLogical Apart Run Valid.
 pose proof Interfaces as[Checker Canonical Sound Local Demand Declarations Coverage Policy WU WS CU CS Contracts Selectors].
 unfold partitioned_function_vars in Vars; apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bbody Bpost].
 destruct(@well_formed_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho initial w[](source_requires f)n logical private 0 log
 (verify_partitioned_after_pre fuel canonical check table nl cert wu cu specs code initial f)final Model Wf Bound
 ltac:(intros x F; contradiction)Bpre Pre Private SubPrivate SubLogical Apart
 (verify_partitioned_after_pre_keeps fuel canonical check table nl cert wu cu specs code initial f)Run Valid)
 as(rho1 & next & pre & logs & done & Agree & Le & Bstate & Mpre & Wpre & Next & Vlogs & Vdone).
 unfold verify_partitioned_after_pre in Next.
 destruct(well_formed_tagged_source fuel canonical check table nl(mixed_ensure_check_base initial pre)[](source_ensures f)next 0 logs
 (fun _ _ ll=>(true,ll)))as[wellformed checked_log]eqn:EnsureCheck.
 destruct(exec_partitioned_program fuel canonical table nl cert check wu cu specs code pre(source_body f)next checked_log
 (partitioned_function_post fuel canonical table nl cert f))as[executed final_log]eqn:BodyRun.
 injection Next as Accepted Eq; subst done; apply andb_true_iff in Accepted as[-> ->].
 pose proof(@exec_partitioned_program_sound fuel canonical table(source_body f)nl impl cert check wu cu specs code pre w rho1 next checked_log
 (partitioned_function_post fuel canonical table nl cert f)final_log demand checker Interfaces Mpre Wpre Bstate
 (@below_mono n next _ Le Bbody)(partitioned_function_post_keeps fuel canonical table nl cert f)BodyRun Vdone)as Body.
 pose proof(@partitioned_result_rebase canonical table specs nl impl rho rho1 w n next(source_body f)
 (partitioned_function_post fuel canonical table nl cert f)Agree Le Bbody Body)as[Safe All].
 split; [exact Safe|]; split; [apply program_safe_has_run,Safe|].
 intros after Actual.
 destruct(All after Actual)as(rho2 & last & out & ll & lf & A2 & Le2 & Mout & Wout & Bout & Checked & VL & VF).
 destruct(@consume_tagged_source_exit_reflects fuel canonical table nl cert(fun _=>true)out[](source_ensures f)last 0 ll
 (fun _ remaining=>(true,remaining))lf rho2 after Canonical Mout Bout ltac:(intros x F; contradiction)
 (@below_mono n last _ Le2 Bpost)ltac:(intros st remaining v H; exact H)Checked VF)as(owned & Sub & Post).
 exists owned; split; [exact Sub|].
 apply(@read_source_agree(source_ensures f)(recursive_read_predicates canonical table nl)nl rho rho2[]after owned
 (bounded_agreement Bpost A2)); exact Post.
Qed.
Theorem verify_partitioned_function_sound fuel canonical check table nl cert wu cu specs code initial f n demand checker impl rho w private logical :
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 models(recursive_read_predicates canonical table nl)nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(partitioned_function_vars specs f) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze initial))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w(source_requires f)logical ->subperm logical(wperm w) ->disjoint logical private ->
 verify_partitioned_function fuel canonical check table nl cert wu cu specs code initial f n checker=true ->
 partitioned_function_correct(recursive_read_predicates canonical table nl)nl impl rho w f.
Proof.
 intros Interfaces Model Wf Bound Vars Private SubPrivate Pre SubLogical Apart Accepted.
 unfold verify_partitioned_function in Accepted.
 destruct(verify_partitioned_function_raw fuel canonical check table nl cert wu cu specs code(State(freeze initial)[])f n[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply(@verify_partitioned_function_raw_sound fuel canonical check table nl cert wu cu specs code(State(freeze initial)[])f n[]log demand checker impl rho w private logical); try eassumption.
 eapply accepted_log_valid; [exact(source_program_checker Interfaces)|exact Accepted].
Qed.
