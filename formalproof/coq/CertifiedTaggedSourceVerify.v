From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
 PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame TemplateCall SourceCall ProgramExec
 HybridContracts HybridProgram HybridWellFormed DeclarationCPS FiniteExecution ScopedSoundness
 StructuredProgram StructuredEffects StructuredPrefixAnalysis StructuredComposition MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
 MixedProgram MixedTree MixedTreeSoundness MixedVerify RefiningLoad RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases AutomaticSeededSource AutomaticSeededConsume AutomaticSeededEvidence SourceAssertionWellFormed ReadSourceVerify SourceExposureCoverage ExposedSourceCPS.
From HybridQCP Require Import RecursiveReadPredicates ReadPredicateDeclarations CertifiedTaggedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Definition tagged_read_function_postcheck fuel table nl cert check f next out log :=
 consume_tagged_source_exit fuel check table nl cert (fun _=>true) out [] (read_function_ensure f) next 0 log(fun _ ll=>(true,ll)).
Definition tagged_read_verify_after_pre fuel table nl cert check wu cu du lu specs code config initial f next pre log :=
 let '(wellformed,checked_log):=well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log(fun _ _ ll=>(true,ll))in
 let '(executed,final_log):=exec_mixed_tree (recursive_read_predicates check table nl) nl cert check wu cu du lu specs code config pre(read_function_body f)next checked_log
 (tagged_read_function_postcheck fuel table nl cert check f)in(wellformed && executed,final_log).
Definition tagged_read_verify_function_raw fuel table nl cert check wu cu du lu specs code config initial f n log :=
 well_formed_seeded_source check initial[](read_function_require f)n log
 (tagged_read_verify_after_pre fuel table nl cert check wu cu du lu specs code config initial f).
Definition tagged_read_verify_function fuel table nl cert check wu cu du lu specs code config initial f n checker :=
 let '(res,log):=tagged_read_verify_function_raw fuel table nl cert check wu cu du lu specs code config(State(freeze initial)[])f n[]in
 res && forallb checker log.
Lemma tagged_read_function_postcheck_keeps fuel table nl cert check f next :preserves_log(tagged_read_function_postcheck fuel table nl cert check f next).
Proof. intros out log vc Member; apply consume_tagged_source_exit_keeps; [intros st ll v H; exact H|exact Member]. Qed.
Lemma tagged_read_verify_after_pre_keeps fuel table nl cert check wu cu du lu specs code config initial f next :
 preserves_log(tagged_read_verify_after_pre fuel table nl cert check wu cu du lu specs code config initial f next).
Proof.
 intros pre log vc Member; unfold tagged_read_verify_after_pre.
 pose proof(@well_formed_seeded_source_keeps check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log
 (fun _ _ ll=>(true,ll))ltac:(intros n s ll v H; exact H)vc Member)as Kept.
 destruct(well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log(fun _ _ ll=>(true,ll)))as[b ll].
 cbn in Kept; pose proof(@exec_mixed_tree_keeps_log(read_function_body f)(recursive_read_predicates check table nl) nl cert check wu cu du lu specs code config pre next ll
 (tagged_read_function_postcheck fuel table nl cert check f)(tagged_read_function_postcheck_keeps fuel table nl cert check f)vc Kept)as KeptBody.
 destruct(exec_mixed_tree (recursive_read_predicates check table nl) nl cert check wu cu du lu specs code config pre(read_function_body f)next ll(tagged_read_function_postcheck fuel table nl cert check f)); exact KeptBody.
Qed.
Lemma tagged_read_verify_function_raw_keeps fuel table nl cert check wu cu du lu specs code config initial f n log vc :
 In vc log ->In vc(snd(tagged_read_verify_function_raw fuel table nl cert check wu cu du lu specs code config initial f n log)).
Proof. apply well_formed_seeded_source_keeps; apply tagged_read_verify_after_pre_keeps. Qed.
Theorem tagged_read_verify_function_exposed_raw_sound fuel table nl specs impl rho cert check wu cu du lu code config initial f n log final w po pc :
 mixed_tree_interfaces (recursive_read_predicates check table nl) nl cert check wu cu du lu specs impl ->mixed_tree_resources (recursive_read_predicates check table nl) nl specs impl check config(read_function_body f) ->
 models (recursive_read_predicates check table nl) nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->below n(read_function_vars specs f) ->finite_world w ->
 read_formula_scoped 0(read_function_require f) ->source_exposure_coverage (recursive_read_predicates check table nl) nl initial[](read_function_require f)n ->
 heap_meaning (recursive_read_predicates check table nl) rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
 read_source_meaning (recursive_read_predicates check table nl) nl rho[]w(read_function_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
 tagged_read_verify_function_raw fuel table nl cert check wu cu du lu specs code config initial f n log=(true,final) ->log_valid (recursive_read_predicates check table nl) nl final ->
 read_source_function_correct (recursive_read_predicates check table nl) nl impl rho w f.
Proof.
 intros Interfaces Resources Model Wf Bound Vars Fin Scope Coverage Heap Subo Pre Subc Separate Run Valid.
 unfold read_function_vars in Vars; apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bpost Bbody].
 pose proof(mixed_tree_base_interfaces Interfaces)as Base.
 destruct(@well_formed_exposed_source_sound (recursive_read_predicates check table nl) nl rho check initial w[](read_function_require f)n pc po log
 (tagged_read_verify_after_pre fuel table nl cert check wu cu du lu specs code config initial f)final
 (mixed_program_solver Base)Model Wf Bound ltac:(intros x F; contradiction)Bpre Scope Coverage Pre Heap Subo Subc Separate
 (tagged_read_verify_after_pre_keeps fuel table nl cert check wu cu du lu specs code config initial f)Run Valid)
 as[rho1[next[pre[pout[owned[ll[lf[Agree[Le[Bprestate[Mpre[Wpre[Hpre[Jpre[Next[Vl Vf]]]]]]]]]]]]]]]].
 unfold tagged_read_verify_after_pre in Next.
 destruct(well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next ll(fun _ _ logs=>(true,logs)))as[wf_ok check_log]eqn:EnsureCheck.
 destruct(exec_mixed_tree (recursive_read_predicates check table nl) nl cert check wu cu du lu specs code config pre(read_function_body f)next check_log(tagged_read_function_postcheck fuel table nl cert check f))
 as[exec_ok body_log]eqn:BodyRun.
 injection Next as Result Logs; subst lf; apply andb_true_iff in Result as[WfOk ExecOk]; subst wf_ok exec_ok.
 pose proof(@exec_mixed_tree_sound(read_function_body f)(recursive_read_predicates check table nl) nl impl cert check wu cu du lu specs code config pre w rho1 next check_log
 (tagged_read_function_postcheck fuel table nl cert check f)body_log Interfaces Resources Mpre Wpre Bprestate(@below_mono n next _ Le Bbody)Fin
 (tagged_read_function_postcheck_keeps fuel table nl cert check f)BodyRun Vf)as Body.
 pose proof(@mixed_tree_result_rebase specs (recursive_read_predicates check table nl) nl impl rho rho1 w n next(read_function_body f)(tagged_read_function_postcheck fuel table nl cert check f)
 Agree Le Bbody Body)as[Safe All].
 split; [exact Safe|]. intros after Actual; split.
 - exact(@mixed_tree_finite impl rho w(read_function_body f)after(mixed_tree_finite_calls Interfaces)Actual Fin).
 - destruct(All after Actual)as[rho2[last[out[logs[finished[A2[Le2[Mout[Wout[Bout[Checked[Vlogs Vfinished]]]]]]]]]]]].
   destruct(@consume_tagged_source_exit_reflects fuel check table nl cert (fun _=>true) out [] (read_function_ensure f) last 0
   logs(fun _ ll=>(true,ll))finished rho2 after
   (mixed_program_solver Base)Mout Bout ltac:(intros x F; contradiction)(@below_mono n last _ Le2 Bpost)
   ltac:(intros st remaining v H; exact H)Checked Vfinished)as(logical_owned & SubPost & Post).
   exists logical_owned; split; [exact SubPost|].
   apply(@read_source_agree(read_function_ensure f)(recursive_read_predicates check table nl) nl rho rho2[]after logical_owned(bounded_agreement Bpost A2)); exact Post.
Qed.
Theorem tagged_read_verify_function_exposed_sound fuel table nl specs impl rho cert check wu cu du lu code config initial f n checker w po pc :
 mixed_tree_interfaces (recursive_read_predicates check table nl) nl cert check wu cu du lu specs impl ->checker_sound (recursive_read_predicates check table nl) nl checker ->
 mixed_tree_resources (recursive_read_predicates check table nl) nl specs impl check config(read_function_body f) ->
 models (recursive_read_predicates check table nl) nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->below n(read_function_vars specs f) ->finite_world w ->
 read_formula_scoped 0(read_function_require f) ->source_exposure_coverage (recursive_read_predicates check table nl) nl initial[](read_function_require f)n ->
 heap_meaning (recursive_read_predicates check table nl) rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
 read_source_meaning (recursive_read_predicates check table nl) nl rho[]w(read_function_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
 tagged_read_verify_function fuel table nl cert check wu cu du lu specs code config initial f n checker=true ->read_source_function_correct (recursive_read_predicates check table nl) nl impl rho w f.
Proof.
 intros Interfaces Checker Resources Model Wf Bound Vars Fin Scope Coverage Heap Subo Pre Subc Separate Accepted.
 unfold tagged_read_verify_function in Accepted.
 destruct(tagged_read_verify_function_raw fuel table nl cert check wu cu du lu specs code config(State(freeze initial)[])f n[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply(@tagged_read_verify_function_exposed_raw_sound fuel table nl specs impl rho cert check wu cu du lu code config(State(freeze initial)[])f n[]log w po pc); try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
