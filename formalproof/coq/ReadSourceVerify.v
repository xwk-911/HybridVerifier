From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
 PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame TemplateCall SourceCall ProgramExec
 HybridContracts HybridProgram HybridWellFormed DeclarationCPS FiniteExecution ScopedSoundness
 StructuredProgram StructuredEffects StructuredPrefixAnalysis StructuredComposition MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
 MixedProgram MixedTree MixedTreeSoundness MixedVerify RefiningLoad RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases AutomaticSeededSource AutomaticSeededConsume AutomaticSeededEvidence SourceAssertionWellFormed.
Import ListNotations.
Set Implicit Arguments.
Record source_assertion_match :=SourceAssertionMatch {
 source_case_choice:nat; source_path_choice:nat; source_witnesses:list term; source_plan:match_plan
}.
Record read_source_function :=ReadSourceFunction {
 read_function_require:read_formula;
 read_function_ensure:read_formula;
 read_function_body:mixed_statement;
 read_function_match:state->nat->source_assertion_match
}.
Definition read_function_vars specs f :=read_formula_vars(read_function_require f)++read_formula_vars(read_function_ensure f)++mixed_tree_vars specs(read_function_body f).
(* At a function exit the residual proof heap is disposable. This is not the
   private-preserving call interface: concrete permissions are not changed. *)
Definition read_function_postcheck pred nl cert check f next out log :=
 let choice:=read_function_match f out next in
 consume_seeded_source pred nl cert check 0(clear_ordinary_context out)[](read_function_ensure f)next
 (source_case_choice choice)(source_path_choice choice)(source_witnesses choice)out(source_plan choice)log(fun _ ll=>(true,ll)).
Definition read_verify_after_pre pred nl cert check wu cu du lu specs code config initial f next pre log :=
 let '(wellformed,checked_log):=well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log(fun _ _ ll=>(true,ll))in
 let '(executed,final_log):=exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(read_function_body f)next checked_log
 (read_function_postcheck pred nl cert check f)in(wellformed && executed,final_log).
Definition read_verify_function_raw pred nl cert check wu cu du lu specs code config initial f n log :=
 well_formed_seeded_source check initial[](read_function_require f)n log
 (read_verify_after_pre pred nl cert check wu cu du lu specs code config initial f).
Definition read_verify_function pred nl cert check wu cu du lu specs code config initial f n checker :=
 let '(res,log):=read_verify_function_raw pred nl cert check wu cu du lu specs code config(State(freeze initial)[])f n[]in
 res && forallb checker log.
Lemma read_function_postcheck_keeps pred nl cert check f next :preserves_log(read_function_postcheck pred nl cert check f next).
Proof. intros out log vc Member; apply consume_seeded_source_keeps; [intros st ll v H; exact H|exact Member]. Qed.
Lemma read_verify_after_pre_keeps pred nl cert check wu cu du lu specs code config initial f next :
 preserves_log(read_verify_after_pre pred nl cert check wu cu du lu specs code config initial f next).
Proof.
 intros pre log vc Member; unfold read_verify_after_pre.
 pose proof(@well_formed_seeded_source_keeps check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log
 (fun _ _ ll=>(true,ll))ltac:(intros n s ll v H; exact H)vc Member)as Kept.
 destruct(well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log(fun _ _ ll=>(true,ll)))as[b ll].
 cbn in Kept; pose proof(@exec_mixed_tree_keeps_log(read_function_body f)pred nl cert check wu cu du lu specs code config pre next ll
 (read_function_postcheck pred nl cert check f)(read_function_postcheck_keeps pred nl cert check f)vc Kept)as KeptBody.
 destruct(exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(read_function_body f)next ll(read_function_postcheck pred nl cert check f)); exact KeptBody.
Qed.
Lemma read_verify_function_raw_keeps pred nl cert check wu cu du lu specs code config initial f n log vc :
 In vc log ->In vc(snd(read_verify_function_raw pred nl cert check wu cu du lu specs code config initial f n log)).
Proof. apply well_formed_seeded_source_keeps; apply read_verify_after_pre_keeps. Qed.
Definition read_source_function_correct pred nl impl rho initial f :=
 mixed_tree_safe impl rho initial(read_function_body f) /\
 forall after,mixed_tree_runs impl rho initial(read_function_body f)after ->
 finite_world after /\exists owned,subperm owned(wperm after) /\read_source_meaning pred nl rho[]after(read_function_ensure f)owned.
Theorem read_verify_function_raw_sound pred nl specs impl rho cert check wu cu du lu code config initial f n log final w po pc :
 mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->mixed_tree_resources pred nl specs impl check config(read_function_body f) ->
 models pred nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->below n(read_function_vars specs f) ->finite_world w ->
 read_formula_scoped 0(read_function_require f) ->Forall storage_resource(h(freeze initial)) ->seeded_source_coverage initial[](read_function_require f)n ->
 heap_meaning pred rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
 read_source_meaning pred nl rho[]w(read_function_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
 read_verify_function_raw pred nl cert check wu cu du lu specs code config initial f n log=(true,final) ->log_valid pred nl final ->
 read_source_function_correct pred nl impl rho w f.
Proof.
 intros Interfaces Resources Model Wf Bound Vars Fin Scope Shape Coverage Heap Subo Pre Subc Separate Run Valid.
 unfold read_function_vars in Vars; apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bpost Bbody].
 pose proof(mixed_tree_base_interfaces Interfaces)as Base.
 destruct(@well_formed_seeded_source_sound pred nl rho check initial w[](read_function_require f)n pc po log
 (read_verify_after_pre pred nl cert check wu cu du lu specs code config initial f)final
 (mixed_program_solver Base)Model Wf Bound ltac:(intros x F; contradiction)Bpre Scope Shape Coverage Pre Heap Subo Subc Separate
 (read_verify_after_pre_keeps pred nl cert check wu cu du lu specs code config initial f)Run Valid)
 as[rho1[next[pre[pout[owned[ll[lf[Agree[Le[Bprestate[Mpre[Wpre[Hpre[Jpre[Next[Vl Vf]]]]]]]]]]]]]]]].
 unfold read_verify_after_pre in Next.
 destruct(well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next ll(fun _ _ logs=>(true,logs)))as[wf_ok check_log]eqn:EnsureCheck.
 destruct(exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(read_function_body f)next check_log(read_function_postcheck pred nl cert check f))
 as[exec_ok body_log]eqn:BodyRun.
 injection Next as Result Logs; subst lf; apply andb_true_iff in Result as[WfOk ExecOk]; subst wf_ok exec_ok.
 pose proof(@exec_mixed_tree_sound(read_function_body f)pred nl impl cert check wu cu du lu specs code config pre w rho1 next check_log
 (read_function_postcheck pred nl cert check f)body_log Interfaces Resources Mpre Wpre Bprestate(@below_mono n next _ Le Bbody)Fin
 (read_function_postcheck_keeps pred nl cert check f)BodyRun Vf)as Body.
 pose proof(@mixed_tree_result_rebase specs pred nl impl rho rho1 w n next(read_function_body f)(read_function_postcheck pred nl cert check f)
 Agree Le Bbody Body)as[Safe All].
 split; [exact Safe|]. intros after Actual; split.
 - exact(@mixed_tree_finite impl rho w(read_function_body f)after(mixed_tree_finite_calls Interfaces)Actual Fin).
 - destruct(All after Actual)as[rho2[last[out[logs[finished[A2[Le2[Mout[Wout[Bout[Checked[Vlogs Vfinished]]]]]]]]]]]].
   set(choice:=read_function_match f out last).
   destruct(@consume_seeded_source_reflects pred nl rho2 cert check 0(clear_ordinary_context out)[](read_function_ensure f)last
   (source_case_choice choice)(source_path_choice choice)(source_witnesses choice)out after(source_plan choice)logs(fun _ ll=>(true,ll))finished
   (mixed_program_solver Base)(mixed_program_policy Base)Mout Wout(clear_ordinary_context_model Mout)(clear_ordinary_context_bounded Bout)
   ltac:(intros x F; contradiction)(@below_mono n last _ Le2 Bpost)ltac:(intros st remaining v H; exact H)Checked Vfinished)
   as (full & logical_owned & transferred & residual & l1 & l2 & Closed & SubFull & Post & SubPost & Rest).
   exists logical_owned; split; [exact SubPost|].
   apply(@read_source_agree(read_function_ensure f)pred nl rho rho2[]after logical_owned(bounded_agreement Bpost A2)); exact Post.
Qed.
Theorem read_verify_function_sound pred nl specs impl rho cert check wu cu du lu code config initial f n checker w po pc :
 mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->checker_sound pred nl checker ->
 mixed_tree_resources pred nl specs impl check config(read_function_body f) ->
 models pred nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->below n(read_function_vars specs f) ->finite_world w ->
 read_formula_scoped 0(read_function_require f) ->Forall storage_resource(h(freeze initial)) ->seeded_source_coverage initial[](read_function_require f)n ->
 heap_meaning pred rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
 read_source_meaning pred nl rho[]w(read_function_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
 read_verify_function pred nl cert check wu cu du lu specs code config initial f n checker=true ->read_source_function_correct pred nl impl rho w f.
Proof.
 intros Interfaces Checker Resources Model Wf Bound Vars Fin Scope Shape Coverage Heap Subo Pre Subc Separate Accepted.
 unfold read_verify_function in Accepted.
 destruct(read_verify_function_raw pred nl cert check wu cu du lu specs code config(State(freeze initial)[])f n[])as[ok log]eqn:Run.
 apply andb_true_iff in Accepted as[-> Accepted].
 eapply(@read_verify_function_raw_sound pred nl specs impl rho cert check wu cu du lu code config(State(freeze initial)[])f n[]log w po pc); try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
Lemma read_verify_after_pre_evidence pred nl cert check wu cu du lu specs code config initial f next pre log final :
 read_verify_after_pre pred nl cert check wu cu du lu specs code config initial f next pre log=(true,final) ->log_valid pred nl final ->exists checked_log,
 well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log(fun _ _ ll=>(true,ll))=(true,checked_log) /\
 log_valid pred nl checked_log /\exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(read_function_body f)next checked_log
 (read_function_postcheck pred nl cert check f)=(true,final).
Proof.
 unfold read_verify_after_pre; destruct(well_formed_seeded_source check(mixed_ensure_check_base initial pre)[](read_function_ensure f)next log(fun _ _ ll=>(true,ll)))as[wfok checked]eqn:WF.
 destruct(exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(read_function_body f)next checked(read_function_postcheck pred nl cert check f))as[ok logs]eqn:Body.
 intros Eq Valid; injection Eq as Flags Logs; subst logs; apply andb_true_iff in Flags as[-> ->].
 exists checked; split; [reflexivity|]. split; [|exact Body].
 eapply valid_sublog; [|exact Valid]. intros vc Member.
 pose proof(@exec_mixed_tree_keeps_log(read_function_body f)pred nl cert check wu cu du lu specs code config pre next checked
 (read_function_postcheck pred nl cert check f)(read_function_postcheck_keeps pred nl cert check f)vc Member)as Kept.
 rewrite Body in Kept; exact Kept.
Qed.
