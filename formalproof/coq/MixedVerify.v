From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridWellFormed DeclarationCPS FiniteExecution ScopedSoundness
  StructuredProgram StructuredEffects StructuredPrefixAnalysis StructuredComposition MixedAssertions MixedProduction MixedConsumeCPS MixedProgram MixedTree MixedTreeSoundness.
Import ListNotations.
Set Implicit Arguments.

Record mixed_source_function := MixedSourceFunction {
  mixed_source_require : hformula;
  mixed_source_ensure : hformula;
  mixed_source_body : mixed_statement;
  mixed_source_post_keep : resource->bool;
  mixed_source_post_plan : plan_selector
}.
Definition mixed_source_function_vars specs f := hformula_vars(mixed_source_require f)++hformula_vars(mixed_source_ensure f)++mixed_tree_vars specs(mixed_source_body f).
Definition mixed_ensure_check_base initial pre :=
  let f:=freeze pre in State(Snapshot false[](h(freeze initial))[](gamma f)(pi f))(vcs pre).
Definition mixed_source_postcheck pred nl cert check f next out log :=
  consume_mixed pred nl cert check(mixed_source_post_keep f)0 out(mixed_source_ensure f)(mixed_source_post_plan f out[]next)log
    (fun _ ll=>(true,ll)).
Definition mixed_verify_after_pre pred nl cert check wu cu du lu specs code config initial f next pre log :=
  let '(wellformed,checked_log):=well_formed_mixed check(mixed_ensure_check_base initial pre)(mixed_source_ensure f)next log(fun _ _ ll=>(true,ll))in
  let '(executed,final_log):=exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(mixed_source_body f)next checked_log
    (mixed_source_postcheck pred nl cert check f)in
  (wellformed && executed,final_log).
Definition mixed_verify_function_raw pred nl cert check wu cu du lu specs code config initial f n log :=
  well_formed_mixed check initial(mixed_source_require f)n log
    (mixed_verify_after_pre pred nl cert check wu cu du lu specs code config initial f).
Definition mixed_verify_function pred nl cert check wu cu du lu specs code config initial f n checker :=
  let '(res,log):=mixed_verify_function_raw pred nl cert check wu cu du lu specs code config(State(freeze initial)[])f n[]in
  res && forallb checker log.

Lemma mixed_source_postcheck_keeps_log pred nl cert check f next : preserves_log(mixed_source_postcheck pred nl cert check f next).
Proof. intros out log v Member; apply consume_mixed_keeps_log; [intros st ll vc H; exact H|exact Member]. Qed.
Lemma mixed_verify_after_pre_keeps_log pred nl cert check wu cu du lu specs code config initial f next :
  preserves_log(mixed_verify_after_pre pred nl cert check wu cu du lu specs code config initial f next).
Proof.
  intros pre log v Member; unfold mixed_verify_after_pre.
  pose proof(@well_formed_mixed_keeps_log check(mixed_ensure_check_base initial pre)(mixed_source_ensure f)next log
    (fun _ _ ll=>(true,ll))ltac:(intros n s ll vc H; exact H)v Member)as Kept.
  destruct(well_formed_mixed check(mixed_ensure_check_base initial pre)(mixed_source_ensure f)next log(fun _ _ ll=>(true,ll)))as[b ll].
  cbn in Kept; pose proof(@exec_mixed_tree_keeps_log(mixed_source_body f)pred nl cert check wu cu du lu specs code config pre next ll
    (mixed_source_postcheck pred nl cert check f)(mixed_source_postcheck_keeps_log pred nl cert check f)v Kept)as KeptBody.
  destruct(exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(mixed_source_body f)next ll(mixed_source_postcheck pred nl cert check f)); exact KeptBody.
Qed.
Theorem mixed_verify_function_raw_keeps_log pred nl cert check wu cu du lu specs code config initial f n log v :
  In v log ->In v(snd(mixed_verify_function_raw pred nl cert check wu cu du lu specs code config initial f n log)).
Proof. apply well_formed_mixed_keeps_log; apply mixed_verify_after_pre_keeps_log. Qed.

Definition mixed_source_function_correct pred nl impl rho initial f :=
  mixed_tree_safe impl rho initial(mixed_source_body f) /\
  forall after,mixed_tree_runs impl rho initial(mixed_source_body f)after ->
    finite_world after /\exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho[]after(mixed_source_ensure f)pc.

(* The initial ordinary footprint represents ambient parameter/local storage.
   Require contributes a separate footprint. Shared implicit-resource
   elaboration must still justify this boundary for the whole source syntax. *)
Theorem mixed_verify_function_raw_sound pred nl specs impl rho cert check wu cu du lu code config initial f n log final w po pc :
  mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->
  mixed_tree_resources pred nl specs impl check config(mixed_source_body f) ->
  models pred nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
  below n(mixed_source_function_vars specs f) ->finite_world w ->
  heap_meaning pred rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho[]w(mixed_source_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
  mixed_verify_function_raw pred nl cert check wu cu du lu specs code config initial f n log=(true,final) ->log_valid pred nl final ->
  mixed_source_function_correct pred nl impl rho w f.
Proof.
  intros Interfaces Resources Model Wf Bound Vars Fin Heap Subo Pre Subc Separate Run Valid.
  unfold mixed_source_function_vars in Vars; apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bpost Bbody].
  pose proof(mixed_tree_base_interfaces Interfaces)as Base.
  destruct(@well_formed_mixed_sound pred nl rho check initial w(mixed_source_require f)n po pc log
    (mixed_verify_after_pre pred nl cert check wu cu du lu specs code config initial f)final
    (mixed_program_solver Base)Model Wf Bound Bpre Heap Subo Pre Subc Separate
    (mixed_verify_after_pre_keeps_log pred nl cert check wu cu du lu specs code config initial f)Run Valid)
    as[rho1[next[pre[pout[ll[lf[Agree[Le[Bprestate[Mpre[Wpre[Hpre[Jpre[Next[Vl Vf]]]]]]]]]]]]]]].
  unfold mixed_verify_after_pre in Next.
  destruct(well_formed_mixed check(mixed_ensure_check_base initial pre)(mixed_source_ensure f)next ll(fun _ _ logs=>(true,logs)))as[wf_ok check_log]eqn:EnsureCheck.
  destruct(exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(mixed_source_body f)next check_log(mixed_source_postcheck pred nl cert check f))
    as[exec_ok body_log]eqn:BodyRun.
  injection Next as Result Logs; subst lf; apply andb_true_iff in Result as[WfOk ExecOk]; subst wf_ok exec_ok.
  pose proof(@exec_mixed_tree_sound(mixed_source_body f)pred nl impl cert check wu cu du lu specs code config pre w rho1 next check_log
    (mixed_source_postcheck pred nl cert check f)body_log Interfaces Resources Mpre Wpre Bprestate(@below_mono n next _ Le Bbody)Fin
    (mixed_source_postcheck_keeps_log pred nl cert check f)BodyRun Vf)as Body.
  pose proof(@mixed_tree_result_rebase specs pred nl impl rho rho1 w n next(mixed_source_body f)(mixed_source_postcheck pred nl cert check f)
    Agree Le Bbody Body)as[Safe All].
  split; [exact Safe|]. intros after Actual; split.
  - exact(@mixed_tree_finite impl rho w(mixed_source_body f)after(mixed_tree_finite_calls Interfaces)Actual Fin).
  - destruct(All after Actual)as[rho2[last[out[logs[finished[A2[Le2[Mout[Wout[Bout[Checked[Vlogs Vfinished]]]]]]]]]]]].
    destruct(@consume_mixed_sound pred nl rho2 cert check(mixed_source_post_keep f)0 out after(mixed_source_ensure f)(mixed_source_post_plan f out[]last)
      logs(fun _ ll=>(true,ll))finished(mixed_program_solver Base)(mixed_program_policy Base)Mout Wout
      ltac:(intros st remaining vc H; exact H)Checked Vfinished)as[p[residual[l1[l2[Sub[Post Rest]]]]]].
    exists p; split; [exact Sub|].
    apply(@mixed_meaning_agree(mixed_source_ensure f)pred nl rho rho2[]after p(bounded_agreement Bpost A2)); exact Post.
Qed.
Theorem mixed_verify_function_sound pred nl specs impl rho cert check wu cu du lu code config initial f n checker w po pc :
  mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->checker_sound pred nl checker ->
  mixed_tree_resources pred nl specs impl check config(mixed_source_body f) ->
  models pred nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
  below n(mixed_source_function_vars specs f) ->finite_world w ->
  heap_meaning pred rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho[]w(mixed_source_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
  mixed_verify_function pred nl cert check wu cu du lu specs code config initial f n checker=true ->
  mixed_source_function_correct pred nl impl rho w f.
Proof.
  intros Interfaces Checker Resources Model Wf Bound Vars Fin Heap Subo Pre Subc Separate Accepted.
  unfold mixed_verify_function in Accepted.
  destruct(mixed_verify_function_raw pred nl cert check wu cu du lu specs code config(State(freeze initial)[])f n[])as[ok log]eqn:Run.
  apply andb_true_iff in Accepted as[-> Accepted].
  eapply(@mixed_verify_function_raw_sound pred nl specs impl rho cert check wu cu du lu code config(State(freeze initial)[])f n[]log w po pc);
    try eassumption.
  eapply accepted_log_valid; eassumption.
Qed.

Lemma mixed_verify_after_pre_evidence pred nl cert check wu cu du lu specs code config initial f next pre log final :
  mixed_verify_after_pre pred nl cert check wu cu du lu specs code config initial f next pre log=(true,final) ->
  log_valid pred nl final ->exists checked_log,
    well_formed_mixed check(mixed_ensure_check_base initial pre)(mixed_source_ensure f)next log(fun _ _ ll=>(true,ll))=(true,checked_log) /\
    log_valid pred nl checked_log /\
    exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(mixed_source_body f)next checked_log
      (mixed_source_postcheck pred nl cert check f)=(true,final).
Proof.
  unfold mixed_verify_after_pre; destruct(well_formed_mixed check(mixed_ensure_check_base initial pre)(mixed_source_ensure f)next log(fun _ _ ll=>(true,ll)))as[wfok checked]eqn:WF.
  destruct(exec_mixed_tree pred nl cert check wu cu du lu specs code config pre(mixed_source_body f)next checked(mixed_source_postcheck pred nl cert check f))as[ok logs]eqn:Body.
  intros Eq Valid; injection Eq as Flags Logs; subst logs; apply andb_true_iff in Flags as[-> ->].
  exists checked; split; [reflexivity|]. split; [|exact Body].
  eapply valid_sublog; [|exact Valid]. intros v Member.
  pose proof(@exec_mixed_tree_keeps_log(mixed_source_body f)pred nl cert check wu cu du lu specs code config pre next checked
    (mixed_source_postcheck pred nl cert check f)(mixed_source_postcheck_keeps_log pred nl cert check f)v Member)as Kept.
  rewrite Body in Kept; exact Kept.
Qed.
