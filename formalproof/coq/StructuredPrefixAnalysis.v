From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridTemplateCall DeclarationCPS FiniteExecution Havoc LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredEffects StructuredFrames.
Import ListNotations.
Set Implicit Arguments.
Definition structured_ready_safe pred nl specs impl body rho w :=
  structured_safe impl rho w body /\structured_calls_ready pred nl specs impl rho w body.
Lemma structured_ready_safe_agrees pred nl specs impl body :
  body_agrees(structured_vars specs body)(structured_ready_safe pred nl specs impl body)
    (fun rho w after=>structured_runs impl rho w body after).
Proof.
  split.
  - intros rho rho' w Agree[Safe Ready]; split.
    + eapply structured_safe_agree; eassumption.
    + eapply structured_calls_ready_agree; eassumption.
  - intros rho rho' w after Agree Run; eapply structured_runs_agree; eassumption.
Qed.

(* Simultaneous induction constructs effects from the CHECKED current body.
   No assumption says all future calls already meet their preconditions.
   Previous actual effects establish the next seed; that checked seed gives
   body safety and call readiness, which in turn establish the next effects. *)
Theorem framed_structured_prefixes_from_effects pred nl specs impl rho cert check kb kc selected select run s initial
    invariant guard body n po log final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  (forall fn,hybrid_declared_contract pred nl impl fn(hprivate(specs fn))(hrequires(specs fn))(hensures(specs fn))) ->
  functions_preserve_finiteness impl ->body_keeps_log run ->
  body_sound pred nl run(structured_vars specs body)(structured_ready_safe pred nl specs impl body)
    (fun rho w after=>structured_runs impl rho w body after) ->
  models pred nl rho s initial ->bounded_state n s ->below n(structured_vars specs body) ->
  below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  cutpoint pred nl rho invariant guard initial ->
  (forall count reached events,structured_effect_prefix pred nl specs impl rho guard body initial count reached events ->
    trace_scoped_heap selected pred rho(project_events events)(filter kb(h(freeze s)))(wmem initial)po) ->
  check_framed_with pred nl cert check kc select run(fst(loop_seed kb selected s n))invariant guard(snd(loop_seed kb selected s n))log=(true,final) ->
  log_valid pred nl final ->
  forall count reached,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count reached ->
    cutpoint pred nl rho invariant guard reached /\
    (exists events,structured_effect_prefix pred nl specs impl rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->structured_ready_safe pred nl specs impl body rho reached.
Proof.
  intros Solver Policy Local Contracts Finite Keep Body Model Bound Bb Bi Bg Subo Initial Scope Run Valid.
  assert(forall count reached events,structured_effect_prefix pred nl specs impl rho guard body initial count reached events ->
    cutpoint pred nl rho invariant guard reached ->forall value,cevaluates rho reached guard value ->value<>0 ->
    structured_ready_safe pred nl specs impl body rho reached /\forall after,structured_runs impl rho reached body after ->
      (exists v,cevaluates rho after guard v) /\exists pc,subperm pc(wperm after) /\hybrid_meaning pred nl rho after invariant pc)as Step.
  { intros count reached events Effects[Fin[G[pc[Sub Inv]]]]value Eval NZ.
    eapply(@framed_cutpoint_with pred nl cert check kc select run(structured_vars specs body)(structured_ready_safe pred nl specs impl body)
      (fun rho w after=>structured_runs impl rho w body after)(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))
      rho n reached invariant guard value pc log final).
    - exact Solver.
    - exact Policy.
    - exact Keep.
    - exact Body.
    - apply structured_ready_safe_agrees.
    - exact Bb.
    - exact Bi.
    - exact Bg.
    - exact Fin.
    - exact(@structured_seed_from_footprints pred nl specs impl rho guard body initial count reached events s n kb selected po
        Local Effects Model Bound Subo(Scope count reached events Effects)).
    - exact Sub.
    - exact Inv.
    - exact Eval.
    - exact NZ.
    - exact Run.
    - exact Valid. }
  assert(forall count reached,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count reached ->
    cutpoint pred nl rho invariant guard reached /\exists events,structured_effect_prefix pred nl specs impl rho guard body initial count reached events)as Prefixes.
  { intros count reached Prefix; induction Prefix.
    - split; [exact Initial|exists[]; constructor].
    - destruct IHPrefix as[Cut[ea Ea]].
      destruct(Step count before ea Ea Cut value H H0)as[[Safe Ready]All].
      destruct(All after H1)as[G I].
      destruct(@actual_structured_run_has_effects pred nl specs impl rho before body after Contracts H1 Ready)as[eb Eb].
      split.
      + split; [exact(@structured_finite impl rho before body after Finite H1(proj1 Cut))|split; assumption].
      + exists(ea++eb); eapply SEP_step; eassumption. }
  intros count reached Prefix; destruct(Prefixes count reached Prefix)as[Cut[events Effects]].
  split; [exact Cut|]. split; [exists events; exact Effects|].
  intros value Eval NZ; exact(proj1(Step count reached events Effects Cut value Eval NZ)).
Qed.

Theorem source_structured_prefixes_from_effects pred nl specs impl rho cert check loc kb kc selected select run s initial
    invariant guard body n po log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->selector_scoped select ->
  (forall fn,hybrid_declared_contract pred nl impl fn(hprivate(specs fn))(hrequires(specs fn))(hensures(specs fn))) ->
  functions_preserve_finiteness impl ->body_keeps_log run ->
  body_sound pred nl run(structured_vars specs body)(structured_ready_safe pred nl specs impl body)
    (fun rho w after=>structured_runs impl rho w body after) ->
  models pred nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->finite_world initial ->
  below n(structured_vars specs body) ->below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  (forall next,preserves_log(Q next)) ->
  (forall count reached events,structured_effect_prefix pred nl specs impl rho guard body initial count reached events ->
    trace_scoped_heap selected pred rho(project_events events)(filter kb(h(freeze s)))(wmem initial)po) ->
  exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  forall count reached,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count reached ->
    cutpoint pred nl rho invariant guard reached /\
    (exists events,structured_effect_prefix pred nl specs impl rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->structured_ready_safe pred nl specs impl body rho reached.
Proof.
  intros Solver Policy Local Select Contracts Finite Keep Body Model Wf Bound Fin Bb Bi Bg Subo Qkeep Scope Run Valid.
  destruct(@loop_with_evidence pred nl rho cert check loc kb kc selected select run s initial invariant guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)as[rb[lb[Checked[Vb[Recovery[Guard Rest]]]]]].
  destruct Rest as[rho1[next[pc[out[ll[lf[A[Le[Sub[Inv Rest]]]]]]]]]].
  assert(cutpoint pred nl rho invariant guard initial)as Initial by(split; [exact Fin|split; [exact Guard|exists pc; auto]]).
  destruct rb.
  - exact(@framed_structured_prefixes_from_effects pred nl specs impl rho cert check kb kc selected select run s initial
      invariant guard body n po log lb Solver Policy Local Contracts Finite Keep Body Model Bound Bb Bi Bg Subo Initial Scope Checked Vb).
  - intros count reached Prefix; destruct(@false_guard_has_no_iteration
      (fun rho w after=>structured_runs impl rho w body after)rho guard initial count reached(Recovery eq_refl)Prefix)as[-> ->].
    split; [exact Initial|]. split; [exists[]; constructor|].
    intros value Eval NZ; exfalso; apply NZ; eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.
