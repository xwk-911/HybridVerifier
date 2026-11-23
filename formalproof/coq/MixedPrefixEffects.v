From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  DeclarationCPS FiniteExecution Havoc LoopBodyInterface RecursiveLoopPrefixes StructuredEffects StructuredFrames
  MixedAssertions MixedTemplateCall MixedProgram MixedTree MixedPreconditions MixedEffects MixedTreeEffects MixedTreeFrames
  MixedLoopRules MixedLoopPrefixes.
Import ListNotations.
Set Implicit Arguments.
Definition mixed_tree_ready_safe pred nl specs impl body rho w :=
  mixed_tree_safe impl rho w body /\mixed_tree_calls_ready pred nl specs impl rho w body.
Lemma mixed_tree_ready_safe_agrees pred nl specs impl body :
  body_agrees(mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)
    (fun rho w after=>mixed_tree_runs impl rho w body after).
Proof.
  split.
  - intros rho rho' w Agree[Safe Ready]; split.
    + eapply mixed_tree_safe_agree; eassumption.
    + eapply mixed_tree_calls_ready_agree; eassumption.
  - intros rho rho' w after Agree Run; eapply mixed_tree_runs_agree; eassumption.
Qed.

(* Simultaneous induction constructs effects from the CHECKED current body.
   No assumption says all future calls already meet their preconditions.
   Previous actual effects establish the next seed; that checked seed gives
   body safety and call readiness, which in turn establish the next effects. *)
Theorem framed_mixed_prefixes_from_effects pred nl specs impl rho cert check kb kc selected select run s initial
    invariant guard body n po log final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  functions_preserve_finiteness impl ->body_keeps_log run ->
  body_sound pred nl run(mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)
    (fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s initial ->bounded_state n s ->below n(mixed_tree_vars specs body) ->
  below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  mixed_cutpoint pred nl rho invariant guard initial ->
  (forall count reached events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events ->
    trace_scoped_heap selected pred rho(project_events events)(filter kb(h(freeze s)))(wmem initial)po) ->
  mixed_check_framed_with pred nl cert check kc select run(fst(loop_seed kb selected s n))invariant guard(snd(loop_seed kb selected s n))log=(true,final) ->
  log_valid pred nl final ->
  forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\
    (exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->mixed_tree_ready_safe pred nl specs impl body rho reached.
Proof.
  intros Solver Policy Local Contracts Finite Keep Body Model Bound Bb Bi Bg Subo Initial Scope Run Valid.
  assert(forall count reached events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events ->
    mixed_cutpoint pred nl rho invariant guard reached ->forall value,cevaluates rho reached guard value ->value<>0 ->
    mixed_tree_ready_safe pred nl specs impl body rho reached /\forall after,mixed_tree_runs impl rho reached body after ->
      (exists v,cevaluates rho after guard v) /\exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho [] after invariant pc)as Step.
  { intros count reached events Effects[Fin[G[pc[Sub Inv]]]]value Eval NZ.
    eapply(@mixed_framed_cutpoint_with pred nl cert check kc select run(mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)
      (fun rho w after=>mixed_tree_runs impl rho w body after)(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))
      rho n reached invariant guard value pc log final).
    - exact Solver.
    - exact Policy.
    - exact Keep.
    - exact Body.
    - apply mixed_tree_ready_safe_agrees.
    - exact Bb.
    - exact Bi.
    - exact Bg.
    - exact Fin.
    - exact(@mixed_tree_seed_from_footprints pred nl specs impl rho guard body initial count reached events s n kb selected po
        Local Effects Model Bound Subo(Scope count reached events Effects)).
    - exact Sub.
    - exact Inv.
    - exact Eval.
    - exact NZ.
    - exact Run.
    - exact Valid. }
  assert(forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events)as Prefixes.
  { intros count reached Prefix; induction Prefix.
    - split; [exact Initial|exists[]; constructor].
    - destruct IHPrefix as[Cut[ea Ea]].
      destruct(Step count before ea Ea Cut value H H0)as[[Safe Ready]All].
      destruct(All after H1)as[G I].
      destruct(@actual_mixed_tree_run_has_effects pred nl specs impl rho before body after Contracts H1 Ready)as[eb Eb].
      split.
      + split; [exact(@mixed_tree_finite impl rho before body after Finite H1(proj1 Cut))|split; assumption].
      + exists(ea++eb); eapply MTEP_step; eassumption. }
  intros count reached Prefix; destruct(Prefixes count reached Prefix)as[Cut[events Effects]].
  split; [exact Cut|]. split; [exists events; exact Effects|].
  intros value Eval NZ; exact(proj1(Step count reached events Effects Cut value Eval NZ)).
Qed.

Theorem source_mixed_prefixes_from_effects pred nl specs impl rho cert check loc kb kc selected select run s initial
    invariant guard body n po log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->selector_scoped select ->
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  functions_preserve_finiteness impl ->body_keeps_log run ->
  body_sound pred nl run(mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)
    (fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->finite_world initial ->
  below n(mixed_tree_vars specs body) ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  (forall next,preserves_log(Q next)) ->
  (forall count reached events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events ->
    trace_scoped_heap selected pred rho(project_events events)(filter kb(h(freeze s)))(wmem initial)po) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\
    (exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->mixed_tree_ready_safe pred nl specs impl body rho reached.
Proof.
  intros Solver Policy Local Select Contracts Finite Keep Body Model Wf Bound Fin Bb Bi Bg Subo Qkeep Scope Run Valid.
  destruct(@mixed_loop_with_evidence pred nl rho cert check loc kb kc selected select run s initial invariant guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)as[rb[lb[Checked[Vb[Recovery[Guard Rest]]]]]].
  destruct Rest as[rho1[next[pc[out[ll[lf[A[Le[Sub[Inv Rest]]]]]]]]]].
  assert(mixed_cutpoint pred nl rho invariant guard initial)as Initial by(split; [exact Fin|split; [exact Guard|exists pc; auto]]).
  destruct rb.
  - exact(@framed_mixed_prefixes_from_effects pred nl specs impl rho cert check kb kc selected select run s initial
      invariant guard body n po log lb Solver Policy Local Contracts Finite Keep Body Model Bound Bb Bi Bg Subo Initial Scope Checked Vb).
  - intros count reached Prefix; destruct(@false_guard_has_no_iteration
      (fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached(Recovery eq_refl)Prefix)as[-> ->].
    split; [exact Initial|]. split; [exists[]; constructor|].
    intros value Eval NZ; exfalso; apply NZ; eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.

(* Concrete base case for the stronger induction interface; no call-readiness
   oracle is added. The recursive tree cases remain to be connected. *)
Theorem mixed_program_ready_body pred nl impl cert check wu cu specs code p :
  mixed_interfaces pred nl cert check wu cu specs impl ->
  body_sound pred nl(fun s n log Q=>exec_mixed_program pred nl cert check wu cu specs code s p n log Q)
    (mixed_tree_vars specs(MProgram p))(mixed_tree_ready_safe pred nl specs impl(MProgram p))
    (fun rho w after=>mixed_tree_runs impl rho w(MProgram p)after).
Proof.
  intros Interfaces s w rho n log Q final Model Wf Bound Bp Fin Keep Run Valid.
  destruct(@exec_mixed_program_sound p pred nl impl cert check wu cu specs code s w rho n log Q final
    Interfaces Model Wf Bound Bp Keep Run Valid)as[Safe All].
  split.
  - split; [exact Safe|].
    exact(@exec_mixed_calls_ready p pred nl impl cert check wu cu specs code s w rho n log Q final
      Interfaces Model Wf Bound Bp Keep Run Valid).
  - intros after Actual; inversion Actual; subst; apply All; assumption.
Qed.
