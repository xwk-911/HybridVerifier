From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders Havoc HavocFootprintWitness TemplateCall SourceCall LoopBodyInterface
  MixedAssertions MixedLoopRules.
Import ListNotations.
Set Implicit Arguments.

(* The frame VC is emitted before the body is checked, including the false
   result used by a zero-iteration loop. No successful body check is assumed. *)
Lemma mixed_framed_log_has_frame_vc pred nl cert check keep select run seed inv guard n log result final :
  body_keeps_log run ->
  mixed_check_framed_with pred nl cert check keep select run seed inv guard n log=(result,final) ->
  log_valid pred nl final ->vc_valid pred nl(HVC 0(freeze seed)(mixed_local_frame_goal pred nl seed inv)).
Proof.
  intros Keep Checked Valid.
  assert(In(HVC 0(freeze seed)(mixed_local_frame_goal pred nl seed inv))final)as Member.
  { unfold mixed_check_framed_with,mixed_check_local_frame in Checked; cbn in Checked.
    pose proof(@mixed_guarded_with_keeps_log pred nl cert check keep select run (State(freeze seed)(HVC 0(freeze seed)(mixed_local_frame_goal pred nl seed inv)::vcs seed)) inv guard n
      (HVC 0(freeze seed)(mixed_local_frame_goal pred nl seed inv)::log)
      (HVC 0(freeze seed)(mixed_local_frame_goal pred nl seed inv))Keep ltac:(left; reflexivity))as H.
    rewrite Checked in H; exact H. }
  apply Forall_forall with(x:=HVC 0(freeze seed)(mixed_local_frame_goal pred nl seed inv))in Valid; assumption.
Qed.

Theorem mixed_seed_frame_vc_separates pred nl rho s n keep selected inv w po pc :
  bounded_state n s ->below n(hformula_vars inv) ->subperm po(wperm w) ->
  havoc_heap_meaning selected pred rho(filter keep(h(freeze s)))(wmem w)po ->
  env_matches rho(gamma(freeze s))(wenv w) ->Forall(fun P=>prop_meaning P rho)(pi(freeze s)) ->
  vc_valid pred nl(HVC 0(freeze(fst(loop_seed keep selected s n)))
    (mixed_local_frame_goal pred nl(fst(loop_seed keep selected s n))inv)) ->
  subperm pc(wperm w) ->mixed_meaning pred nl rho [] w inv pc ->disjoint pc po.
Proof.
  intros Bound Bi Subo Shape Env Path VC Subc Inv.
  destruct(@loop_seed_same_footprint keep selected pred nl rho s n w po Bound Subo Shape Env Path)
    as[rho1[A[Le[Model[Wf[B Heap]]]]]].
  apply(VC rho1 w Model pc po Subc); [|exact Heap].
  apply(@mixed_meaning_agree inv pred nl rho rho1 [] w pc(bounded_agreement Bi A)); exact Inv.
Qed.
Lemma disjoint_subframe pc frame residual : disjoint pc frame ->subperm residual frame ->disjoint pc residual.
Proof. intros Apart Included a Own Rest; exact(Apart a Own(Included a Rest)). Qed.

Theorem mixed_loop_frame_vc_valid pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->body_keeps_log run ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(hformula_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  vc_valid pred nl(HVC 0(freeze(fst(loop_seed kb selected s n)))
    (mixed_local_frame_goal pred nl(fst(loop_seed kb selected s n))inv)).
Proof.
  intros Solver Policy Select Keep Model Wf Bound Bi Bg Qkeep Checked Valid.
  destruct(@mixed_loop_with_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Checked Valid)as[rb[lb[Body[Vb Rest]]]].
  eapply mixed_framed_log_has_frame_vc; eassumption.
Qed.
