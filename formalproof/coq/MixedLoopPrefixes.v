From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds EvalWellFormed
  MemoryFrame ProgramExec ConsumeBounds SourceCall HybridContracts HybridProgram WellFormedCPS LoopBackedge LoopControl Havoc HavocExit LoopAfter
  DeclarationCPS LoopBodyInterface RecursiveLoopPrefixes MixedAssertions MixedProduction MixedConsumeCPS MixedConsumeBounds MixedProgram MixedLoopRules TracedLoopExit.
Import ListNotations.
Set Implicit Arguments.

(* Full mixed invariant interfaces. The body is a CPS executor supplied by
   structural induction, not a trusted body-soundness axiom. Existing guard,
   havoc, loop recovery and concrete memory rules are reused unchanged.
   Internal invariant checks retain the existing synthetic location 0;
   the loop recovery check uses the source statement location loc. *)
Definition mixed_cutpoint pred nl rho invariant guard w := finite_world w /\
  (exists value,cevaluates rho w guard value) /\exists pc,subperm pc(wperm w) /\mixed_meaning pred nl rho [] w invariant pc.

Theorem mixed_framed_cutpoint_with pred nl cert check keep select run vars safe runs seed ns rho n w invariant guard value pc log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  below n vars ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->finite_world w ->
  seed_realizes pred nl rho n seed ns w ->subperm pc(wperm w) ->mixed_meaning pred nl rho [] w invariant pc ->
  cevaluates rho w guard value ->value<>0 ->
  mixed_check_framed_with pred nl cert check keep select run seed invariant guard ns log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho [] after invariant pc.
Proof.
  intros Solver Policy Keep Body[SafeAgree RunsAgree]Bvars Bi Bg Fin[rho1[Agree[Le[Model[Wf Bound]]]]]Sub Inv Guard NZ Run Valid.
  pose proof Model as[[po[Subo Heap]]Rest].
  assert(mixed_meaning pred nl rho1 [] w invariant pc)as I1.
  { apply(@mixed_meaning_agree invariant pred nl rho rho1 [] w pc(bounded_agreement Bi Agree)); exact Inv. }
  assert(cevaluates rho1 w guard value)as G1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
  destruct(@mixed_framed_with_sound pred nl cert check keep select run vars safe runs seed w rho1 invariant guard value ns po pc log final
    Solver Policy Keep Body(conj SafeAgree RunsAgree)Model Wf Bound(@below_mono n ns _ Le Bvars)Fin
    (@below_mono n ns _ Le Bi)(@below_mono n ns _ Le Bg)Heap Subo I1 Sub G1 NZ Run Valid)as[Safe All].
  split.
  - eapply SafeAgree; [intros z H; apply Agree,Bvars,H|exact Safe].
  - intros after Actual; assert(runs rho1 w after)as A1 by(eapply RunsAgree; [exact(bounded_agreement Bvars Agree)|exact Actual]).
    destruct(All after A1)as[[v Eval][p[Sp Ip]]]; split.
    + exists v; eapply cevaluates_agree; [intros z H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sp|].
      apply(@mixed_meaning_agree invariant pred nl rho rho1 [] after p(bounded_agreement Bi Agree)); exact Ip.
Qed.
Theorem mixed_framed_prefixes_with pred nl cert check keep select run vars safe runs seed ns rho n initial invariant guard log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  below n vars ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->mixed_cutpoint pred nl rho invariant guard initial ->
  (forall count reached,body_prefix runs rho guard initial count reached ->seed_realizes pred nl rho n seed ns reached) ->
  mixed_check_framed_with pred nl cert check keep select run seed invariant guard ns log=(true,final) ->log_valid pred nl final ->
  forall count reached,body_prefix runs rho guard initial count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
  intros Solver Policy Keep Body Agree Finite Bvars Bi Bg Initial Seeds Run Valid.
  assert(forall count reached,body_prefix runs rho guard initial count reached ->mixed_cutpoint pred nl rho invariant guard reached ->
    forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached /\
      forall after,runs rho reached after ->(exists value,cevaluates rho after guard value) /\
      exists pc,subperm pc(wperm after) /\mixed_meaning pred nl rho [] after invariant pc)as Step.
  { intros count reached Prefix[Fin[Guard[pc[Sub Inv]]]]value Eval NZ.
    exact(@mixed_framed_cutpoint_with pred nl cert check keep select run vars safe runs seed ns rho n reached invariant guard value pc log final
      Solver Policy Keep Body Agree Bvars Bi Bg Fin(Seeds count reached Prefix)Sub Inv Eval NZ Run Valid). }
  assert(forall count reached,body_prefix runs rho guard initial count reached ->mixed_cutpoint pred nl rho invariant guard reached)as InvAll.
  { intros count reached Prefix; induction Prefix; [exact Initial|].
    destruct(Step count before Prefix IHPrefix value H H0)as[Safe All].
    destruct(All after H1)as[Eval Inv]; split; [eapply Finite; [exact(proj1 IHPrefix)|exact H1]|]; auto. }
  intros count reached Prefix; split; [exact(InvAll count reached Prefix)|].
  intros value Eval NZ; exact(proj1(Step count reached Prefix(InvAll count reached Prefix)value Eval NZ)).
Qed.

(* The seed realization obligation remains explicit: it must be obtained from
   frame/effect analysis, not asserted as loop soundness. The two-attempt rule
   itself supplies the initial invariant and recovery at the ACTUAL entry. *)
Theorem mixed_source_prefixes_with pred nl rho cert check loc kb kc selected select run vars safe runs s w invariant guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->body_keeps_log run ->
  body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n vars ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
  (forall count reached,body_prefix runs rho guard w count reached ->
    seed_realizes pred nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  forall count reached,body_prefix runs rho guard w count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
  intros Solver Policy Select Keep Body Agree Finite Model Wf Bs Fin Bvars Bi Bg Qkeep Seeds Run Valid.
  destruct(@mixed_loop_with_evidence pred nl rho cert check loc kb kc selected select run s w invariant guard n log Q final
    Solver Policy Select Model Wf Bs Bi Bg Qkeep Run Valid)as[rb[lb[Checked[Vb[Recovery[Guard Rest]]]]]].
  destruct Rest as[rho1[next[pc[out[ll[lf[A[Le[Sub[Inv Rest]]]]]]]]]].
  assert(mixed_cutpoint pred nl rho invariant guard w)as Initial by(split; [exact Fin|split; [exact Guard|exists pc; auto]]).
  destruct rb.
  - eapply mixed_framed_prefixes_with; eassumption.
  - intros count reached Prefix; destruct(@false_guard_has_no_iteration runs rho guard w count reached(Recovery eq_refl)Prefix)as[-> ->].
    split; [exact Initial|]. intros value Eval NZ; exfalso; apply NZ; eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.

Definition mixed_exit_resource_scope pred nl rho0 rho1 check selected residual invariant after :=
  forall pc,subperm pc(wperm after) ->mixed_meaning pred nl rho0 [] after invariant pc ->
  exists po,models pred nl rho1(havoc_exit_base check selected residual)after /\
    havoc_heap_meaning selected pred rho1(h(freeze residual))(wmem after)po /\
    subperm po(wperm after) /\disjoint pc po.

Theorem mixed_loop_with_outcome pred nl rho cert check loc kb kc selected select run vars safe runs s w invariant guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->body_keeps_log run ->
  body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n vars ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
  (forall count reached,body_prefix runs rho guard w count reached ->
    seed_realizes pred nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached) ->
  mixed_exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  (forall count reached,body_prefix runs rho guard w count reached ->mixed_cutpoint pred nl rho invariant guard reached /\
    forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached) /\
  exists rho1 next consumed residual,
    agrees_below n rho rho1 /\n<=next /\symbolic_models pred rho1(freeze residual)(transfer w consumed) /\
    forall count after,body_prefix runs rho guard w count after ->cevaluates rho after guard 0 ->
      mixed_exit_resource_scope pred nl rho rho1 check selected residual invariant after ->program_post pred nl rho n after Q.
Proof.
  intros Solver Policy Select Keep Body Agree Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Seeds Run Valid.
  pose proof(@mixed_source_prefixes_with pred nl rho cert check loc kb kc selected select run vars safe runs s w invariant guard n log Q final
    Solver Policy Select Keep Body Agree Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Seeds Run Valid)as Prefixes.
  split; [exact Prefixes|].
  destruct(@mixed_loop_with_evidence pred nl rho cert check loc kb kc selected select run s w invariant guard n log Q final
    Solver Policy Select Model Wf Bound Bi Bg Qkeep Run Valid)
    as[rb[lb[BodyAttempt[Vb[Recovery[Guard[rho1[next[consumed[residual[ll[lf[A[Le[Sub[Inv[Residual[Wr[Br[Exit[Vl Vf]]]]]]]]]]]]]]]]]]]]].
  exists rho1,next,consumed,residual; split; [exact A|]. split; [exact Le|]. split; [exact Residual|].
  intros count after Prefix FalseGuard Scope.
  destruct(proj1(Prefixes count after Prefix))as[FinAfter[Gafter[pc[Subc InvAfter]]]].
  destruct(Scope pc Subc InvAfter)as[po[Base[Shape[Subo D]]]].
  destruct(@exit_seed_realizes pred nl rho1 check selected residual next after po Wr Br Base Shape Subo)
    as[rho2[A2[Le2[Seed[Wseed[Bseed Heap]]]]]].
  assert(agrees_below n rho rho2)as A0 by(intros z H; rewrite A2 by lia; apply A,H).
  assert(mixed_meaning pred nl rho2 [] after invariant pc)as I2.
  { apply(@mixed_meaning_agree invariant pred nl rho rho2 [] after pc(bounded_agreement Bi A0)); exact InvAfter. }
  assert(cevaluates rho2 after guard 0)as G2.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg A0)|exact FalseGuard]. }
  unfold mixed_reconstruct_loop_exit in Exit; destruct(loop_exit_seed check selected residual next)as[seed last]; cbn in Le2,Seed,Wseed,Bseed,Heap.
  apply(@program_post_weaken pred nl rho rho2 n last after Q A0 ltac:(lia)).
  exact(@mixed_produce_exit_guarded_sound pred nl rho2 check seed after invariant guard last po pc ll Q lf
    Solver Seed Wseed Bseed(@below_mono n last _ ltac:(lia)Bi)(@below_mono n last _ ltac:(lia)Bg)
    Heap Subo I2 Subc D G2 Qkeep Exit Vf).
Qed.

