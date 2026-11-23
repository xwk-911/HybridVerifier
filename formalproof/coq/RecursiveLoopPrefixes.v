From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval PredicateConsume PredicatePrecision
  QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame ProgramExec SourceCall HybridContracts Havoc HavocExit LoopAfter
  DeclarationCPS LoopBodyInterface.
Import ListNotations.
Set Implicit Arguments.

(* Actual finite iterations, with the body relation supplied by the recursive
   statement semantics. This permits declarations/cleanup and future while
   constructors; no symbolic reachability assumption defines a concrete run. *)
Inductive body_prefix (runs:valuation->world->world->Prop)(rho:valuation)(guard:cexpr)(initial:world) : nat->world->Prop :=
  | BP_zero : body_prefix runs rho guard initial 0 initial
  | BP_step count before after value : body_prefix runs rho guard initial count before ->
      cevaluates rho before guard value ->value<>0 ->runs rho before after ->body_prefix runs rho guard initial(S count)after.
Definition seed_realizes pred nl rho n seed ns w := exists rho1,
  agrees_below n rho rho1 /\n<=ns /\models pred nl rho1 seed w /\heap_wf(freeze seed) /\bounded_state ns seed.
Definition cutpoint pred nl rho invariant guard w := finite_world w /\
  (exists value,cevaluates rho w guard value) /\exists pc,subperm pc(wperm w) /\hybrid_meaning pred nl rho w invariant pc.

Theorem framed_cutpoint_with pred nl cert check keep select run vars safe runs seed ns rho n w invariant guard value pc log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  below n vars ->below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->finite_world w ->
  seed_realizes pred nl rho n seed ns w ->subperm pc(wperm w) ->hybrid_meaning pred nl rho w invariant pc ->
  cevaluates rho w guard value ->value<>0 ->
  check_framed_with pred nl cert check keep select run seed invariant guard ns log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Solver Policy Keep Body[SafeAgree RunsAgree]Bvars Bi Bg Fin[rho1[Agree[Le[Model[Wf Bound]]]]]Sub Inv Guard NZ Run Valid.
  pose proof Model as[[po[Subo Heap]]Rest].
  assert(hybrid_meaning pred nl rho1 w invariant pc)as I1.
  { apply(@hybrid_meaning_agree invariant pred nl rho rho1 w pc(bounded_agreement Bi Agree)); exact Inv. }
  assert(cevaluates rho1 w guard value)as G1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
  destruct(@framed_with_sound pred nl cert check keep select run vars safe runs seed w rho1 invariant guard value ns po pc log final
    Solver Policy Keep Body(conj SafeAgree RunsAgree)Model Wf Bound(@below_mono n ns _ Le Bvars)Fin
    (@below_mono n ns _ Le Bi)(@below_mono n ns _ Le Bg)Heap Subo I1 Sub G1 NZ Run Valid)as[Safe All].
  split.
  - eapply SafeAgree; [intros z H; apply Agree,Bvars,H|exact Safe].
  - intros after Actual; assert(runs rho1 w after)as A1 by(eapply RunsAgree; [exact(bounded_agreement Bvars Agree)|exact Actual]).
    destruct(All after A1)as[[v Eval][p[Sp Ip]]]; split.
    + exists v; eapply cevaluates_agree; [intros z H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sp|].
      apply(@hybrid_meaning_agree invariant pred nl rho rho1 after p(bounded_agreement Bi Agree)); exact Ip.
Qed.
Theorem framed_prefixes_with pred nl cert check keep select run vars safe runs seed ns rho n initial invariant guard log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  below n vars ->below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->cutpoint pred nl rho invariant guard initial ->
  (forall count reached,body_prefix runs rho guard initial count reached ->seed_realizes pred nl rho n seed ns reached) ->
  check_framed_with pred nl cert check keep select run seed invariant guard ns log=(true,final) ->log_valid pred nl final ->
  forall count reached,body_prefix runs rho guard initial count reached ->
    cutpoint pred nl rho invariant guard reached /\forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
  intros Solver Policy Keep Body Agree Finite Bvars Bi Bg Initial Seeds Run Valid.
  assert(forall count reached,body_prefix runs rho guard initial count reached ->cutpoint pred nl rho invariant guard reached ->
    forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached /\
      forall after,runs rho reached after ->(exists value,cevaluates rho after guard value) /\
      exists pc,subperm pc(wperm after) /\hybrid_meaning pred nl rho after invariant pc)as Step.
  { intros count reached Prefix[Fin[Guard[pc[Sub Inv]]]]value Eval NZ.
    exact(@framed_cutpoint_with pred nl cert check keep select run vars safe runs seed ns rho n reached invariant guard value pc log final
      Solver Policy Keep Body Agree Bvars Bi Bg Fin(Seeds count reached Prefix)Sub Inv Eval NZ Run Valid). }
  assert(forall count reached,body_prefix runs rho guard initial count reached ->cutpoint pred nl rho invariant guard reached)as InvAll.
  { intros count reached Prefix; induction Prefix; [exact Initial|].
    destruct(Step count before Prefix IHPrefix value H H0)as[Safe All].
    destruct(All after H1)as[Eval Inv]; split; [eapply Finite; [exact(proj1 IHPrefix)|exact H1]|]; auto. }
  intros count reached Prefix; split; [exact(InvAll count reached Prefix)|].
  intros value Eval NZ; exact(proj1(Step count reached Prefix(InvAll count reached Prefix)value Eval NZ)).
Qed.
Lemma false_guard_has_no_iteration runs rho guard initial count reached : cevaluates rho initial guard 0 ->
  body_prefix runs rho guard initial count reached ->count=0 /\reached=initial.
Proof.
  intros Zero Prefix; induction Prefix; [auto|]. destruct IHPrefix as[-> ->].
  exfalso; apply H0; eapply cevaluates_deterministic; [exact H|exact Zero].
Qed.

(* The seed realization obligation remains explicit: it must be obtained from
   frame/effect analysis, not asserted as loop soundness. The two-attempt rule
   itself supplies the initial invariant and recovery at the ACTUAL entry. *)
Theorem source_prefixes_with pred nl rho cert check loc kb kc selected select run vars safe runs s w invariant guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->body_keeps_log run ->
  body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n vars ->below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
  (forall count reached,body_prefix runs rho guard w count reached ->
    seed_realizes pred nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached) ->
  exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  forall count reached,body_prefix runs rho guard w count reached ->
    cutpoint pred nl rho invariant guard reached /\forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
  intros Solver Policy Select Keep Body Agree Finite Model Wf Bs Fin Bvars Bi Bg Qkeep Seeds Run Valid.
  destruct(@loop_with_evidence pred nl rho cert check loc kb kc selected select run s w invariant guard n log Q final
    Solver Policy Select Model Wf Bs Bi Bg Qkeep Run Valid)as[rb[lb[Checked[Vb[Recovery[Guard Rest]]]]]].
  destruct Rest as[rho1[next[pc[out[ll[lf[A[Le[Sub[Inv Rest]]]]]]]]]].
  assert(cutpoint pred nl rho invariant guard w)as Initial by(split; [exact Fin|split; [exact Guard|exists pc; auto]]).
  destruct rb.
  - eapply framed_prefixes_with; eassumption.
  - intros count reached Prefix; destruct(@false_guard_has_no_iteration runs rho guard w count reached(Recovery eq_refl)Prefix)as[-> ->].
    split; [exact Initial|]. intros value Eval NZ; exfalso; apply NZ; eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.
