From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport QuantifiedControl EvalWellFormed ProductionBinders ProductionBounds ConsumeBounds
  MemoryFrame ProgramExec SourceCall HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopControl Havoc HavocExit
  LocalFrame LoopAfter SourceLoop LoopBodyInterface.
Import ListNotations.
Set Implicit Arguments.

Definition residual_layoutb keep f s := match f with
  | Formal _=>true
  | WithNL _ _=>forallb keep(h(freeze s)) && match hopt(freeze s)with []=>true|_=>false end end.
Lemma hybrid_residual_layout keep atom f s : residual_layoutb keep(WithNL atom f)(hybrid_residual keep s)=true.
Proof.
  cbn; rewrite andb_true_r; apply forallb_forall; intros r Member; apply filter_In in Member; exact(proj2 Member).
Qed.
Definition layout_continuation keep f(Q:continuation) := fun out log=>if residual_layoutb keep f out then Q out log else(false,log).
Lemma layout_continuation_keeps keep f Q : preserves_log Q ->preserves_log(layout_continuation keep f Q).
Proof. intros Keep out log v H; unfold layout_continuation; destruct(residual_layoutb keep f out); [apply Keep,H|exact H]. Qed.
Lemma layout_continuation_is_redundant pred nl cert check keep s f plan log Q n :
  bounded_state n s ->below n(hybrid_vars f) ->below n(plan_vars plan) ->
  consume_hybrid pred nl cert check keep s f plan log Q=
  consume_hybrid pred nl cert check keep s f plan log(layout_continuation keep f Q).
Proof.
  intros Bs Bf Bp; destruct f as[f|atom f]; [reflexivity|].
  cbn[consume_hybrid addcheck]; apply below_app in Bf as[Batom Bf].
  eapply consume_assertion_bounded_congruence; [exact Bs|exact Bf|exact Bp|].
  intros out ll B; unfold layout_continuation; rewrite hybrid_residual_layout; reflexivity.
Qed.
Theorem consume_hybrid_with_layout pred nl rho cert check keep s w f plan log Q final n :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  bounded_state n s ->below n(hybrid_vars f) ->below n(plan_vars plan) ->preserves_log Q ->
  consume_hybrid pred nl cert check keep s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc out ll lf,subperm pc(wperm w) /\hybrid_meaning pred nl rho w f pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state n out /\
    residual_layoutb keep f out=true /\Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Solver Policy Model Wf Bs Bf Bp Keep Run Valid.
  rewrite(@layout_continuation_is_redundant pred nl cert check keep s f plan log Q n Bs Bf Bp)in Run.
  destruct(@consume_hybrid_sound_bounded pred nl rho cert check keep s w f plan log(layout_continuation keep f Q)final n
    Solver Policy Model Wf Bs Bf Bp(layout_continuation_keeps keep f Keep)Run Valid)
    as[pc[out[ll[lf[Sub[Target[Frame[Wo[Bo[End[Vl Vf]]]]]]]]]]].
  unfold layout_continuation in End; destruct(residual_layoutb keep f out)eqn:Layout; [|discriminate].
  exists pc,out,ll,lf; tauto.
Qed.
Theorem consume_loop_entry_with_layout pred nl rho cert check keep select s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(hybrid_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  consume_loop_entry pred nl cert check keep select s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  (exists value,cevaluates rho w guard value) /\exists rho1 next pc out ll lf,
    agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\hybrid_meaning pred nl rho w inv pc /\
    symbolic_models pred rho1(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state next out /\
    residual_layoutb keep inv out=true /\Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  set(K:=fun answer=>consume_hybrid pred nl cert check keep(checks_only s(output_state answer))inv
    (select s[](next_symbol answer))(output_log answer)(Q(next_symbol answer))).
  assert(kont_keeps_log K)as KK by(intros out vc Member; apply consume_hybrid_keeps_log; [apply Keep|exact Member]).
  destruct(@ceval_sound_wf guard pred nl rho Executing check s w n log K final Sound Model Wf Bs Bg ltac:(discriminate)KK Run Valid)
    as[rho1[answer[last[A[Le[Ba[Bt[Ma[Wa[Guard[Next Vf]]]]]]]]]]].
  assert(models pred nl rho1(checks_only s(output_state answer))w)as Original.
  { apply(@snapshot_agree pred nl rho rho1(freeze s)w(bounded_agreement Bs A)); exact Model. }
  assert(below(next_symbol answer)(plan_vars(select s[](next_symbol answer))))as Bplan.
  { apply Select; [exact(@below_mono n(next_symbol answer)_ Le Bs)|intros x H; contradiction]. }
  destruct(@consume_hybrid_with_layout pred nl rho1 cert check keep(checks_only s(output_state answer))w inv
    (select s[](next_symbol answer))(output_log answer)(Q(next_symbol answer))last(next_symbol answer)
    Sound Policy Original Wf(@below_mono n(next_symbol answer)_ Le Bs)(@below_mono n(next_symbol answer)_ Le Bi)
    Bplan(Keep(next_symbol answer))Next Vf)
    as[pc[out[ll[lf[Sub[Inv[Frame[Wo[Bo[Layout[End[Vl Vlf]]]]]]]]]]]].
  split; [exists(denote rho1(output_value answer)); exact Guard|].
  assert(hybrid_meaning pred nl rho w inv pc)as Inv0.
  { apply(@hybrid_meaning_agree inv pred nl rho rho1 w pc(bounded_agreement Bi A)); exact Inv. }
  exists rho1,(next_symbol answer),pc,out,ll,lf; tauto.
Qed.
Theorem loop_with_layout_evidence pred nl rho cert check loc kb kc selected select run s w inv guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(hybrid_vars inv) ->below n(cexpr_vars guard) ->
  (forall next,preserves_log(Q next)) ->
  exec_loop_with pred nl cert check kb kc selected select loc run s inv guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rho1 next pc out ll lf,agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\hybrid_meaning pred nl rho w inv pc /\
    symbolic_models pred rho1(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state next out /\residual_layoutb kc inv out=true /\
    reconstruct_loop_exit check selected out inv guard next ll Q=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Solver Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  unfold exec_loop_with in Run; destruct(loop_seed kb selected s n)as[seed ns].
  destruct(@loop_checks_sound pred nl rho s w loc guard
    (fun ll=>check_framed_with pred nl cert check kc select run seed inv guard ns ll)
    (fun ll=>source_loop_after pred nl cert check kc selected select s inv guard n ll Q)log final
    Model ltac:(intros ll v H; apply source_loop_after_keeps_log; assumption)Run Valid)
    as[rb[lb[la[Body[After[Vb[Va Rest]]]]]]].
  exact(proj2(@consume_loop_entry_with_layout pred nl rho cert check kc select s w inv guard n lb
    (fun next out ll=>reconstruct_loop_exit check selected out inv guard next ll Q)la Solver Policy Select Model Wf Bs Bi Bg
    ltac:(intros next out ll v H; apply reconstruct_loop_exit_keeps_log; assumption)After Va)).
Qed.
Lemma discarded_hybrid_layout atom f s : residual_layoutb(fun _=>false)(WithNL atom f)s=true ->
  h(freeze s)=[] /\hopt(freeze s)=[].
Proof.
  unfold residual_layoutb; destruct(h(freeze s))as[|r rest]; [|discriminate].
  destruct(hopt(freeze s)); [auto|discriminate].
Qed.
