From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds ConsumeBounds WriteBounds
  MemoryFrame ProgramExec HybridContracts.
Import ListNotations.
Set Implicit Arguments.

Definition rewrite_updater := nat->nat->state->qformula->qformula->state->list nl_atom.
Definition rewrite_updater_scoped(upd:rewrite_updater) := forall code loc before lhs rhs after n,
  bounded_state n before ->below n(qformula_vars lhs) ->below n(qformula_vars rhs) ->bounded_state n after ->
  below n(flat_map(fun a=>terms_vars(nl_args a))(upd code loc before lhs rhs after)).
Definition rewrite_closed_goal pred nl n target rho w :=
  exists rho',agrees_below n rho rho' /\snapshot_models pred nl rho' target w.
Definition rewrite_finish pred nl(upd:rewrite_updater) code loc before lhs rhs n next after log(Q:nat->continuation) :=
  let updated:=with_eta after(upd code loc before lhs rhs after)in
  let vc:=HVC loc(freeze before)(rewrite_closed_goal pred nl n(freeze updated))in
  Q next(State(freeze updated)(vc::vcs updated))(vc::log).

(* A check made only in the production continuation can be skipped when
   produce assumes an inconsistent RHS and prunes all branches. The rebuild
   check is therefore emitted BEFORE produce, with the original antecedent.
   It allows resource acquisition justified by NL and does not require the
   new footprint to be a subset of the consumed one. *)
Definition rewrite_rebuild_goal pred nl residual rhs rho w := exists po pc,
  models pred nl rho residual w /\heap_meaning pred rho(h(freeze residual))(wmem w)po /\subperm po(wperm w) /\
  formula_meaning pred rho[]rhs(wmem w)pc /\subperm pc(wperm w) /\disjoint pc po.
Definition rewrite_produce pred nl check upd code loc before lhs rhs n residual log Q :=
  let vc:=HVC loc(freeze before)(rewrite_rebuild_goal pred nl residual rhs)in
  produce_assertion check(State(freeze residual)(vc::vcs residual))rhs n(vc::log)
    (fun next after ll=>rewrite_finish pred nl upd code loc before lhs rhs n next after ll Q).
Definition exec_rewrite pred nl cert check upd code loc s lhs rhs plan n log Q :=
  consume_hybrid pred nl cert check(fun _=>false)s(Formal lhs)plan log
    (fun residual ll=>rewrite_produce pred nl check upd code loc s lhs rhs n residual ll Q).
Definition old_exec_rewrite pred nl cert check upd code loc s lhs rhs plan n log Q :=
  consume_hybrid pred nl cert check(fun _=>false)s(Formal lhs)plan log
    (fun residual ll=>produce_assertion check residual rhs n ll
      (fun next after logs=>rewrite_finish pred nl upd code loc s lhs rhs n next after logs Q)).

Lemma rewrite_finish_keeps_log pred nl upd code loc before lhs rhs n next after log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(rewrite_finish pred nl upd code loc before lhs rhs n next after log Q)).
Proof. intros Keep v H; apply Keep; right; exact H. Qed.
Lemma rewrite_produce_keeps_log pred nl check upd code loc before lhs rhs n residual log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(rewrite_produce pred nl check upd code loc before lhs rhs n residual log Q)).
Proof.
  intros Keep v H; apply produce_assertion_keeps_log; [intros next out ll vc Member; apply rewrite_finish_keeps_log; assumption|right; exact H].
Qed.
Lemma exec_rewrite_keeps_log pred nl cert check upd code loc s lhs rhs plan n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(exec_rewrite pred nl cert check upd code loc s lhs rhs plan n log Q)).
Proof. intro Keep; apply consume_hybrid_keeps_log; intros out ll v H; apply rewrite_produce_keeps_log; assumption. Qed.
Lemma old_exec_rewrite_keeps_log pred nl cert check upd code loc s lhs rhs plan n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(old_exec_rewrite pred nl cert check upd code loc s lhs rhs plan n log Q)).
Proof.
  intro Keep; apply consume_hybrid_keeps_log; intros out ll v H; apply produce_assertion_keeps_log;
    [intros next st logs vc Member; apply rewrite_finish_keeps_log; assumption|exact H].
Qed.
Lemma rewrite_updated_bounded upd code loc before lhs rhs after n :
  rewrite_updater_scoped upd ->bounded_state n before ->below n(qformula_vars lhs) ->below n(qformula_vars rhs) ->bounded_state n after ->
  bounded_state n(with_eta after(upd code loc before lhs rhs after)).
Proof.
  intros Scoped Before L R After; pose proof(Scoped code loc before lhs rhs after n Before L R After)as NL.
  destruct after as[[b ns hs os gs ps]vs]; unfold bounded_state,snapshot_vars,with_eta in *; cbn in *.
  intros x H; repeat rewrite in_app_iff in H.
  unfold below in After; repeat setoid_rewrite in_app_iff in After; firstorder.
Qed.
Lemma rewrite_finish_sound pred nl rho upd code loc before lhs rhs n next after log Q final w :
  models pred nl rho before w ->heap_wf(freeze after) ->n<=next ->
  bounded_state next(with_eta after(upd code loc before lhs rhs after)) ->
  (forall next,preserves_log(Q next)) ->
  rewrite_finish pred nl upd code loc before lhs rhs n next after log Q=(true,final) ->log_valid pred nl final ->
  program_post pred nl rho n w Q.
Proof.
  intros Model Wf Le Bound Keep Run Valid.
  set(updated:=with_eta after(upd code loc before lhs rhs after))in *.
  set(vc:=HVC loc(freeze before)(rewrite_closed_goal pred nl n(freeze updated)))in *.
  assert(log_valid pred nl(vc::log))as Vlog.
  { eapply valid_sublog; [|exact Valid]. intros v H; pose proof(Keep next(State(freeze updated)(vc::vcs updated))(vc::log)v H)as Kept.
    change(Q next(State(freeze updated)(vc::vcs updated))(vc::log)=(true,final))in Run; rewrite Run in Kept; exact Kept. }
  destruct(Forall_inv Vlog rho w Model)as[rho'[Agree Mout]].
  exists rho',next,(State(freeze updated)(vc::vcs updated)),(vc::log),final.
  split; [exact Agree|]. split; [exact Le|]. split; [exact Mout|]. split; [exact Wf|]. split; [exact Bound|].
  split; [exact Run|]. split; assumption.
Qed.
Theorem rewrite_produce_sound pred nl rho check upd code loc before lhs rhs n residual log Q final w :
  symcheck_sound check ->rewrite_updater_scoped upd ->models pred nl rho before w ->
  bounded_state n before ->below n(qformula_vars lhs) ->below n(qformula_vars rhs) ->
  heap_wf(freeze residual) ->bounded_state n residual ->(forall next,preserves_log(Q next)) ->
  rewrite_produce pred nl check upd code loc before lhs rhs n residual log Q=(true,final) ->log_valid pred nl final ->
  program_post pred nl rho n w Q.
Proof.
  intros Solver Scoped Model Before L R Wf Bound Keep Run Valid.
  set(vc:=HVC loc(freeze before)(rewrite_rebuild_goal pred nl residual rhs))in *.
  set(seed:=State(freeze residual)(vc::vcs residual))in *.
  assert(log_valid pred nl(vc::log))as Vlog.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    pose proof(@produce_assertion_keeps_log check seed rhs n(vc::log)
      (fun next after ll=>rewrite_finish pred nl upd code loc before lhs rhs n next after ll Q)
      ltac:(intros next out ll u Member; apply rewrite_finish_keeps_log; assumption)v H)as Kept.
    change(produce_assertion check seed rhs n(vc::log)
      (fun next after ll=>rewrite_finish pred nl upd code loc before lhs rhs n next after ll Q)=(true,final))in Run.
    rewrite Run in Kept; exact Kept. }
  destruct(Forall_inv Vlog rho w Model)as[po[pc[Mres[Heap[Subo[Target[Subc D]]]]]]].
  destruct(@produce_assertion_sound pred nl rho check seed w rhs n po pc(vc::log)
    (fun next after ll=>rewrite_finish pred nl upd code loc before lhs rhs n next after ll Q)final
    Solver Mres Wf Bound R Heap Subo Target Subc D
    ltac:(intros next out ll v H; apply rewrite_finish_keeps_log; assumption)Run Valid)
    as[rho1[next[out[pout[ll[lf[A[Le[Bout[Mout[Wout[Hout[Jout[End[Vl Vf]]]]]]]]]]]]]]].
  eapply rewrite_finish_sound; [exact Model|exact Wout|exact Le| |exact Keep|exact End|exact Vf].
  eapply rewrite_updated_bounded; [exact Scoped|exact(@below_mono n next _ Le Before)|
    exact(@below_mono n next _ Le L)|exact(@below_mono n next _ Le R)|exact Bout].
Qed.
Theorem exec_rewrite_sound pred nl rho cert check upd code loc s lhs rhs plan n log Q final w :
  symcheck_sound check ->policy_sound pred cert ->rewrite_updater_scoped upd ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  below n(qformula_vars lhs) ->below n(qformula_vars rhs) ->below n(plan_vars plan) ->
  (forall next,preserves_log(Q next)) ->
  exec_rewrite pred nl cert check upd code loc s lhs rhs plan n log Q=(true,final) ->log_valid pred nl final ->
  (exists pc,subperm pc(wperm w) /\formula_meaning pred rho[]lhs(wmem w)pc) /\program_post pred nl rho n w Q.
Proof.
  intros Solver Policy Scoped Model Wf Bound L R Plan Keep Run Valid.
  destruct(@consume_hybrid_sound_bounded pred nl rho cert check(fun _=>false)s w(Formal lhs)plan log
    (fun residual ll=>rewrite_produce pred nl check upd code loc s lhs rhs n residual ll Q)final n
    Solver Policy Model Wf Bound L Plan ltac:(intros residual ll v H; apply rewrite_produce_keeps_log; assumption)Run Valid)
    as[pc[out[ll[lf[Sub[Pre[Residual[Wout[Bout[End[Vl Vf]]]]]]]]]]].
  split; [exists pc; auto|].
  exact(@rewrite_produce_sound pred nl rho check upd code loc s lhs rhs n out ll Q lf w Solver Scoped Model Bound L R Wout Bout Keep End Vf).
Qed.
Definition empty_rewrite_updater : rewrite_updater := fun _ _ _ _ _ _=>[].
Lemma empty_rewrite_updater_scoped : rewrite_updater_scoped empty_rewrite_updater.
Proof. intros code loc before lhs rhs after n B L R A x H; contradiction. Qed.
