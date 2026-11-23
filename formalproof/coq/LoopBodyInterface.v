From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame ProgramExec SourceCall
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopEntry LocalFrame LoopControl Havoc HavocExit LoopAfter SourceLoop
  DeclarationCPS ScopedProgram ScopedSoundness.
Import ListNotations.
Set Implicit Arguments.

(* A structural-induction interface, NOT a new trusted oracle. The instances
   below discharge it from the old executor and the recursive lexical executor.
   The loop wrappers use the same source CPS, checks and global-log order. *)
Definition body_executor := state -> nat -> list hybrid_vc -> (nat->continuation) -> bool*list hybrid_vc.
Definition body_keeps_log (run:body_executor) := forall s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(run s n log Q)).
Definition body_sound pred nl (run:body_executor) vars (safe:valuation->world->Prop)
    (runs:valuation->world->world->Prop) := forall s w rho n log Q final,
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  (forall next,preserves_log(Q next)) ->run s n log Q=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->program_post pred nl rho n after Q.
Definition body_agrees vars (safe:valuation->world->Prop)(runs:valuation->world->world->Prop) :=
  (forall rho rho' w,agree_on vars rho rho' ->safe rho w ->safe rho' w) /\
  (forall rho rho' w after,agree_on vars rho rho' ->runs rho w after ->runs rho' w after).

Definition check_body_with pred nl cert check keep select (run:body_executor) s invariant guard n log :=
  run s n log(fun next out ll=>check_backedge pred nl cert check keep select out invariant guard next ll).
Definition check_guarded_with pred nl cert check keep select run s invariant guard n log :=
  well_formed_guarded check s invariant guard n log(fun next out ll=>
    check_body_with pred nl cert check keep select run out invariant guard next ll).
Definition check_framed_with pred nl cert check keep select run s invariant guard n log :=
  check_local_frame pred nl s invariant log(fun seed ll=>
    check_guarded_with pred nl cert check keep select run seed invariant guard n ll).
Definition exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q :=
  let '(seed,next):=loop_seed kb selected s n in
  loop_checks s loc guard
    (fun ll=>check_framed_with pred nl cert check kc select run seed invariant guard next ll)
    (fun ll=>source_loop_after pred nl cert check kc selected select s invariant guard n ll Q)log.

Lemma body_with_keeps_log pred nl cert check keep select run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(check_body_with pred nl cert check keep select run s invariant guard n log)).
Proof. intros Keep H; apply Keep; [intros next out ll vc Member; apply check_backedge_keeps_log,Member|exact H]. Qed.
Lemma guarded_with_keeps_log pred nl cert check keep select run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(check_guarded_with pred nl cert check keep select run s invariant guard n log)).
Proof. intros Keep; apply well_formed_guarded_keeps_log; intros next out ll vc H; apply body_with_keeps_log; assumption. Qed.
Lemma framed_with_keeps_log pred nl cert check keep select run s invariant guard n log v :
  body_keeps_log run ->In v log ->In v(snd(check_framed_with pred nl cert check keep select run s invariant guard n log)).
Proof. intros Keep; apply check_local_frame_keeps_log; intros seed ll vc H; apply guarded_with_keeps_log; assumption. Qed.
Lemma loop_with_keeps_log pred nl cert check kb kc selected select loc run s invariant guard n log Q v :
  body_keeps_log run ->(forall next,preserves_log(Q next)) ->In v log ->
  In v(snd(exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q)).
Proof.
  intros Body Keep H; unfold exec_loop_with; destruct(loop_seed kb selected s n).
  apply loop_checks_keeps_log; [intros ll vc Member; apply framed_with_keeps_log; assumption|
    intros ll vc Member; apply source_loop_after_keeps_log; assumption|exact H].
Qed.

Theorem body_with_sound pred nl cert check keep select run vars safe runs s w rho invariant guard n log final :
  symcheck_sound check ->policy_sound pred cert ->body_sound pred nl run vars safe runs ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->
  check_body_with pred nl cert check keep select run s invariant guard n log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Solver Policy Body Model Wf Bound Bvars Fin Bi Bg Run Valid.
  destruct(Body s w rho n log(fun next out ll=>check_backedge pred nl cert check keep select out invariant guard next ll)final
    Model Wf Bound Bvars Fin ltac:(intros next out ll v H; apply check_backedge_keeps_log,H)Run Valid)as[Safe All].
  split; [exact Safe|]. intros after Actual.
  destruct(All after Actual)as[rho1[next[out[ll[lf[Agree[Le[Mo[Wo[Bo[Next[Vl Vf]]]]]]]]]]]].
  destruct(@check_backedge_sound pred nl rho1 cert check keep select out after invariant guard next ll lf
    Solver Policy Mo Wo Bo(@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Next Vf)as[[value Guard][pc[Sub Inv]]].
  split.
  - exists value; eapply cevaluates_agree; [|exact Guard]. intros x H; apply Agree,Bg,H.
  - exists pc; split; [exact Sub|].
    apply(@hybrid_meaning_agree invariant pred nl rho rho1 after pc(bounded_agreement Bi Agree)); exact Inv.
Qed.
Theorem guarded_with_sound pred nl cert check keep select run vars safe runs s w rho invariant guard value n po pc log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  hybrid_meaning pred nl rho w invariant pc ->subperm pc(wperm w) ->disjoint pc po ->
  cevaluates rho w guard value ->value<>0 ->
  check_guarded_with pred nl cert check keep select run s invariant guard n log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Solver Policy Keep Body[SafeAgree RunsAgree]Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc D Guard NZ Run Valid.
  destruct(@well_formed_guarded_sound pred nl rho check s w invariant guard value n po pc log
    (fun next out ll=>check_body_with pred nl cert check keep select run out invariant guard next ll)final
    Solver Model Wf Bound Bi Bg Heap Subo Inv Subc D Guard NZ
    ltac:(intros next out ll v H; apply body_with_keeps_log; assumption)Run Valid)
    as[rho1[next[out[ll[lf[Agree[Le[Bo[Mo[Wo[Next[Vl Vf]]]]]]]]]]]].
  destruct(@body_with_sound pred nl cert check keep select run vars safe runs out w rho1 invariant guard next ll lf
    Solver Policy Body Mo Wo Bo(@below_mono n next _ Le Bvars)Fin
    (@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Next Vf)as[Safe All].
  split.
  - eapply SafeAgree; [intros x H; apply Agree,Bvars,H|exact Safe].
  - intros after Actual; assert(runs rho1 w after)as Actual1.
    { eapply RunsAgree; [exact(bounded_agreement Bvars Agree)|exact Actual]. }
    destruct(All after Actual1)as[[v Eval][p[Sub Target]]]; split.
    + exists v; eapply cevaluates_agree; [intros x H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sub|].
      apply(@hybrid_meaning_agree invariant pred nl rho rho1 after p(bounded_agreement Bi Agree)); exact Target.
Qed.
Theorem framed_with_sound pred nl cert check keep select run vars safe runs s w rho invariant guard value n po pc log final :
  symcheck_sound check ->policy_sound pred cert ->body_keeps_log run ->body_sound pred nl run vars safe runs ->body_agrees vars safe runs ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->finite_world w ->
  below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  hybrid_meaning pred nl rho w invariant pc ->subperm pc(wperm w) ->
  cevaluates rho w guard value ->value<>0 ->
  check_framed_with pred nl cert check keep select run s invariant guard n log=(true,final) ->log_valid pred nl final ->
  safe rho w /\forall after,runs rho w after ->(exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Solver Policy Keep Body Agree Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc Guard NZ Run Valid.
  assert(local_frame_goal pred nl s invariant rho w)as Frame.
  { eapply(@check_local_frame_sound pred nl rho s w invariant log
      (fun seed ll=>check_guarded_with pred nl cert check keep select run seed invariant guard n ll)final).
    - exact Model.
    - intros seed ll v H; apply guarded_with_keeps_log; assumption.
    - exact Run.
    - exact Valid. }
  unfold check_framed_with,check_local_frame in Run; cbn[addcheck]in Run.
  exact(@guarded_with_sound pred nl cert check keep select run vars safe runs
    (State(freeze s)(HVC 0(freeze s)(local_frame_goal pred nl s invariant)::vcs s))w rho invariant guard value n po pc
    (HVC 0(freeze s)(local_frame_goal pred nl s invariant)::log)final
    Solver Policy Keep Body Agree Model Wf Bound Bvars Fin Bi Bg Heap Subo Inv Subc(Frame pc po Subc Inv Heap)Guard NZ Run Valid).
Qed.

(* Exact equality, including both attempts, recovery and every generated VC. *)
Theorem old_loop_is_an_instance pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q :
  exec_loop_with pred nl cert check kb kc selected select loc
    (fun s n log Q=>exec_hybrid_program pred nl cert check wu cu specs code s body n log Q)s invariant guard n log Q =
  exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q.
Proof. reflexivity. Qed.
Definition lexical_body pred nl cert check wu cu du lu specs code body : body_executor :=
  fun s n log Q=>exec_lexical pred nl cert check wu cu du lu specs code s body n log Q.
Lemma lexical_body_keeps_log pred nl cert check wu cu du lu specs code body :
  body_keeps_log(lexical_body pred nl cert check wu cu du lu specs code body).
Proof. intros s n log Q Keep v Member; apply exec_lexical_keeps_log; assumption. Qed.
Lemma lexical_body_sound pred nl impl cert check wu cu du lu specs code body :
  lexical_interfaces pred nl cert check wu cu du lu specs impl ->
  body_sound pred nl(lexical_body pred nl cert check wu cu du lu specs code body)(lexical_vars specs body)
    (fun rho w=>lexical_safe impl rho w body)(fun rho w after=>lexical_runs impl rho w body after).
Proof. intros Interfaces s w rho n log Q final Model Wf Bs Bb Fin Keep Run Valid; eapply exec_lexical_sound; eassumption. Qed.
Lemma lexical_body_agrees specs impl body : body_agrees(lexical_vars specs body)
    (fun rho w=>lexical_safe impl rho w body)(fun rho w after=>lexical_runs impl rho w body after).
Proof.
  split.
  - intros rho rho' w Agree Safe; eapply lexical_safe_agree; eassumption.
  - intros rho rho' w after Agree Run; eapply lexical_runs_agree; eassumption.
Qed.

Theorem loop_with_evidence pred nl rho cert check loc kb kc selected select run s w invariant guard n log Q final :
  symcheck_sound check ->policy_sound pred cert ->selector_scoped select ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
  below n(hybrid_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
  exec_loop_with pred nl cert check kb kc selected select loc run s invariant guard n log Q=(true,final) ->log_valid pred nl final ->
  exists rb lb,
    check_framed_with pred nl cert check kc select run(fst(loop_seed kb selected s n))invariant guard(snd(loop_seed kb selected s n))log=(rb,lb) /\
    log_valid pred nl lb /\(rb=false ->cevaluates rho w guard 0) /\(exists value,cevaluates rho w guard value) /\
    exists rho1 next pc out ll lf,
      agrees_below n rho rho1 /\n<=next /\subperm pc(wperm w) /\hybrid_meaning pred nl rho w invariant pc /\
      symbolic_models pred rho1(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state next out /\
      reconstruct_loop_exit check selected out invariant guard next ll Q=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Solver Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  unfold exec_loop_with in Run; destruct(loop_seed kb selected s n)as[seed ns]eqn:Seed.
  destruct(@loop_checks_sound pred nl rho s w loc guard
    (fun ll=>check_framed_with pred nl cert check kc select run seed invariant guard ns ll)
    (fun ll=>source_loop_after pred nl cert check kc selected select s invariant guard n ll Q)log final
    Model ltac:(intros ll v H; apply source_loop_after_keeps_log; assumption)Run Valid)
    as[rb[lb[la[Body[After[Vb[Va[Recovery Precise]]]]]]]].
  destruct(@consume_loop_entry_sound pred nl rho cert check kc select s w invariant guard n lb
    (fun next out ll=>reconstruct_loop_exit check selected out invariant guard next ll Q)la
    Solver Policy Select Model Wf Bs Bi Bg
    ltac:(intros next out ll v H; apply reconstruct_loop_exit_keeps_log; assumption)After Va)as[Guard Rest].
  exists rb,lb; cbn; split; [exact Body|]. split; [exact Vb|]. split; [exact Recovery|]. split; assumption.
Qed.
