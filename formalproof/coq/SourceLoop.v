From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport EvalWellFormed ProductionBinders MemoryFrame ProgramExec ConsumeBounds SourceCall
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopEntry LoopControl Havoc HavocExit LoopAfter LocalFrame.
Import ListNotations.
Set Implicit Arguments.

Definition consume_loop_entry pred nl cert check keep (select : plan_selector) s invariant guard n log
    (Q : nat -> continuation) :=
  ceval Executing check s guard n log (fun answer=>
    consume_hybrid pred nl cert check keep (checks_only s (output_state answer)) invariant
      (select s [] (next_symbol answer)) (output_log answer) (Q (next_symbol answer))).
Lemma consume_loop_entry_keeps_log pred nl cert check keep select s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(consume_loop_entry pred nl cert check keep select s invariant guard n log Q)).
Proof.
  intros Keep; apply ceval_keeps_log; intros out vc Member; apply consume_hybrid_keeps_log; [apply Keep|exact Member].
Qed.
Theorem consume_loop_entry_sound pred nl rho cert check keep select s w invariant guard n log Q final :
  symcheck_sound check -> policy_sound pred cert -> selector_scoped select ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  (forall next, preserves_log(Q next)) ->
  consume_loop_entry pred nl cert check keep select s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  (exists value, cevaluates rho w guard value) /\
  exists rho1 next pc out ll lf,
    agrees_below n rho rho1 /\ n<=next /\ subperm pc (wperm w) /\
    hybrid_meaning pred nl rho w invariant pc /\
    symbolic_models pred rho1 (freeze out) (transfer w pc) /\ heap_wf(freeze out) /\ bounded_state next out /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Select Model Wf Bs Bi Bg Keep Run Valid.
  set (K := fun answer=>consume_hybrid pred nl cert check keep (checks_only s (output_state answer)) invariant
    (select s [] (next_symbol answer)) (output_log answer) (Q(next_symbol answer))).
  assert (kont_keeps_log K) as KK.
  { intros out vc Member; apply consume_hybrid_keeps_log; [apply Keep|exact Member]. }
  destruct (@ceval_sound_wf guard pred nl rho Executing check s w n log K final
    Sound Model Wf Bs Bg ltac:(discriminate) KK Run Valid)
    as [rho1 [answer [last [A [Le [Ba [Bt [Ma [Wa [Guard [Next Vf]]]]]]]]]]].
  assert (models pred nl rho1 (checks_only s (output_state answer)) w) as Original.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A)); exact Model. }
  assert (below(next_symbol answer)(plan_vars(select s [] (next_symbol answer)))) as Bplan.
  { apply Select; [exact (@below_mono n (next_symbol answer) _ Le Bs)|intros x H; contradiction]. }
  destruct (@consume_hybrid_sound_bounded pred nl rho1 cert check keep (checks_only s (output_state answer)) w invariant
    (select s [] (next_symbol answer)) (output_log answer) (Q(next_symbol answer)) last (next_symbol answer)
    Sound Policy Original Wf (@below_mono n (next_symbol answer) _ Le Bs) (@below_mono n (next_symbol answer) _ Le Bi)
    Bplan (Keep(next_symbol answer)) Next Vf)
    as [pc [out [ll [lf [Sub [Inv [Frame [Wo [Bo [End [Vl Vlf]]]]]]]]]]].
  split; [exists (denote rho1(output_value answer)); exact Guard|].
  assert (hybrid_meaning pred nl rho w invariant pc) as Inv0.
  { apply (@hybrid_meaning_agree invariant pred nl rho rho1 w pc (bounded_agreement Bi A)); exact Inv. }
  exists rho1,(next_symbol answer),pc,out,ll,lf; tauto.
Qed.
Definition source_loop_after pred nl cert check keep selected select s invariant guard n log Q :=
  consume_loop_entry pred nl cert check keep select s invariant guard n log (fun next out ll=>
    reconstruct_loop_exit check selected out invariant guard next ll Q).
Lemma source_loop_after_keeps_log pred nl cert check keep selected select s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(source_loop_after pred nl cert check keep selected select s invariant guard n log Q)).
Proof.
  intros Keep; apply consume_loop_entry_keeps_log; intro next; intros out ll v H;
    apply reconstruct_loop_exit_keeps_log; assumption.
Qed.

(* Full two-attempt control flow of the source loop rule. keep_body selects
   retained local storage; keep_consume is the imprecise consume projection.
   selected identifies storage whose values the loop may modify. The theorem
   below extracts actual evidence; general frame analysis is still needed to
   apply exit reconstruction after arbitrarily many concrete iterations. *)
Definition exec_source_loop pred nl cert check wu cu specs code loc keep_body keep_consume selected select
    s invariant guard body n log Q :=
  let '(seed,next) := loop_seed keep_body selected s n in
  loop_checks s loc guard
    (fun ll=>check_framed_body pred nl cert check wu cu specs code keep_consume select seed invariant guard body next ll)
    (fun ll=>source_loop_after pred nl cert check keep_consume selected select s invariant guard n ll Q) log.
Lemma exec_source_loop_keeps_log pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q)).
Proof.
  intros Keep v Member; unfold exec_source_loop; destruct (loop_seed kb selected s n).
  apply loop_checks_keeps_log.
  - intros ll vc H; apply check_framed_body_keeps_log,H.
  - intros ll vc H; apply source_loop_after_keeps_log; assumption.
  - exact Member.
Qed.
Theorem exec_source_loop_evidence pred nl impl rho cert check wu cu specs code loc kb kc selected select
    s w invariant guard body n log Q final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  (forall next, preserves_log(Q next)) ->
  exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q=(true,final) ->
  log_valid pred nl final ->
  exists rb lb,
    check_framed_body pred nl cert check wu cu specs code kc select (fst(loop_seed kb selected s n))
      invariant guard body (snd(loop_seed kb selected s n)) log=(rb,lb) /\ log_valid pred nl lb /\
    (rb=false -> cevaluates rho w guard 0) /\
    (exists value, cevaluates rho w guard value) /\
    exists rho1 next pc out ll lf,
      agrees_below n rho rho1 /\ n<=next /\ subperm pc (wperm w) /\ hybrid_meaning pred nl rho w invariant pc /\
      symbolic_models pred rho1 (freeze out) (transfer w pc) /\ heap_wf(freeze out) /\ bounded_state next out /\
      reconstruct_loop_exit check selected out invariant guard next ll Q=(true,lf) /\
      log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Interfaces Select Model Wf Bs Bi Bg Keep Run Valid.
  unfold exec_source_loop in Run; destruct (loop_seed kb selected s n) as [seed ns] eqn:Seed.
  destruct (@loop_checks_sound pred nl rho s w loc guard
    (fun ll=>check_framed_body pred nl cert check wu cu specs code kc select seed invariant guard body ns ll)
    (fun ll=>source_loop_after pred nl cert check kc selected select s invariant guard n ll Q) log final
    Model ltac:(intros ll v H; apply source_loop_after_keeps_log; assumption) Run Valid)
    as [rb [lb [la [Body [After [Vb [Va [Recovery Precise]]]]]]]].
  destruct (@consume_loop_entry_sound pred nl rho cert check kc select s w invariant guard n lb
    (fun next out ll=>reconstruct_loop_exit check selected out invariant guard next ll Q) la
    (program_solver Interfaces) (program_policy Interfaces) Select Model Wf Bs Bi Bg
    ltac:(intros next out ll v H; apply reconstruct_loop_exit_keeps_log; assumption) After Va) as [Guard Rest].
  exists rb,lb; cbn; split; [exact Body|]. split; [exact Vb|]. split; [exact Recovery|]. split; assumption.
Qed.
