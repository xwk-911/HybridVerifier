From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec SourceCall HybridContracts HybridProgram HybridPreconditions
  GuardedInvariant LoopBackedge LoopEntry LoopPrefixes Havoc LocalFrame HybridEffects HybridHavoc HybridLoopEffects SourceLoop.
Import ListNotations.
Set Implicit Arguments.

Theorem framed_body_calls_ready pred nl impl rho cert check wu cu specs code keep select s w invariant guard body
    value n po pc log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po -> subperm po(wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc(wperm w) ->
  cevaluates rho w guard value -> value<>0 ->
  check_framed_body pred nl cert check wu cu specs code keep select s invariant guard body n log=(true,final) ->
  log_valid pred nl final -> hybrid_calls_ready pred nl specs impl rho w body.
Proof.
  intros Interfaces Model Wf Bs Bi Bg Bb Heap Subo Inv Subc Guard NZ Run Valid.
  assert(local_frame_goal pred nl s invariant rho w)as Frame.
  { eapply(@check_local_frame_sound pred nl rho s w invariant log
      (fun seed ll=>check_guarded_body pred nl cert check wu cu specs code keep select seed invariant guard body n ll)final).
    - exact Model.
    - intros seed ll v H; apply check_guarded_body_keeps_log,H.
    - exact Run.
    - exact Valid. }
  unfold check_framed_body,check_local_frame in Run; cbn [addcheck]in Run.
  exact(@guarded_body_calls_ready pred nl impl rho cert check wu cu specs code keep select
    (State(freeze s)(HVC 0(freeze s)(local_frame_goal pred nl s invariant)::vcs s))w invariant guard body
    value n po pc (HVC 0(freeze s)(local_frame_goal pred nl s invariant)::log)final
    Interfaces Model Wf Bs Bi Bg Bb Heap Subo Inv Subc (Frame pc po Subc Inv Heap)Guard NZ Run Valid).
Qed.

Lemma effect_prefix_append_one pred nl specs impl rho guard body count initial before after events step value :
  hybrid_effect_prefix pred nl specs impl rho guard body count initial before events ->
  cevaluates rho before guard value -> value<>0 -> hybrid_effect_run pred nl specs impl rho before body after step ->
  hybrid_effect_prefix pred nl specs impl rho guard body(S count)initial after(events++step).
Proof.
  intro Prefix; induction Prefix; intros Guard NZ Run.
  - cbn; rewrite <- (app_nil_r step); econstructor; eauto; constructor.
  - rewrite <- app_assoc; econstructor; eauto.
Qed.
Lemma while_prefix_induction impl rho guard body (P:world->Prop) initial :
  P initial ->
  (forall before after v, P before -> cevaluates rho before guard v -> v<>0 ->
    program_runs impl rho before body after -> P after) ->
  forall count after, while_prefix impl rho guard body count initial after -> P after.
Proof.
  intros Base Step count after Prefix; induction Prefix; [exact Base|].
  apply IHPrefix; eapply Step; eauto.
Qed.

(* A fixed havoc seed is reinterpreted with fresh valuations at every
   concrete cutpoint. Neither its old local values nor one arbitrarily
   chosen symbolic valuation are carried through all iterations. *)
Theorem framed_cutpoint_from_seed pred nl impl rho cert check wu cu specs code kb kc selected select s initial
    invariant guard body n count reached events value pc log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s initial -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
  (exists rho1,agrees_below n rho rho1 /\ n<=snd(loop_seed kb selected s n) /\
    models pred nl rho1(fst(loop_seed kb selected s n))reached /\
    heap_wf(freeze(fst(loop_seed kb selected s n))) /\
    bounded_state(snd(loop_seed kb selected s n))(fst(loop_seed kb selected s n))) ->
  subperm pc(wperm reached) -> hybrid_meaning pred nl rho reached invariant pc ->
  cevaluates rho reached guard value -> value<>0 ->
  check_framed_body pred nl cert check wu cu specs code kc select (fst(loop_seed kb selected s n))
    invariant guard body (snd(loop_seed kb selected s n)) log=(true,final) -> log_valid pred nl final ->
  program_safe impl rho reached body /\ hybrid_calls_ready pred nl specs impl rho reached body /\
  forall after, program_runs impl rho reached body after ->
    (exists v,cevaluates rho after guard v) /\
    exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Interfaces Model Bs Bi Bg Bb Prefix SeedEvidence Sub Inv Guard NZ Run Valid.
  destruct SeedEvidence as[rho1 [Agree [Le [Seed [Wf Bound]]]]].
  pose proof Seed as [[po [Subo Heap]] Rest].
  assert(hybrid_meaning pred nl rho1 reached invariant pc)as I1.
  { apply(@hybrid_meaning_agree invariant pred nl rho rho1 reached pc (bounded_agreement Bi Agree)); exact Inv. }
  assert(cevaluates rho1 reached guard value)as G1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
  destruct(@framed_body_sound pred nl impl rho1 cert check wu cu specs code kc select
    (fst(loop_seed kb selected s n))reached invariant guard body value(snd(loop_seed kb selected s n))po pc log final
    Interfaces Seed Wf Bound (@below_mono _ _ _ Le Bi)(@below_mono _ _ _ Le Bg)(@below_mono _ _ _ Le Bb)
    Heap Subo I1 Sub G1 NZ Run Valid)as[Safe All].
  split.
  - eapply(@hybrid_safe_agree body specs impl rho1 rho reached); [intros z H; apply Agree,Bb,H|exact Safe].
  - split.
    + apply(@hybrid_calls_ready_rebase pred nl specs impl rho rho1 reached n body Agree Bb).
      exact(@framed_body_calls_ready pred nl impl rho1 cert check wu cu specs code kc select
        (fst(loop_seed kb selected s n))reached invariant guard body value(snd(loop_seed kb selected s n))po pc log final
        Interfaces Seed Wf Bound (@below_mono _ _ _ Le Bi)(@below_mono _ _ _ Le Bg)(@below_mono _ _ _ Le Bb)
        Heap Subo I1 Sub G1 NZ Run Valid).
    + intros after Actual.
      assert(program_runs impl rho1 reached body after)as Actual1.
      { eapply(@hybrid_runs_agree specs impl rho rho1); [exact Actual|exact(bounded_agreement Bb Agree)]. }
      destruct(All after Actual1)as[[v Gafter][pc' [Sub' Iafter]]]; split.
      * exists v; eapply cevaluates_agree; [intros z H; apply Agree,Bg,H|exact Gafter].
      * exists pc'; split; [exact Sub'|].
        apply(@hybrid_meaning_agree invariant pred nl rho rho1 after pc'(bounded_agreement Bi Agree)); exact Iafter.
Qed.

Theorem framed_cutpoint_step pred nl impl rho cert check wu cu specs code kb kc selected select s initial
    invariant guard body n count reached events value pc log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s initial -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
  traced_heap_scope selected pred rho initial events(filter kb(h(freeze s))) ->
  subperm pc(wperm reached) -> hybrid_meaning pred nl rho reached invariant pc ->
  cevaluates rho reached guard value -> value<>0 ->
  check_framed_body pred nl cert check wu cu specs code kc select (fst(loop_seed kb selected s n))
    invariant guard body (snd(loop_seed kb selected s n)) log=(true,final) -> log_valid pred nl final ->
  program_safe impl rho reached body /\ hybrid_calls_ready pred nl specs impl rho reached body /\
  forall after, program_runs impl rho reached body after ->
    (exists v,cevaluates rho after guard v) /\
    exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Interfaces Model Bs Bi Bg Bb Prefix Scope Sub Inv Guard NZ Run Valid.
  eapply framed_cutpoint_from_seed; try eassumption.
  eapply hybrid_prefix_body_seed; [exact(program_predicates Interfaces)|exact Prefix|exact Model|exact Bs|exact Scope].
Qed.

(* Scope is an explicit effect-analysis obligation, not an assumed
   invariant-preservation/safety theorem. Calls' consumed/protected regions
   are obtained from their actual checked preconditions and contracts. *)
Theorem checked_loop_prefixes_from_seeds pred nl impl rho cert check wu cu specs code kb kc selected select s initial
    invariant guard body n log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s initial -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (exists pc,subperm pc(wperm initial) /\ hybrid_meaning pred nl rho initial invariant pc) ->
  (exists value,cevaluates rho initial guard value) ->
  (forall count reached events, hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
    exists rho1,agrees_below n rho rho1 /\ n<=snd(loop_seed kb selected s n) /\
      models pred nl rho1(fst(loop_seed kb selected s n))reached /\
      heap_wf(freeze(fst(loop_seed kb selected s n))) /\
      bounded_state(snd(loop_seed kb selected s n))(fst(loop_seed kb selected s n))) ->
  check_framed_body pred nl cert check wu cu specs code kc select (fst(loop_seed kb selected s n))
    invariant guard body(snd(loop_seed kb selected s n))log=(true,final) -> log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after, while_prefix impl rho guard body count initial after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc) /\
    exists events,hybrid_effect_prefix pred nl specs impl rho guard body count initial after events.
Proof.
  intros Interfaces Model Bs Bi Bg Bb InitialInv InitialGuard Scope Run Valid.
  assert(forall count reached events value pc,
    hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
    subperm pc(wperm reached) -> hybrid_meaning pred nl rho reached invariant pc ->
    cevaluates rho reached guard value -> value<>0 ->
    program_safe impl rho reached body /\ hybrid_calls_ready pred nl specs impl rho reached body /\
    forall after,program_runs impl rho reached body after ->
      (exists v,cevaluates rho after guard v) /\
      exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc)as Step.
  { intros count reached events value pc Prefix Sub Inv Guard NZ.
    eapply framed_cutpoint_from_seed; eauto. }
  set(P:=fun reached=>
    (exists pc,subperm pc(wperm reached) /\ hybrid_meaning pred nl rho reached invariant pc) /\
    (exists value,cevaluates rho reached guard value) /\
    exists count events,hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events).
  assert(forall count after,while_prefix impl rho guard body count initial after -> P after)as PrefixFacts.
  { apply while_prefix_induction.
    - split; [exact InitialInv|]. split; [exact InitialGuard|]. exists 0,[]; constructor.
    - intros before after value [[pc [Sub Inv]][Guard [k [events Effects]]]] Enabled NZ Actual.
      destruct(Step k before events value pc Effects Sub Inv Enabled NZ)as[Safe [Ready All]].
      destruct(All after Actual)as[Gafter Iafter].
      destruct(@actual_hybrid_run_has_effects pred nl specs impl rho before body after
        (program_contracts Interfaces)Actual Ready)as[step EStep].
      split; [exact Iafter|]. split; [exact Gafter|].
      exists(S k),(events++step); eapply effect_prefix_append_one; eauto. }
  split.
  - intros count after Prefix; destruct(PrefixFacts count after Prefix)as[[pc [Sub Inv]][[value Guard][k [events Effects]]]].
    exists value; split; [exact Guard|]. intro NZ; exact(proj1(Step k after events value pc Effects Sub Inv Guard NZ)).
  - intros count after Prefix; split; [exact(proj1(PrefixFacts count after Prefix))|].
    eapply actual_prefix_has_hybrid_effects; [exact(program_contracts Interfaces)|exact Prefix|].
    intros k reached Actual value Guard NZ.
    destruct(PrefixFacts k reached Actual)as[[pc [Sub Inv]][G [j [events Effects]]]].
    exact(proj1(proj2(Step j reached events value pc Effects Sub Inv Guard NZ))).
Qed.

Theorem checked_framed_loop_prefixes pred nl impl rho cert check wu cu specs code kb kc selected select s initial
    invariant guard body n log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s initial -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (exists pc,subperm pc(wperm initial) /\ hybrid_meaning pred nl rho initial invariant pc) ->
  (exists value,cevaluates rho initial guard value) ->
  (forall count reached events, hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
    traced_heap_scope selected pred rho initial events(filter kb(h(freeze s)))) ->
  check_framed_body pred nl cert check wu cu specs code kc select (fst(loop_seed kb selected s n))
    invariant guard body(snd(loop_seed kb selected s n))log=(true,final) -> log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after, while_prefix impl rho guard body count initial after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc) /\
    exists events,hybrid_effect_prefix pred nl specs impl rho guard body count initial after events.
Proof.
  intros Interfaces Model Bs Bi Bg Bb InitialInv InitialGuard Scope Run Valid.
  eapply checked_loop_prefixes_from_seeds; try eassumption.
  intros count reached events Prefix.
  eapply hybrid_prefix_body_seed; [exact(program_predicates Interfaces)|exact Prefix|exact Model|exact Bs|exact(Scope count reached events Prefix)].
Qed.

Fixpoint writes_only p := match p with
  | PSkip | PAssign _ _ _ _=>true | PCall _ _ _ _ _=>false
  | PSeq a b | PIf _ a b=>andb(writes_only a)(writes_only b) end.
Definition write_event event := match event with Wrote _=>True|_=>False end.
Lemma writes_only_effects pred nl specs impl rho before body after events :
  writes_only body=true -> hybrid_effect_run pred nl specs impl rho before body after events -> Forall write_event events.
Proof.
  intros Only Run; induction Run; cbn in Only; try discriminate.
  - constructor.
  - repeat constructor.
  - apply Bool.andb_true_iff in Only as[A B]; apply Forall_app; split; auto.
  - apply Bool.andb_true_iff in Only as[A B]; auto.
  - apply Bool.andb_true_iff in Only as[A B]; auto.
Qed.
Lemma writes_only_prefix_effects pred nl specs impl rho guard body count initial after events :
  writes_only body=true -> hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  Forall write_event events.
Proof.
  intros Only Prefix; induction Prefix; [constructor|]. apply Forall_app; split; [eapply writes_only_effects; eauto|exact IHPrefix].
Qed.
Theorem selected_storage_write_scope selected pred rho before events hs :
  Forall write_event events ->
  (forall r, In r hs -> exists c, r=Storage c /\ selected r=true) ->
  traced_heap_scope selected pred rho before events hs.
Proof.
  intros Writes Cells r Member; destruct(Cells r Member)as[c [-> Selected]].
  cbn; rewrite Selected. induction Writes; [constructor|].
  constructor; [destruct x; cbn in *; tauto|exact IHWrites].
Qed.

Lemma false_guard_prefix impl rho guard body initial count after :
  cevaluates rho initial guard 0 -> while_prefix impl rho guard body count initial after -> count=0 /\ after=initial.
Proof.
  intros Guard Prefix; inversion Prefix; subst; [auto|].
  exfalso; apply H0; eapply cevaluates_deterministic; eauto.
Qed.

(* This theorem starts at the actual source loop, including both attempts,
   entry consumption, the global VC log, and imprecise failure recovery. *)
Theorem source_loop_prefix_from_seeds pred nl impl rho cert check wu cu specs code loc kb kc selected select s initial
    invariant guard body n log Q final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s initial -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (forall next,preserves_log(Q next)) ->
  (forall count reached events,hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
    exists rho1,agrees_below n rho rho1 /\ n<=snd(loop_seed kb selected s n) /\
      models pred nl rho1(fst(loop_seed kb selected s n))reached /\
      heap_wf(freeze(fst(loop_seed kb selected s n))) /\
      bounded_state(snd(loop_seed kb selected s n))(fst(loop_seed kb selected s n))) ->
  exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q=(true,final) ->
  log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after,while_prefix impl rho guard body count initial after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc) /\
    exists events,hybrid_effect_prefix pred nl specs impl rho guard body count initial after events.
Proof.
  intros Interfaces Select Model Wf Bs Bi Bg Bb Keep Scope Run Valid.
  destruct(@exec_source_loop_evidence pred nl impl rho cert check wu cu specs code loc kb kc selected select
    s initial invariant guard body n log Q final Interfaces Select Model Wf Bs Bi Bg Keep Run Valid)
    as[rb[lb[Body[Vbody[Recovery[Guard[rho1[next[pc[out[ll[lf[Agree[Le[Sub[Inv Rest]]]]]]]]]]]]]]]].
  destruct rb.
  - eapply checked_loop_prefixes_from_seeds; eauto.
  - pose proof(Recovery eq_refl)as FalseGuard; split.
    + intros count after Prefix; destruct(false_guard_prefix FalseGuard Prefix)as[-> ->].
      exists 0; split; [exact FalseGuard|intros N; contradiction].
    + intros count after Prefix; destruct(false_guard_prefix FalseGuard Prefix)as[-> ->].
      split; [exists pc; auto|exists []; constructor].
Qed.

Theorem source_loop_prefix_sound pred nl impl rho cert check wu cu specs code loc kb kc selected select s initial
    invariant guard body n log Q final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s initial -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (forall next,preserves_log(Q next)) ->
  (forall count reached events,hybrid_effect_prefix pred nl specs impl rho guard body count initial reached events ->
    traced_heap_scope selected pred rho initial events(filter kb(h(freeze s)))) ->
  exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q=(true,final) ->
  log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after,while_prefix impl rho guard body count initial after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc) /\
    exists events,hybrid_effect_prefix pred nl specs impl rho guard body count initial after events.
Proof.
  intros Interfaces Select Model Wf Bs Bi Bg Bb Keep Scope Run Valid.
  eapply source_loop_prefix_from_seeds; try eassumption.
  intros count reached events Prefix.
  eapply hybrid_prefix_body_seed; [exact(program_predicates Interfaces)|exact Prefix|exact Model|exact Bs|exact(Scope count reached events Prefix)].
Qed.
