From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
  PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds
  WriteBounds ConsumeBounds MemoryFrame CallBoundary CallBounds ReturnCall FreshCall TemplateCall HybridContracts.
Import ListNotations.
Set Implicit Arguments.

(* An imprecise precondition's explicit phi footprint is NOT the complete
   callee effect footprint. Only private, unexposed caller storage is framed.
   The callee/private-region interface must establish these concrete facts;
   there is no assumed soundness of a symbolic execution rule here. *)
Record protected_call_effect (before : world) (protected : permission) (after : world) : Prop := {
  protected_memory : memory_agrees protected (wmem before) (wmem after);
  protected_permission : subperm protected (wperm after);
  protected_environment : wenv after = wenv before
}.
Definition hybrid_call_effect f before consumed protected after := match f with
  | Formal _ => call_frame_effect before consumed after
  | WithNL _ _ => protected_call_effect before protected after end.
Definition private_resources pred rho before keep protected := forall r p,
  keep r=true -> resource_meaning pred rho r (wmem before) p -> subperm p protected.
Lemma filtered_heap_is_private hs pred rho before keep protected p :
  private_resources pred rho before keep protected ->
  heap_meaning pred rho (filter keep hs) (wmem before) p -> subperm p protected.
Proof.
  intros Private; revert p; induction hs as [|r hs IH]; intros p Heap; cbn in Heap.
  - intros a Own; exfalso; exact (Heap a Own).
  - destruct (keep r) eqn:K.
    + destruct Heap as [pr [ph [D [Join [R H]]]]].
      intros a Own; apply Join in Own; destruct Own as [Own|Own].
      * exact (Private r pr K R a Own).
      * exact (IH ph H a Own).
    + exact (IH p Heap).
Qed.
Lemma protected_heap_after_call pred rho hs before after protected p :
  predicates_local pred -> protected_call_effect before protected after -> subperm p protected ->
  heap_meaning pred rho hs (wmem before) p ->
  heap_meaning pred rho hs (wmem after) p /\ subperm p (wperm after).
Proof.
  intros Local Effect Sub Heap; split.
  - apply (@heap_local pred rho hs Local (wmem before)); [|exact Heap].
    intros a Own; apply (protected_memory Effect),Sub,Own.
  - intros a Own; apply (protected_permission Effect),Sub,Own.
Qed.
Lemma private_residual_boundary pred nl rho keep s before consumed protected after :
  predicates_local pred -> private_resources pred rho before keep protected ->
  protected_call_effect before protected after ->
  symbolic_models pred rho (freeze s) (transfer before consumed) ->
  models pred nl rho (call_post_boundary (hybrid_residual keep s)) after.
Proof.
  intros Local Private Effect Frame.
  pose proof (@hybrid_residual_symbolic pred rho keep s (transfer before consumed) Frame)
    as [[p [Sub Heap]] [Opt [Env Path]]].
  assert (subperm p protected) as Protected.
  { eapply filtered_heap_is_private; [exact Private|exact Heap]. }
  destruct (@protected_heap_after_call pred rho (h (freeze (hybrid_residual keep s))) before after protected p
    Local Effect Protected Heap) as [After Owned].
  apply reattach_updated_nl; [|constructor].
  split; [exists p; split; assumption|]. split; [constructor|].
  split; [rewrite (protected_environment Effect); exact Env|exact Path].
Qed.
Definition retained_region pre before consumed protected := match pre with
  | Formal _ => subtract_perm (wperm before) consumed | WithNL _ _ => protected end.
Definition framed_residual pred nl rho before pre pc protected residual po :=
  subperm po (subtract_perm (wperm before) pc) /\
  subperm po (retained_region pre before pc protected) /\
  heap_meaning pred rho (h (freeze residual)) (wmem before) po /\
  forall after, hybrid_call_effect pre before pc protected after ->
    models pred nl rho (call_post_boundary residual) after /\
    heap_meaning pred rho (h (freeze residual)) (wmem after) po /\ subperm po (wperm after).

Theorem consume_hybrid_call_frame pred nl rho cert check keep s before pre plan n protected log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  private_resources pred rho before keep protected ->
  models pred nl rho s before -> heap_wf (freeze s) -> bounded_state n s ->
  below n (hybrid_vars pre) -> below n (plan_vars plan) -> preserves_log Q ->
  consume_hybrid pred nl cert check keep s pre plan log Q=(true,final) -> log_valid pred nl final ->
  exists pc residual po ll lf,
    subperm pc (wperm before) /\ hybrid_meaning pred nl rho before pre pc /\
    framed_residual pred nl rho before pre pc protected residual po /\
    heap_wf (freeze residual) /\ bounded_state n residual /\
    Q residual ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Local Private Model Wf Bs Bpre Bplan Keep Run Valid.
  destruct pre as [f|atom f].
  - destruct (@consume_hybrid_sound_bounded pred nl rho cert check keep s before (Formal f) plan log Q final n
      Sound Policy Model Wf Bs Bpre Bplan Keep Run Valid)
      as [pc [residual [ll [lf [Sub [Pre [Frame [Wr [Br [End [Vl Vf]]]]]]]]]]].
    pose proof Frame as [[po [Subo Heap]] _].
    exists pc,residual,po,ll,lf; split; [exact Sub|]. split; [exact Pre|]. split.
    + split; [exact Subo|]. split; [exact Subo|]. split; [exact Heap|]. intros after Effect; split.
      * eapply call_post_boundary_sound; eauto.
      * split.
        -- eapply assertion_after_call; [apply heap_local; exact Local|exact Effect|exact Subo|exact Heap].
        -- intros a Own; apply (call_frame_permission Effect),Subo,Own.
    + tauto.
  - cbn [hybrid_vars] in Bpre; apply below_app in Bpre as [Bn Bf].
    cbn [consume_hybrid addcheck] in Run.
    set (first := State (freeze s) (HVC 0 (freeze s) (hybrid_goal pred nl (WithNL atom f))::vcs s)).
    set (initial_log := HVC 0 (freeze s) (hybrid_goal pred nl (WithNL atom f))::log).
    set (Tail := fun out l=>Q (hybrid_residual keep out) l).
    assert (preserves_log Tail) as KT by (intros out l v H; apply Keep,H).
    assert (log_valid pred nl initial_log) as Vi.
    { eapply valid_sublog; [|exact Valid]. intros v H.
      pose proof (@consume_assertion_keeps_log pred cert check first f plan initial_log Tail KT v H) as Kept.
      change (consume_assertion pred cert check first f plan initial_log Tail=(true,final)) in Run.
      rewrite Run in Kept; exact Kept. }
    assert (nl_holds nl rho atom before) as NL.
    { pose proof (@addcheck_log_requires_frozen_goal pred nl s 0 (hybrid_goal pred nl (WithNL atom f)) log Vi rho before Model)
        as [p [Sub [N F]]]; exact N. }
    destruct (@consume_hybrid_sound_bounded pred nl rho cert check keep first before (Formal f) plan initial_log Tail final n
      Sound Policy Model Wf Bs Bf Bplan KT Run Valid)
      as [pc [out [ll [lf [Sub [Pre [Frame [Wo [Bo [End [Vl Vf]]]]]]]]]]].
    pose proof (@hybrid_residual_symbolic pred rho keep out (transfer before pc) Frame) as [[po [Subo Heap]] _].
    assert (subperm po protected) as Protected.
    { exact (@filtered_heap_is_private (h (freeze out)) pred rho before keep protected po Private Heap). }
    exists pc,(hybrid_residual keep out),po,ll,lf; split; [exact Sub|]. split; [split; assumption|]. split.
    + split; [exact Subo|]. split; [exact Protected|]. split; [exact Heap|]. intros after Effect; split.
      * eapply private_residual_boundary; eauto.
      * eapply protected_heap_after_call; eauto.
    + split; [apply hybrid_residual_wf|]. split; [apply hybrid_residual_bounded,Bo|]. tauto.
Qed.

(* This is the contract portion of a call, before assignment of its return
   value. Source argument/result substitution and the caller's destination
   write remain the responsibilities of the enclosing call rule. *)
Definition hybrid_contract_call pred nl cert check keep s pre plan post n log Q :=
  consume_hybrid pred nl cert check keep s pre plan log
    (fun residual ll => produce_hybrid check (call_post_boundary residual) post n ll Q).
Lemma hybrid_contract_call_keeps_log pred nl cert check keep s pre plan post n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (hybrid_contract_call pred nl cert check keep s pre plan post n log Q)).
Proof.
  intros Keep; apply consume_hybrid_keeps_log; intros residual ll; apply produce_hybrid_keeps_log,Keep.
Qed.
Definition returned_disjoint pre before consumed protected returned := match pre with
  | Formal _ => disjoint returned (subtract_perm (wperm before) consumed)
  | WithNL _ _ => disjoint returned protected end.
Theorem hybrid_contract_call_sound pred nl rho cert check keep s before after pre plan post n protected pp log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  private_resources pred rho before keep protected ->
  models pred nl rho s before -> heap_wf (freeze s) -> bounded_state n s ->
  below n (hybrid_vars pre) -> below n (plan_vars plan) -> below n (hybrid_vars post) ->
  (forall pc, subperm pc (wperm before) -> hybrid_meaning pred nl rho before pre pc ->
    hybrid_call_effect pre before pc protected after /\
    hybrid_meaning pred nl rho after post pp /\ subperm pp (wperm after) /\
    returned_disjoint pre before pc protected pp) ->
  (forall next, preserves_log (Q next)) ->
  hybrid_contract_call pred nl cert check keep s pre plan post n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out after /\
    heap_wf (freeze out) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Local Private Model Wf Bs Bpre Bplan Bpost Contract Keep Run Valid.
  set (Tail := fun residual ll => produce_hybrid check (call_post_boundary residual) post n ll Q).
  assert (preserves_log Tail) as KT by (intros residual ll; apply produce_hybrid_keeps_log,Keep).
  destruct (@consume_hybrid_call_frame pred nl rho cert check keep s before pre plan n protected log Tail final
    Sound Policy Local Private Model Wf Bs Bpre Bplan KT Run Valid)
    as [pc [residual [po [ll [lf [Sub [Pre [[Subo [Region [Heap Frame]]] [Wr [Br [PostRun [Vl Vf]]]]]]]]]]]].
  destruct (Contract pc Sub Pre) as [Effect [Post [Subp D]]].
  destruct (Frame after Effect) as [Mr [Hr Sr]].
  assert (disjoint pp po) as Disjoint.
  { intros a Hp Ho; destruct pre; apply (D a Hp),Region,Ho. }
  destruct (@produce_hybrid_sound pred nl rho check (call_post_boundary residual) after post n po pp ll Q lf
    Sound Mr Wr (@empty_eta_bounded n residual Br) Bpost Hr Sr Post Subp Disjoint Keep PostRun Vf)
    as [rho' [next [out [pout [local_log [after_log [Agree [Le [Bound [M [Wo [Hout [Join [End [Vlocal Vafter]]]]]]]]]]]]]]].
  exists rho',next,out,local_log,after_log; tauto.
Qed.

Definition hybrid_return_call pred nl cert check keep upd code before s event pre plan post n log Q :=
  hybrid_contract_call pred nl cert check keep s pre plan post n log
    (fun next returned ll => template_return_cps pred check upd code before event next returned ll Q).
Lemma hybrid_return_call_keeps_log pred nl cert check keep upd code before s event pre plan post n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (hybrid_return_call pred nl cert check keep upd code before s event pre plan post n log Q)).
Proof.
  intros Keep; apply hybrid_contract_call_keeps_log; intros next returned ll; apply template_return_keeps_log,Keep.
Qed.
Theorem hybrid_return_call_sound pred nl rho cert check keep upd code before s event pre plan post n protected pp
    impl w middle log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  call_updater_sound pred nl (interpreted_call impl) upd -> call_updater_scoped upd ->
  private_resources pred rho w keep protected ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n before -> bounded_state n s -> below n (hybrid_vars pre) ->
  below n (plan_vars plan) -> below n (hybrid_vars post) ->
  below n (terms_vars (call_arguments event)) -> below n (term_vars (call_destination event)) ->
  below n (term_vars (call_result event)) -> interpreted_call impl rho event w middle ->
  (forall pc, subperm pc (wperm w) -> hybrid_meaning pred nl rho w pre pc ->
    hybrid_call_effect pre w pc protected middle /\ hybrid_meaning pred nl rho middle post pp /\
    subperm pp (wperm middle) /\ returned_disjoint pre w pc protected pp) ->
  (forall next, preserves_log (Q next)) ->
  hybrid_return_call pred nl cert check keep upd code before s event pre plan post n log Q=(true,final) ->
  log_valid pred nl final ->
  exists rho' next out w' ll lf,
    agrees_below n rho rho' /\ n<=next /\
    concrete_write middle (denote rho (call_destination event)) (call_destination_type event) (denote rho (call_result event)) w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Local Update Scope Private Before Model Wf Bb Bs Bpre Bplan Bpost Bargs Bd Bv Step Contract Keep Run Valid.
  destruct (@hybrid_contract_call_sound pred nl rho cert check keep s w middle pre plan post n protected pp log
    (fun next returned ll => template_return_cps pred check upd code before event next returned ll Q) final
    Sound Policy Local Private Model Wf Bs Bpre Bplan Bpost Contract
    ltac:(intros next returned ll; apply template_return_keeps_log,Keep) Run Valid)
    as [rho' [next [returned [ll [lf [Agree [Le [Br [Mr [Wr [RetRun [Vl Vf]]]]]]]]]]]].
  assert (models pred nl rho' before w) as Before'.
  { apply (@snapshot_agree pred nl rho rho' (freeze before) w (bounded_agreement Bb Agree)); exact Before. }
  assert (interpreted_call impl rho' event w middle) as Step'.
  { unfold interpreted_call in *.
    rewrite <- (@terms_agree rho rho' (call_arguments event) (bounded_agreement Bargs Agree)),
      (@term_below_agree n rho rho' (call_result event) Bv Agree); exact Step. }
  destruct (@template_return_sound pred nl rho' check upd code before event next returned w middle impl ll Q lf
    Sound Local Update Scope Before' Mr Step' Wr (@below_mono n next _ Le Bb) Br
    (@below_mono n next _ Le Bargs) (@below_mono n next _ Le Bd) (@below_mono n next _ Le Bv)
    Keep RetRun Vf) as [out [w' [lw [Write [M [W [B [End Vw]]]]]]]].
  rewrite (@term_below_agree n rho rho' (call_destination event) Bd Agree),
    (@term_below_agree n rho rho' (call_result event) Bv Agree) in Write.
  exists rho',next,out,w',lw,lf; tauto.
Qed.
