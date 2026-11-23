From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  ResourceFilter ResourceProduction QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds WriteBounds ConsumeBounds.
Import ListNotations.
Set Implicit Arguments.

(* The two TOP-LEVEL cases of the source contract interface. The symbolic
   formula supports its existing quantifiers and control structure. NL nested
   under such binders/branches still needs its own source-language integration. *)
Inductive hybrid_contract := Formal (f : qformula) | WithNL (n : nl_atom) (f : qformula).
Definition hybrid_vars f := match f with
  | Formal f => qformula_vars f | WithNL n f => terms_vars (nl_args n) ++ qformula_vars f end.
Definition hybrid_meaning pred nl rho w f p := match f with
  | Formal f => formula_meaning pred rho [] f (wmem w) p
  | WithNL n f => nl_holds nl rho n w /\ formula_meaning pred rho [] f (wmem w) p end.
Definition hybrid_goal pred nl f rho w := exists p, subperm p (wperm w) /\ hybrid_meaning pred nl rho w f p.
Definition hybrid_residual keep s := with_mode (with_heaps s (filter keep (h (freeze s))) []) true.
Definition consume_hybrid pred nl cert check keep s f plan log (Q : continuation) := match f with
  | Formal f => consume_assertion pred cert check s f plan log Q
  | WithNL n f => let '(s1,l1) := addcheck s 0 (hybrid_goal pred nl (WithNL n f)) log in
      consume_assertion pred cert check s1 f plan l1 (fun out l=>Q (hybrid_residual keep out) l) end.
Definition produce_hybrid check s f n log (Q : nat -> continuation) := match f with
  | Formal f => produce_assertion check s f n log Q
  | WithNL atom f => produce_assertion check (produce_nl s atom) f n log Q end.
Lemma hybrid_residual_symbolic pred rho keep s w : symbolic_models pred rho (freeze s) w ->
  symbolic_models pred rho (freeze (hybrid_residual keep s)) w.
Proof.
  intros [[p [Sub Heap]] [Opt [Env Path]]]; split.
  - destruct (@filter_heap_subperm pred rho keep (h (freeze s)) (wmem w) p Heap) as [q [Sq Hq]].
    exists q; split; [intros a H; apply Sub,Sq,H|exact Hq].
  - split; [constructor|]. split; assumption.
Qed.
Lemma hybrid_residual_wf keep s : heap_wf (freeze (hybrid_residual keep s)).
Proof. split; [constructor|discriminate]. Qed.
Lemma hybrid_residual_bounded keep s n : bounded_state n s -> bounded_state n (hybrid_residual keep s).
Proof.
  intro B; change (bounded_state n (with_heaps s (filter keep (h (freeze s))) [])).
  apply with_heaps_bounded; [exact B|apply filtered_resources_bounded,bound_h,B|intros x H; contradiction].
Qed.
Lemma consume_hybrid_keeps_log pred nl cert check keep s f plan log Q : preserves_log Q -> forall v, In v log ->
  In v (snd (consume_hybrid pred nl cert check keep s f plan log Q)).
Proof.
  intros Keep v H; destruct f; cbn [consume_hybrid addcheck].
  - apply consume_assertion_keeps_log; assumption.
  - apply consume_assertion_keeps_log; [intros out l vc Member; apply Keep,Member|right; exact H].
Qed.
Lemma produce_hybrid_keeps_log check s f n log Q : (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (produce_hybrid check s f n log Q)).
Proof. destruct f; apply produce_assertion_keeps_log. Qed.
Theorem consume_hybrid_sound pred nl rho cert check keep s w f plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  consume_hybrid pred nl cert check keep s f plan log Q=(true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ hybrid_meaning pred nl rho w f pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\ heap_wf (freeze out) /\
    Q out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Keep Run Valid; destruct f as [f|atom f]; cbn [consume_hybrid addcheck hybrid_meaning] in Run |- *.
  - exact (@consume_assertion_sound_wf pred nl rho cert check s w f plan log Q final Sound Policy Model Wf Keep Run Valid).
  - set (first := State (freeze s) (HVC 0 (freeze s) (hybrid_goal pred nl (WithNL atom f))::vcs s)).
    set (initial_log := HVC 0 (freeze s) (hybrid_goal pred nl (WithNL atom f))::log).
    set (Tail := fun out l=>Q (hybrid_residual keep out) l).
    assert (preserves_log Tail) as KT by (intros out l v H; apply Keep,H).
    assert (log_valid pred nl initial_log) as Vi.
    { eapply valid_sublog; [|exact Valid]. intros v H.
      pose proof (@consume_assertion_keeps_log pred cert check first f plan initial_log Tail KT v H) as Kept.
      change (consume_assertion pred cert check first f plan initial_log Tail=(true,final)) in Run.
      rewrite Run in Kept; exact Kept. }
    assert (nl_holds nl rho atom w) as NL.
    { pose proof (@addcheck_log_requires_frozen_goal pred nl s 0 (hybrid_goal pred nl (WithNL atom f)) log Vi rho w Model)
        as [p [Sub [N F]]]; exact N. }
    destruct (@consume_assertion_sound_wf pred nl rho cert check first w f plan initial_log Tail final
      Sound Policy Model Wf KT Run Valid) as [pc [out [ll [lf [Sub [Pre [Frame [Wo [End [Vl Vf]]]]]]]]]].
    exists pc,(hybrid_residual keep out),ll,lf; split; [exact Sub|]. split; [split; assumption|].
    split; [apply hybrid_residual_symbolic,Frame|]. split; [apply hybrid_residual_wf|]. split; [exact End|]. split; assumption.
Qed.
Theorem produce_hybrid_sound pred nl rho check s w f n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (hybrid_vars f) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  hybrid_meaning pred nl rho w f pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  produce_hybrid check s f n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\ heap_wf (freeze out) /\
    heap_meaning pred rho' (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid.
  destruct f as [f|atom f]; cbn [hybrid_vars hybrid_meaning produce_hybrid] in Bf,Target,Run |- *.
  - exact (@produce_assertion_sound pred nl rho check s w f n po pc log Q final Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid).
  - apply below_app in Bf as [Bn Bf]; destruct Target as [NL Target].
    exact (@produce_assertion_sound pred nl rho check (produce_nl s atom) w f n po pc log Q final Sound
      (@produce_nl_sound pred nl rho s w atom Model NL) (@produce_nl_heap_wf s atom Wf) (@produce_nl_bounded n s atom Bs Bn) Bf Old Subo Target Subc D Keep Run Valid).
Qed.

Lemma hybrid_meaning_agree f : forall pred nl rho rho' w p,
  agree_on (hybrid_vars f) rho rho' -> hybrid_meaning pred nl rho w f p <-> hybrid_meaning pred nl rho' w f p.
Proof.
  destruct f as [f|atom f]; intros pred nl rho rho' w p A; cbn in A |- *.
  - apply formula_meaning_agree,A.
  - apply agree_app in A as [An Af]; unfold nl_holds; rewrite (@terms_agree rho rho' (nl_args atom) An).
    rewrite (@formula_meaning_agree f pred rho rho' [] (wmem w) p Af); reflexivity.
Qed.
Theorem consume_hybrid_bounded_congruence pred nl cert check keep s f plan log Q Q' n :
  bounded_state n s -> below n (hybrid_vars f) -> below n (plan_vars plan) ->
  (forall out l, bounded_state n out -> Q out l=Q' out l) ->
  consume_hybrid pred nl cert check keep s f plan log Q=consume_hybrid pred nl cert check keep s f plan log Q'.
Proof.
  intros Bs Bf Bp Eq; destruct f as [f|atom f]; cbn [consume_hybrid addcheck] in *.
  - eapply consume_assertion_bounded_congruence; eauto.
  - apply below_app in Bf as [Bn Bf].
    apply (@consume_assertion_bounded_congruence pred cert check
      (State (freeze s) (HVC 0 (freeze s) (hybrid_goal pred nl (WithNL atom f))::vcs s)) f plan
      (HVC 0 (freeze s) (hybrid_goal pred nl (WithNL atom f))::log)
      (fun out l=>Q (hybrid_residual keep out) l) (fun out l=>Q' (hybrid_residual keep out) l) n Bs Bf Bp).
    intros out l Bound; apply Eq,hybrid_residual_bounded,Bound.
Qed.
Theorem consume_hybrid_sound_bounded pred nl rho cert check keep s w f plan log Q final n :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (hybrid_vars f) -> below n (plan_vars plan) -> preserves_log Q ->
  consume_hybrid pred nl cert check keep s f plan log Q=(true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ hybrid_meaning pred nl rho w f pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\ heap_wf (freeze out) /\ bounded_state n out /\
    Q out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Bs Bf Bp Keep Run Valid.
  assert (consume_hybrid pred nl cert check keep s f plan log Q=
    consume_hybrid pred nl cert check keep s f plan log (bounded_continuation n Q)) as Eq.
  { eapply consume_hybrid_bounded_congruence; [exact Bs|exact Bf|exact Bp|].
    intros out l B; unfold bounded_continuation; apply state_boundb_spec in B; rewrite B; reflexivity. }
  rewrite Eq in Run.
  destruct (@consume_hybrid_sound pred nl rho cert check keep s w f plan log (bounded_continuation n Q) final
    Sound Policy Model Wf (bounded_continuation_keeps n Keep) Run Valid)
    as [pc [out [ll [lf [Sub [Target [Frame [Wo [K [Vl Vf]]]]]]]]]].
  unfold bounded_continuation in K; destruct (state_boundb n out) eqn:B; [|discriminate].
  apply state_boundb_spec in B; exists pc,out,ll,lf; tauto.
Qed.
