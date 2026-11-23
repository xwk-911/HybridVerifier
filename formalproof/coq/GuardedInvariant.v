From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds EvalWellFormed
  HybridContracts WellFormedCPS.
Import ListNotations.
Set Implicit Arguments.

(* The GVC0 condition interpretation of I AND guard: produce the resource
   invariant, evaluate the Boolean condition in Producing mode and assume it.
   This does not elaborate guard into an additional ordinary resource assertion.
   QCP surface pure assertions with implicit ownership still require the shared
   elaboration interface recorded in correction 4. *)
Definition produce_guarded check s invariant guard n log (Q : nat -> continuation) :=
  produce_hybrid check s invariant n log (fun next out ll=>
    ceval Producing check out guard next ll (fun answer=>
      Q (next_symbol answer) (assume (output_state answer) (truthy(output_value answer))) (output_log answer))).
Lemma produce_guarded_keeps_log check s invariant guard n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd(produce_guarded check s invariant guard n log Q)).
Proof.
  intros Keep; apply produce_hybrid_keeps_log; intros next out ll v H.
  apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H].
Qed.
Theorem produce_guarded_sound pred nl rho check s w invariant guard value n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard value -> value<>0 -> (forall next, preserves_log(Q next)) ->
  produce_guarded check s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\
    heap_wf(freeze out) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero Keep Run Valid.
  set (Tail := fun next out ll=>ceval Producing check out guard next ll (fun answer=>
    Q (next_symbol answer) (assume (output_state answer) (truthy(output_value answer))) (output_log answer))).
  assert (forall next, preserves_log(Tail next)) as KT.
  { intros next out ll v H; apply ceval_keeps_log; [intros answer vc Member; apply Keep,Member|exact H]. }
  destruct (@produce_hybrid_sound pred nl rho check s w invariant n po pc log Tail final
    Sound Model Wf Bs Bi Heap Subo Inv Subc D KT Run Valid)
    as [rho1 [n1 [s1 [p1 [l1 [f1 [A1 [Le1 [B1 [M1 [W1 [H1 [J1 [Next [Vl1 Vf1]]]]]]]]]]]]]]].
  assert (cevaluates rho1 w guard value) as Eval1.
  { eapply cevaluates_agree; [exact (bounded_agreement Bg A1)|exact Eval]. }
  set (K := fun answer=>Q (next_symbol answer) (assume (output_state answer) (truthy(output_value answer))) (output_log answer)).
  assert (kont_keeps_log K) as KK by (intros answer vc H; apply Keep,H).
  destruct (@ceval_sound_wf guard pred nl rho1 Producing check s1 w n1 l1 K f1
    Sound M1 W1 B1 (@below_mono n n1 _ Le1 Bg) ltac:(intros _; exists value; exact Eval1) KK Next Vf1)
    as [rho2 [out [lf [A2 [Le2 [Bo [Bt [Mo [Wo [Guard [End Vf]]]]]]]]]]].
  assert (denote rho2 (output_value out)=value) as Value by (eapply cevaluates_deterministic; eauto).
  assert (models pred nl rho2 (assume(output_state out)(truthy(output_value out))) w) as Ma.
  { apply assume_models; split; [exact Mo|]. cbn; rewrite Value; exact Nonzero. }
  exists rho2,(next_symbol out),(assume(output_state out)(truthy(output_value out))),(output_log out),lf.
  split; [intros x H; rewrite A2; [apply A1,H|lia]|]. split; [lia|]. split.
  - apply assume_bounded; [exact Bo|apply truthy_bounded,Bt].
  - split; [exact Ma|]. split; [exact Wo|]. split; [exact End|]. split; [|exact Vf].
    eapply valid_sublog; [|exact Vf]. intros vc H; pose proof (KK out vc H) as Kept; rewrite End in Kept; exact Kept.
Qed.
Definition well_formed_guarded check s invariant guard n log (Q : nat -> continuation) :=
  produce_guarded check s invariant guard n log (fun n1 out l1=>
    produce_guarded check (with_pi s (pi(freeze out))) invariant guard n1 l1 Q).
Lemma well_formed_guarded_keeps_log check s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(well_formed_guarded check s invariant guard n log Q)).
Proof.
  intros Keep; apply produce_guarded_keeps_log; intros next out ll; apply produce_guarded_keeps_log,Keep.
Qed.
Theorem well_formed_guarded_sound pred nl rho check s w invariant guard value n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard value -> value<>0 -> (forall next, preserves_log(Q next)) ->
  well_formed_guarded check s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\
    heap_wf(freeze out) /\ Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero Keep Run Valid.
  set (Tail := fun n1 out l1=>produce_guarded check (with_pi s (pi(freeze out))) invariant guard n1 l1 Q).
  assert (forall next, preserves_log(Tail next)) as KT.
  { intros next out ll; apply produce_guarded_keeps_log,Keep. }
  destruct (@produce_guarded_sound pred nl rho check s w invariant guard value n po pc log Tail final
    Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Eval Nonzero KT Run Valid)
    as [rho1 [n1 [s1 [l1 [f1 [A1 [Le1 [B1 [M1 [W1 [Next [Vl1 Vf1]]]]]]]]]]]].
  assert (models pred nl rho1 (with_pi s (pi(freeze s1))) w) as Restart.
  { apply replace_pi_models.
    - apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A1)); exact Model.
    - exact (proj1(proj2(proj2(proj2 M1)))). }
  assert (bounded_state n1 (with_pi s (pi(freeze s1)))) as Br.
  { apply replace_pi_from_bounded; [exact (@below_mono n n1 _ Le1 Bs)|exact B1]. }
  assert (heap_meaning pred rho1 (h(freeze s)) (wmem w) po) as Hr.
  { apply (@heap_agree pred rho rho1 (h(freeze s)) (bounded_agreement (bound_h Bs) A1)); exact Heap. }
  assert (hybrid_meaning pred nl rho1 w invariant pc) as Ir.
  { apply (@hybrid_meaning_agree invariant pred nl rho rho1 w pc (bounded_agreement Bi A1)); exact Inv. }
  assert (cevaluates rho1 w guard value) as Er.
  { eapply cevaluates_agree; [exact (bounded_agreement Bg A1)|exact Eval]. }
  destruct (@produce_guarded_sound pred nl rho1 check (with_pi s (pi(freeze s1))) w invariant guard value n1 po pc l1 Q f1
    Sound Restart Wf Br (@below_mono n n1 _ Le1 Bi) (@below_mono n n1 _ Le1 Bg) Hr Subo Ir Subc D Er Nonzero Keep Next Vf1)
    as [rho2 [n2 [s2 [l2 [f2 [A2 [Le2 [B2 [M2 [W2 [End [Vl2 Vf2]]]]]]]]]]]].
  exists rho2,n2,s2,l2,f2; split; [intros x H; rewrite A2; [apply A1,H|lia]|]. split; [lia|tauto].
Qed.
