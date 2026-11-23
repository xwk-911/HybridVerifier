From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds.
Import ListNotations.
Set Implicit Arguments.

(* Fig. 16: produce once, then reproduce from the ORIGINAL state enriched
   only with the first pass's path condition. The second pass must NOT append
   a second copy of the first pass's resources. Fresh names and the global VC
   log, unlike the heap, advance through both passes. *)
Definition well_formed check s f n log (Q : nat -> continuation) :=
  produce_assertion check s f n log (fun n1 s1 l1 =>
    produce_assertion check (with_pi s (pi (freeze s1))) f n1 l1 Q).
Lemma well_formed_keeps_log check s f n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (well_formed check s f n log Q)).
Proof.
  intros Keep v H; unfold well_formed; apply produce_assertion_keeps_log; [|exact H].
  intros next out local vc Hin; apply produce_assertion_keeps_log; auto.
Qed.
Lemma replace_pi_models pred nl rho s w ps :
  models pred nl rho s w -> Forall (fun P=>prop_meaning P rho) ps ->
  models pred nl rho (with_pi s ps) w.
Proof. intros [H [O [G [_ N]]]] P; split; [exact H|]. split; [exact O|]. split; [exact G|]. split; assumption. Qed.
Lemma replace_pi_from_bounded n s other : bounded_state n s -> bounded_state n other ->
  bounded_state n (with_pi s (pi (freeze other))).
Proof.
  destruct s as [[b ns hs os gs ps] vs]; intros B O x H.
  unfold bounded_state,snapshot_vars,with_pi in *; cbn in H.
  repeat rewrite in_app_iff in H; destruct H as [H|[H|[H|[H|H]]]];
    [apply B|apply B|apply B|apply O|apply B]; repeat rewrite in_app_iff; tauto.
Qed.
Theorem well_formed_sound pred nl rho check s w f n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (qformula_vars f) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  formula_meaning pred rho [] f (wmem w) pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  well_formed check s f n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    heap_meaning pred rho' (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid.
  unfold well_formed in Run.
  assert (forall next, preserves_log (fun out local =>
    produce_assertion check (with_pi s (pi (freeze out))) f next local Q)) as KeepPass.
  { intros next out local v H; apply produce_assertion_keeps_log; auto. }
  destruct (@produce_assertion_sound pred nl rho check s w f n po pc log
    (fun n1 s1 l1=>produce_assertion check (with_pi s (pi (freeze s1))) f n1 l1 Q)
    final Sound Model Wf Bs Bf Old Subo Target Subc D KeepPass Run Valid)
    as [rho1 [n1 [s1 [p1 [l1 [last1 [A1 [Le1 [B1 [M1 [W1 [H1 [J1 [Run1 [V1 Vlast1]]]]]]]]]]]]]]].
  assert (models pred nl rho1 s w) as Mbase.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A1)); exact Model. }
  assert (models pred nl rho1 (with_pi s (pi (freeze s1))) w) as Mrestart.
  { apply replace_pi_models; [exact Mbase|]. exact (proj1 (proj2 (proj2 (proj2 M1)))). }
  assert (bounded_state n1 (with_pi s (pi (freeze s1)))) as Brestart.
  { apply replace_pi_from_bounded; [exact (@below_mono n n1 _ Le1 Bs)|exact B1]. }
  assert (heap_meaning pred rho1 (h (freeze (with_pi s (pi (freeze s1))))) (wmem w) po) as Old1.
  { apply (@heap_agree pred rho rho1 (h (freeze s)) (bounded_agreement (bound_h Bs) A1)); exact Old. }
  assert (formula_meaning pred rho1 [] f (wmem w) pc) as Target1.
  { apply (@formula_meaning_agree f pred rho rho1 [] (wmem w) pc (bounded_agreement Bf A1)); exact Target. }
  destruct (@produce_assertion_sound pred nl rho1 check (with_pi s (pi (freeze s1))) w f n1 po pc l1 Q
    last1 Sound Mrestart Wf Brestart (@below_mono n n1 _ Le1 Bf) Old1 Subo Target1 Subc D Keep Run1 Vlast1)
    as [rho2 [n2 [s2 [p2 [l2 [last2 [A2 [Le2 [B2 [M2 [W2 [H2 [J2 [Run2 [V2 Vlast2]]]]]]]]]]]]]]].
  exists rho2,n2,s2,p2,l2,last2; split.
  - intros x H; rewrite A2; [apply A1; exact H|lia].
  - split; [lia|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|].
    split; [exact H2|]. split; [exact J2|]. split; [exact Run2|]. split; assumption.
Qed.
