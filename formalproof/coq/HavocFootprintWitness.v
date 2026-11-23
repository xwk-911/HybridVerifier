From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume
  QuantifiedSupport ProductionBinders WriteBounds ResourceFilter Havoc.
Import ListNotations.
Set Implicit Arguments.

(* Havoc changes stored symbolic values, never the chosen SL footprint.
   Keep that same witness visible to the local-frame verification condition. *)
Theorem loop_seed_same_footprint keep selected pred nl rho s n w p :
  bounded_state n s -> subperm p (wperm w) ->
  havoc_heap_meaning selected pred rho (filter keep (h (freeze s))) (wmem w) p ->
  env_matches rho (gamma (freeze s)) (wenv w) -> Forall (fun P => prop_meaning P rho) (pi (freeze s)) ->
  exists rho', agrees_below n rho rho' /\ n<=snd (loop_seed keep selected s n) /\
    models pred nl rho' (fst (loop_seed keep selected s n)) w /\
    heap_wf (freeze (fst (loop_seed keep selected s n))) /\
    bounded_state (snd (loop_seed keep selected s n)) (fst (loop_seed keep selected s n)) /\
    heap_meaning pred rho' (h(freeze(fst(loop_seed keep selected s n)))) (wmem w) p.
Proof.
  intros Bs Sub Shape Env Path.
  assert (below n (flat_map resource_vars (filter keep (h (freeze s))))) as Bh.
  { apply filtered_resources_bounded,bound_h,Bs. }
  destruct (@havoc_heap_realizes (filter keep (h (freeze s))) selected pred rho n (wmem w) p Bh Shape) as [rho' [Agree Heap]].
  pose proof (@havoc_heap_monotone (filter keep (h (freeze s))) selected n) as Le.
  pose proof (@havoc_heap_bounded (filter keep (h (freeze s))) selected n Bh) as Bound.
  unfold loop_seed; destruct (havoc_heap selected (filter keep (h (freeze s))) n) as [hs next] eqn:E; cbn in Heap,Le,Bound |- *.
  assert (env_matches rho' (gamma (freeze s)) (wenv w)) as Env'.
  { apply Forall_forall; intros xt Member; apply Forall_forall with (x:=xt) in Env; [|exact Member].
    unfold env_matches in *; rewrite <- (@term_agree rho rho' (snd xt)); [exact Env|].
    apply bounded_agreement with (n:=n); [exact (@below_flat_member (nat * term) (fun xt => term_vars (snd xt)) n (gamma (freeze s)) xt (bound_gamma Bs) Member)|exact Agree]. }
  assert (Forall (fun P => prop_meaning P rho') (pi (freeze s))) as Path'.
  { apply Forall_forall; intros P Member; apply Forall_forall with (x:=P) in Path; [|exact Member].
    assert (agree_on (prop_vars P) rho rho') as Ap.
    { intros x Hx; symmetry; apply Agree,Bs; unfold snapshot_vars; repeat rewrite in_app_iff; right; right; right; left.
      apply in_flat_map; exists P; auto. }
    exact (proj1 (prop_stable P Ap) Path). }
  exists rho'; split; [exact Agree|]. split; [exact Le|]. split.
  - split; [exists p; auto|]. split; [constructor|]. split; [exact Env'|]. split; [exact Path'|constructor].
  - split; [split; [constructor|reflexivity]|].
    split; [|exact Heap].
    unfold bounded_state,snapshot_vars; cbn. intros x Hx; repeat rewrite in_app_iff in Hx; cbn in Hx.
    destruct Hx as [Hh|[Hg|[Hp|[]]]]; [apply Bound,Hh| |].
    + assert (x<n) by (apply (bound_gamma Bs); exact Hg); lia.
    + assert (x<n) by (apply Bs; unfold snapshot_vars; repeat rewrite in_app_iff; tauto); lia.
Qed.

