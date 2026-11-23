From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume
  ResourceFilter StorageConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds BranchCPS
  WriteBounds CallBounds Havoc.
Import ListNotations.
Set Implicit Arguments.

Fixpoint havoc_addresses (selected : resource -> bool) hs := match hs with
  | [] => []
  | r::rest => match r with
      | Storage c => if selected r then address c :: havoc_addresses selected rest
        else havoc_addresses selected rest
      | Predicate _ _ => havoc_addresses selected rest end end.
Definition cache_away (check : symcheck) ps targets r := match r with
  | Storage c => forallb (fun a=>check ps (sprop_not (sprop_eq (address c) a))) targets
  | Predicate _ _ => false end.
Definition havoc_exit_base check selected s := with_heaps (with_eta s []) []
  (filter (cache_away check (pi (freeze s)) (havoc_addresses selected (h (freeze s)))) (hopt (freeze s))).
Definition loop_exit_seed check selected s n :=
  let '(hs,next) := havoc_heap selected (h (freeze s)) n in
  (with_heaps (havoc_exit_base check selected s) hs (hopt (freeze (havoc_exit_base check selected s))),next).

(* A concrete frame condition, to be obtained from the loop body's writes and
   consumed footprint. It states no soundness property of a symbolic rule. *)
Record havoc_frame rho targets (before after : world) : Prop := HavocFrame {
  havoc_env : wenv after=wenv before;
  havoc_away : forall a, wperm before a ->
    (forall t, In t targets -> a<>denote rho t) ->
    wperm after a /\ wmem before a=wmem after a }.
Lemma cache_away_sound rho check ps targets c :
  symcheck_sound check -> Forall (fun P=>prop_meaning P rho) ps ->
  cache_away check ps targets (Storage c)=true ->
  forall t, In t targets -> denote rho (address c)<>denote rho t.
Proof.
  intros Sound Path Keep t Hin; unfold cache_away in Keep; apply forallb_forall with (x:=t) in Keep; [|exact Hin].
  exact (Sound _ _ Keep rho Path).
Qed.
Lemma kept_cache_after_havoc pred rho check ps targets before after c :
  symcheck_sound check -> Forall (fun P=>prop_meaning P rho) ps ->
  havoc_frame rho targets before after ->
  holds_in (resource_meaning pred rho (Storage c)) before ->
  cache_away check ps targets (Storage c)=true ->
  holds_in (resource_meaning pred rho (Storage c)) after.
Proof.
  intros Sound Path Frame [p [Sub Cell]] Kept.
  assert (forall a, p a -> a=denote rho (address c)) as Foot.
  { destruct c as [a T [v|]]; cbn in Cell |- *; destruct Cell as [_ [_ Own]]; intros b H; apply Own,H. }
  assert (forall a, p a -> wperm after a /\ wmem before a=wmem after a) as Preserved.
  { intros a H; apply (havoc_away Frame); [apply Sub,H|].
    rewrite (Foot a H); exact (@cache_away_sound rho check ps targets c Sound Path Kept). }
  exists p; split; [intros a H; exact (proj1 (Preserved a H))|].
  destruct c as [a T [v|]]; cbn in Cell |- *; destruct Cell as [N [Value Own]].
  - split; [exact N|]. split; [rewrite <- (proj2 (Preserved (denote rho a) ltac:(apply Own; reflexivity))); exact Value|exact Own].
  - split; [exact N|]. split; [rewrite <- (proj2 (Preserved (denote rho a) ltac:(apply Own; reflexivity))); exact Value|exact Own].
Qed.
Theorem havoc_exit_base_sound pred nl rho check selected s before after :
  symcheck_sound check -> symbolic_models pred rho (freeze s) before ->
  havoc_frame rho (havoc_addresses selected (h (freeze s))) before after ->
  models pred nl rho (havoc_exit_base check selected s) after.
Proof.
  intros Sound [_ [Opt [Env Path]]] Frame; split.
  - exists (fun _=>False); split; intros a H; contradiction.
  - split.
    + apply Forall_forall; intros r Member; apply filter_In in Member as [Member Keep].
      apply Forall_forall with (x:=r) in Opt; [|exact Member].
      destruct r as [c|]; [eapply kept_cache_after_havoc; eauto|discriminate].
    + split.
      * unfold env_matches in *; rewrite (havoc_env Frame); exact Env.
      * split; [exact Path|constructor].
Qed.
Lemma havoc_exit_base_bounded check selected s n : bounded_state n s ->
  bounded_state n (havoc_exit_base check selected s).
Proof.
  intro B; unfold havoc_exit_base; apply with_heaps_bounded.
  - apply empty_eta_bounded,B.
  - intros x H; contradiction.
  - apply filtered_resources_bounded,bound_hopt,B.
Qed.
Lemma havoc_exit_base_wf check selected s : heap_wf (freeze s) -> heap_wf (freeze (havoc_exit_base check selected s)).
Proof.
  intros [Storage Mode]; split.
  - apply Forall_forall; intros r Member; apply filter_In in Member as [Member Keep].
    destruct r; [exact I|discriminate].
  - intro Precise; cbn in Precise; unfold havoc_exit_base; cbn; rewrite (Mode Precise); reflexivity.
Qed.
Theorem loop_exit_seed_sound_footprint pred nl rho check selected s n before after p :
  symcheck_sound check -> symbolic_models pred rho (freeze s) before -> heap_wf (freeze s) -> bounded_state n s ->
  havoc_frame rho (havoc_addresses selected (h (freeze s))) before after ->
  havoc_heap_meaning selected pred rho (h (freeze s)) (wmem after) p -> subperm p (wperm after) ->
  exists rho', agrees_below n rho rho' /\ n<=snd (loop_exit_seed check selected s n) /\
    models pred nl rho' (fst (loop_exit_seed check selected s n)) after /\
    heap_wf (freeze (fst (loop_exit_seed check selected s n))) /\
    bounded_state (snd (loop_exit_seed check selected s n)) (fst (loop_exit_seed check selected s n)) /\
    heap_meaning pred rho' (h (freeze (fst (loop_exit_seed check selected s n)))) (wmem after) p.
Proof.
  intros Sound Symbolic Wf B Frame Shape Sub.
  pose proof (@havoc_exit_base_sound pred nl rho check selected s before after Sound Symbolic Frame) as Base.
  pose proof (@havoc_exit_base_bounded check selected s n B) as Bbase.
  pose proof (@havoc_exit_base_wf check selected s Wf) as Wbase.
  destruct (@havoc_heap_realizes (h (freeze s)) selected pred rho n (wmem after) p (bound_h B) Shape)
    as [rho' [Agree Heap]].
  pose proof (@havoc_heap_monotone (h (freeze s)) selected n) as Le.
  pose proof (@havoc_heap_bounded (h (freeze s)) selected n (bound_h B)) as Bh.
  assert (models pred nl rho' (havoc_exit_base check selected s) after) as Base'.
  { apply (@snapshot_agree pred nl rho rho' (freeze (havoc_exit_base check selected s)) after
      (bounded_agreement Bbase Agree)); exact Base. }
  unfold loop_exit_seed; destruct (havoc_heap selected (h (freeze s)) n) as [hs next]; cbn in Heap,Le,Bh |- *.
  exists rho'; split; [exact Agree|]. split; [exact Le|]. split.
  - destruct Base' as [_ Rest]; split; [exists p; auto|exact Rest].
  - split; [exact Wbase|]. split; [|exact Heap]. apply with_heaps_bounded.
    + exact (@below_mono n next _ Le Bbase).
    + exact Bh.
    + exact (@below_mono n next _ Le (bound_hopt Bbase)).
Qed.
Corollary loop_exit_seed_sound pred nl rho check selected s n before after p :
  symcheck_sound check -> symbolic_models pred rho (freeze s) before -> heap_wf (freeze s) -> bounded_state n s ->
  havoc_frame rho (havoc_addresses selected (h (freeze s))) before after ->
  havoc_heap_meaning selected pred rho (h (freeze s)) (wmem after) p -> subperm p (wperm after) ->
  exists rho', agrees_below n rho rho' /\ n<=snd (loop_exit_seed check selected s n) /\
    models pred nl rho' (fst (loop_exit_seed check selected s n)) after /\
    heap_wf (freeze (fst (loop_exit_seed check selected s n))) /\
    bounded_state (snd (loop_exit_seed check selected s n)) (fst (loop_exit_seed check selected s n)).
Proof.
  intros Sound Symbolic Wf B Frame Shape Sub.
  destruct (@loop_exit_seed_sound_footprint pred nl rho check selected s n before after p
    Sound Symbolic Wf B Frame Shape Sub) as [rho' H]. exists rho'; tauto.
Qed.
Lemma loop_exit_seed_mode check selected s n :
  isHybrid (freeze (fst (loop_exit_seed check selected s n)))=isHybrid (freeze s).
Proof. unfold loop_exit_seed; destruct (havoc_heap selected (h (freeze s)) n); reflexivity. Qed.
Lemma loop_exit_seed_clears_old_nl check selected s n :
  eta (freeze (fst (loop_exit_seed check selected s n)))=[].
Proof. unfold loop_exit_seed; destruct (havoc_heap selected (h (freeze s)) n); reflexivity. Qed.


(* The actual exit reconstruction composes this corrected effect boundary
   with the existing producer. f is the resolved invariant/exit assertion;
   source expression elaboration is a separate, still required connection. *)
Definition produce_loop_exit check selected s f n log (Q : nat -> continuation) :=
  let '(base,next) := loop_exit_seed check selected s n in
  produce_assertion check base f next log Q.
Lemma produce_loop_exit_keeps_log check selected s f n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (produce_loop_exit check selected s f n log Q)).
Proof.
  unfold produce_loop_exit; destruct (loop_exit_seed check selected s n) as [base next];
    apply produce_assertion_keeps_log.
Qed.

Theorem produce_loop_exit_sound pred nl rho check selected s f n before after po pc log Q final :
  symcheck_sound check -> symbolic_models pred rho (freeze s) before -> heap_wf (freeze s) ->
  bounded_state n s -> below n (qformula_vars f) ->
  havoc_frame rho (havoc_addresses selected (h (freeze s))) before after ->
  havoc_heap_meaning selected pred rho (h (freeze s)) (wmem after) po -> subperm po (wperm after) ->
  formula_meaning pred rho [] f (wmem after) pc -> subperm pc (wperm after) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  produce_loop_exit check selected s f n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out local_log after_log,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\
    models pred nl rho' out after /\ heap_wf (freeze out) /\
    Q next out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Symbolic Wf Bs Bf Frame Shape Subo Target Subc D Keep Run Valid.
  destruct (@loop_exit_seed_sound_footprint pred nl rho check selected s n before after po
    Sound Symbolic Wf Bs Frame Shape Subo) as [rho1 [A1 [Le1 [M1 [W1 [B1 H1]]]]]].
  unfold produce_loop_exit in Run; destruct (loop_exit_seed check selected s n) as [base n1];
    cbn in Le1,M1,W1,B1,H1.
  assert (formula_meaning pred rho1 [] f (wmem after) pc) as Target1.
  { apply (@formula_meaning_agree f pred rho rho1 [] (wmem after) pc (bounded_agreement Bf A1)); exact Target. }
  destruct (@produce_assertion_sound pred nl rho1 check base after f n1 po pc log Q final
    Sound M1 W1 B1 (@below_mono n n1 _ Le1 Bf) H1 Subo Target1 Subc D Keep Run Valid)
    as [rho2 [n2 [out [pout [local [last [A2 [Le2 [B2 [M2 [W2 [H2 [J2 [Run2 [Vl Va]]]]]]]]]]]]]]].
  exists rho2,n2,out,local,last; split.
  - intros x H; rewrite A2; [apply A1; exact H|lia].
  - split; [lia|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|].
    split; [exact Run2|]. split; assumption.
Qed.
