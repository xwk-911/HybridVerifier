From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume.
Import ListNotations.
Set Implicit Arguments.

(* Resource production adds facts about existing concrete memory. It does not
   allocate memory or assume separation from optimistic caches. *)
Lemma heap_join pred rho extra old m pe po :
  heap_meaning pred rho extra m pe -> heap_meaning pred rho old m po -> disjoint pe po ->
  exists p, heap_meaning pred rho (extra ++ old) m p /\ joins pe po p.
Proof.
  revert pe; induction extra as [|r extra IH]; intros pe Extra Old D.
  - exists po; split; [exact Old|]. intros a; split; [auto|].
    intros [Impossible|H]; [exfalso; exact (Extra a Impossible)|exact H].
  - destruct Extra as [pa [pr [Dr [J [R Rest]]]]].
    assert (disjoint pr po) as Drest.
    { intros a Hr Ho; apply (D a); [apply J; auto|exact Ho]. }
    destruct (IH pr Rest Old Drest) as [pt [Heap Jt]].
    exists (union_perm pa pt); split.
    + exists pa,pt; split.
      * intros a Ha Ht; apply Jt in Ht; destruct Ht as [Hr|Ho].
        -- eapply Dr; eauto.
        -- apply (D a); [apply J; auto|exact Ho].
      * split; [intros a; reflexivity|auto].
    + intro a; unfold union_perm; rewrite (J a), (Jt a); tauto.
Qed.

Definition add_resources s rs := with_heaps s (rs ++ h (freeze s)) (hopt (freeze s)).
Definition production_frame pred rho s w rs := exists po pe,
  heap_meaning pred rho (h (freeze s)) (wmem w) po /\
  heap_meaning pred rho rs (wmem w) pe /\ disjoint pe po /\
  subperm po (wperm w) /\ subperm pe (wperm w).

Theorem produce_resources_sound pred nl rho s w rs :
  models pred nl rho s w -> production_frame pred rho s w rs ->
  models pred nl rho (add_resources s rs) w.
Proof.
  intros [_ [HO [HG [HP HN]]]] [po [pe [Old [Extra [D [Subo Sube]]]]]].
  destruct (@heap_join pred rho rs (h (freeze s)) (wmem w) pe po Extra Old D) as [p [Heap J]].
  unfold models,snapshot_models,add_resources,with_heaps; cbn.
  split.
  - exists p; split; [|exact Heap]. intros a H; apply J in H; destruct H; auto.
  - split; [exact HO|]. split; [exact HG|]. split; assumption.
Qed.

Definition produce_chunk s r := with_heaps s (r::h (freeze s)) (hopt (freeze s)).
Theorem produce_chunk_sound pred nl rho s w r :
  models pred nl rho s w ->
  (exists po pr, heap_meaning pred rho (h (freeze s)) (wmem w) po /\
    resource_meaning pred rho r (wmem w) pr /\ disjoint pr po /\
    subperm po (wperm w) /\ subperm pr (wperm w)) ->
  models pred nl rho (produce_chunk s r) w.
Proof.
  intros [_ [HO [HG [HP HN]]]] [po [pr [Old [Resource [D [Subo Subr]]]]]].
  unfold models,snapshot_models,produce_chunk,with_heaps; cbn.
  split.
  - exists (union_perm pr po); split.
    + intros a [H|H]; auto.
    + exists pr,po; split; [exact D|]. split; [intros a; reflexivity|auto].
  - split; [exact HO|]. split; [exact HG|]. split; assumption.
Qed.

(* These are exactly the source atomic rules AFTER expand has produced its
   symbolic output. Correctness of expand itself is a separate pending proof;
   production_frame is a premise about available concrete resources, not an
   axiom saying the symbolic executor is sound. *)
Definition produce_expanded s rs P := with_pi (add_resources s rs) (P::pi (freeze s)).
Theorem produce_expanded_sound pred nl rho s w rs P :
  models pred nl rho s w -> production_frame pred rho s w rs -> prop_meaning P rho ->
  models pred nl rho (produce_expanded s rs P) w.
Proof.
  intros Model Frame Pure.
  destruct (@produce_resources_sound pred nl rho s w rs Model Frame) as [HH [HO [HG [HP HN]]]].
  unfold models,snapshot_models,produce_expanded,with_pi,add_resources,with_heaps in *; cbn in *.
  split; [exact HH|]. split; [exact HO|]. split; [exact HG|]. split; [constructor; assumption|exact HN].
Qed.
Definition produce_nl s n := with_mode (with_eta s (n::eta (freeze s))) true.
Theorem produce_nl_sound pred nl rho s w n :
  models pred nl rho s w -> nl_holds nl rho n w -> models pred nl rho (produce_nl s n) w.
Proof.
  intros [HH [HO [HG [HP HN]]]] N.
  unfold models,snapshot_models,produce_nl,with_mode,with_eta; cbn.
  split; [exact HH|]. split; [exact HO|]. split; [exact HG|]. split; [exact HP|constructor; assumption].
Qed.
Theorem produce_chunk_heap_wf s r : heap_wf (freeze s) -> heap_wf (freeze (produce_chunk s r)).
Proof. exact (fun H => H). Qed.
Theorem produce_expanded_heap_wf s rs P : heap_wf (freeze s) -> heap_wf (freeze (produce_expanded s rs P)).
Proof. exact (fun H => H). Qed.
Theorem produce_nl_heap_wf s n : heap_wf (freeze s) -> heap_wf (freeze (produce_nl s n)).
Proof. intros [H _]; split; [exact H|discriminate]. Qed.
