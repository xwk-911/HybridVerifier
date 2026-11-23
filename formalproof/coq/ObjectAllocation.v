From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume MemoryFrame DeclarationCPS.
Import ListNotations.
Set Implicit Arguments.

(* Logical slots, with one type per slot. This is NOT a C byte-layout model.
   A future byte-layout refinement must justify the source sizeof intervals. *)
Definition slot_region base width : permission := fun a => base <= a /\ a < base + width.
Definition object_fresh w base width := base <> 0 /\
  forall a, slot_region base width a -> wmem w a = None /\ ~wperm w a.
Definition object_memory (m:memory) base (types:list nat) a :=
  if base <=? a then
    match nth_error types (a-base) with Some T => Some(T,None) | None => m a end
  else m a.
Definition object_world w base types := World (object_memory(wmem w)base types)
  (union_perm(wperm w)(slot_region base(length types)))(wenv w).
Inductive concrete_allocate : world -> list nat -> nat -> world -> Prop :=
  | Allocate_object w types base : types <> [] -> object_fresh w base(length types) ->
      concrete_allocate w types base(object_world w base types).
Lemma object_memory_outside m base types a : ~slot_region base(length types)a ->
  object_memory m base types a=m a.
Proof.
  intros Outside; unfold object_memory; destruct(base<=?a)eqn:B; [|reflexivity].
  apply Nat.leb_le in B; destruct(nth_error types(a-base))eqn:E; [|reflexivity].
  exfalso; apply Outside; split; [exact B|].
  assert(a-base<length types)by(apply nth_error_Some; rewrite E; discriminate); lia.
Qed.
Lemma object_memory_slot m base types i T : nth_error types i=Some T ->
  object_memory m base types(base+i)=Some(T,None).
Proof.
  intro E; unfold object_memory; assert((base <=? base+i)=true)as B by(apply Nat.leb_le; lia); rewrite B.
  replace(base+i-base)with i by lia; rewrite E; reflexivity.
Qed.
Theorem allocation_progress w types : finite_world w -> types<>[] ->
  exists base after,concrete_allocate w types base after.
Proof.
  intros[b Fin] Nonempty; exists(S b),(object_world w(S b)types); constructor; [exact Nonempty|].
  split; [lia|]. intros a[Lo Hi]; apply Fin; lia.
Qed.
Lemma allocation_finite w types base : finite_world w ->finite_world(object_world w base types).
Proof.
  intros[b Fin]; exists(Nat.max b(base+length types)); intros a Big.
  assert(~slot_region base(length types)a)as Outside by(unfold slot_region; lia).
  destruct(Fin a ltac:(lia))as[Mem Own]; split.
  - cbn; rewrite object_memory_outside; assumption.
  - intros[Old|New]; [exact(Own Old)|exact(Outside New)].
Qed.
Lemma allocation_preserves_owned w base types p : object_fresh w base(length types) ->
  subperm p(wperm w) -> memory_agrees p(wmem w)(wmem(object_world w base types)).
Proof.
  intros[Nonzero Fresh] Sub a Own; symmetry; apply object_memory_outside.
  intro New; exact(proj2(Fresh a New)(Sub a Own)).
Qed.
Theorem allocation_frames_assertion F w base types : assertion_local F ->
  object_fresh w base(length types) ->holds_in F w ->holds_in F(object_world w base types).
Proof.
  intros Local Fresh[p[Sub H]]; exists p; split; [intros a Own; left; apply Sub,Own|].
  eapply Local; [apply allocation_preserves_owned; eauto|exact H].
Qed.
Theorem allocation_frames_symbolic pred rho s w base types : predicates_local pred ->
  object_fresh w base(length types) ->symbolic_models pred rho s w ->
  symbolic_models pred rho s(object_world w base types).
Proof.
  intros Local Fresh[H[O[G P]]]; split.
  - apply allocation_frames_assertion; [apply heap_local,Local|exact Fresh|exact H].
  - split; [|split; assumption]. apply Forall_forall; intros r Member.
    apply Forall_forall with(x:=r)in O; [|exact Member].
    apply allocation_frames_assertion; [apply resource_local,Local|exact Fresh|exact O].
Qed.
Lemma fresh_region_disjoint w base width : object_fresh w base width ->
  disjoint(slot_region base width)(wperm w).
Proof. intros[N Fresh] a New Old; exact(proj2(Fresh a New)Old). Qed.

(* No H / H? disjointness premise occurs here. An optimistic chunk has its
   own footprint contained in old permissions and is framed independently. *)
Theorem allocation_frames_both_heaps pred rho s w base types : predicates_local pred ->
  object_fresh w base(length types) ->symbolic_models pred rho s w ->
  symbolic_models pred rho s(object_world w base types) /\
  (forall p,subperm p(wperm w) ->disjoint(slot_region base(length types))p).
Proof.
  intros Local Fresh Model; split; [eapply allocation_frames_symbolic; eauto|].
  intros p Sub a New Old; eapply fresh_region_disjoint; [exact Fresh|exact New|apply Sub,Old].
Qed.
Fixpoint object_chunks base types : list resource := match types with
  | []=>[] | T::rest=>Storage(Cell(Lit base)T None)::object_chunks(S base)rest end.
Lemma object_chunks_meaning pred rho m base types : base<>0 ->
  (forall i T,nth_error types i=Some T -> m(base+i)=Some(T,None)) ->
  heap_meaning pred rho(object_chunks base types)m(slot_region base(length types)).
Proof.
  revert base; induction types as[|T types IH]; intros base Nonzero Slots; cbn.
  - intros a[Lo Hi]; lia.
  - exists(fun a=>a=base),(slot_region(S base)(length types)); split.
    + intros a ->[Lo Hi]; lia.
    + split.
      * unfold joins,slot_region; intro a; split; intros H; lia.
      * split.
        -- cbn; split; [exact Nonzero|]. split; [exists None; specialize(Slots 0 T eq_refl); now rewrite Nat.add_0_r in Slots|intro a; reflexivity].
        -- apply IH; [lia|]. intros i U E; replace(S base+i)with(base+S i)by lia; apply Slots; exact E.
Qed.
Theorem allocation_produces_object pred rho w base types : base<>0 ->
  holds_in(heap_meaning pred rho(object_chunks base types))(object_world w base types).
Proof.
  intro Nonzero; exists(slot_region base(length types)); split; [intros a H; right; exact H|].
  apply object_chunks_meaning; [exact Nonzero|]. intros i T E; apply object_memory_slot,E.
Qed.

Definition live_region w base width := forall a,slot_region base width a ->exists cell,wmem w a=Some cell.
Theorem fresh_apart_live_region w fresh size old width : object_fresh w fresh size ->
  live_region w old width ->0<size ->0<width ->fresh+size<=old \/old+width<=fresh.
Proof.
  intros[N Fresh] Live Pos Width.
  destruct(le_dec(fresh+size)old)as[L|L]; [auto|].
  destruct(le_dec(old+width)fresh)as[R|R]; [auto|].
  assert(slot_region fresh size(Nat.max fresh old))as InNew by(unfold slot_region; lia).
  assert(slot_region old width(Nat.max fresh old))as InOld by(unfold slot_region; lia).
  destruct(Live _ InOld)as[c Mem]; destruct(Fresh _ InNew)as[Absent _]; congruence.
Qed.
Theorem fresh_not_allocated w fresh size old : object_fresh w fresh size ->0<size ->
  (exists c,wmem w old=Some c) ->fresh<>old.
Proof.
  intros[N Fresh] Pos[c Mem] Eq; subst old.
  destruct(Fresh fresh ltac:(unfold slot_region; lia))as[Absent _]; congruence.
Qed.
