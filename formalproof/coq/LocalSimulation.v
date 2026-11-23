From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Control.
Import ListNotations.
Set Implicit Arguments.

Record machine := Machine {
  mem : memory;
  owns : nat -> bool;
  result : nat
}.
Definition owned (s : machine) : permission := fun a => owns s a = true.
Definition load a T (s : machine) : option machine :=
  if owns s a then
    if Nat.eqb a 0 then None else
    match mem s a with
    | Some (U,Some v) => if Nat.eqb T U then Some (Machine (mem s) (owns s) v) else None
    | _ => None
    end
  else None.
Definition store a T v (s : machine) : option machine :=
  if owns s a then
    if Nat.eqb a 0 then None else
    match mem s a with
    | Some (U,_) => if Nat.eqb T U
        then Some (Machine (write (mem s) a T v) (owns s) (result s)) else None
    | _ => None
    end
  else None.

Lemma load_defined a T s v : owned s a -> a <> 0 -> mem s a = Some (T,Some v) ->
  load a T s = Some (Machine (mem s) (owns s) v).
Proof.
  unfold load, owned; intros H N M; rewrite H, M, Nat.eqb_refl.
  apply Nat.eqb_neq in N; now rewrite N.
Qed.
Lemma store_defined a T s v old : owned s a -> a <> 0 -> mem s a = Some (T,old) ->
  store a T v s = Some (Machine (write (mem s) a T v) (owns s) (result s)).
Proof.
  unfold store, owned; intros H N M; rewrite H, M, Nat.eqb_refl.
  apply Nat.eqb_neq in N; now rewrite N.
Qed.

(* Direct local simulation of Typst's two cached read cases. A source local
   variable uses this same rule after gamma resolves its address. *)
Theorem cached_read_refines_load rho s h ho a T t :
  models_state rho (mem s) (owned s) h ho ->
  (In (Cell a T (Some t)) h \/ In (Cell a T (Some t)) ho) ->
  load (denote rho a) T s = Some (Machine (mem s) (owns s) (denote rho t)).
Proof.
  intros H Hin; pose proof (@read_cached rho (mem s) (owned s) h ho a T t H Hin)
    as [Own [Nonzero Value]]. apply load_defined; auto.
Qed.

Theorem optimistic_read_refines_load rho s h ho a T x :
  models_state rho (mem s) (owned s) h ho ->
  Forall (cell_avoids x) h -> Forall (cell_avoids x) ho -> avoids x a ->
  (owned s (denote rho a) /\ denote rho a <> 0 /\
   exists v, mem s (denote rho a) = Some (T,Some v)) ->
  exists rho' s', load (denote rho a) T s = Some s' /\
    models_state rho' (mem s') (owned s') h (Cell a T (Some (Sym x)) :: ho) /\
    result s' = denote rho' (Sym x).
Proof.
  intros H Fh Fo Fa Access.
  destruct (@read_optimistic rho (mem s) (owned s) h ho a T x H Fh Fo Fa Access)
    as [v [rho' [E [Model [Val Read]]]]].
  exists rho', (Machine (mem s) (owns s) v).
  split.
  - apply load_defined; try tauto. subst rho'.
    rewrite (@denote_fresh rho x v a Fa) in Read; exact Read.
  - simpl; split; auto.
Qed.

Theorem symbolic_write_refines_store rho s h ho a T v old keep :
  models_state rho (mem s) (owned s) h ho ->
  owned s a -> a <> 0 -> mem s a = Some (T,old) ->
  (forall c, In c h \/ In c ho -> keep c = true -> addr rho c <> a) ->
  exists s', store a T v s = Some s' /\
    models_state rho (mem s') (owned s')
      (Cell (Lit a) T (Some (Lit v)) :: heap_rem keep h) (heap_rem keep ho).
Proof.
  intros H O N M K.
  exists (Machine (write (mem s) a T v) (owns s) (result s)); split.
  - eapply store_defined; eauto.
  - simpl; eapply write_after_consume; eauto.
Qed.

(* A complete proof for this primitive, via the reference verifier rather than
   a separately asserted primitive-soundness axiom. *)
Theorem cached_read_verified rho s h ho a T t fuel :
  models_state rho (mem s) (owned s) h ho ->
  (In (Cell a T (Some t)) h \/ In (Cell a T (Some t)) ho) ->
  result_ok (fun s' => result s' = denote rho t)
    (run fuel (Primitive (load (denote rho a) T)) s).
Proof.
  intros H Hin; apply vcgen_sound; simpl; [exact I|constructor|].
  rewrite (@cached_read_refines_load rho s h ho a T t H Hin); reflexivity.
Qed.

(* Non-vacuous VC boundary: the checker must justify the full read access
   from the frozen antecedent, before the optimistic cell is introduced. *)
Theorem checked_read_vc checker P s a T :
  checker_sound checker ->
  checker (VC P (fun s => owned s a /\ a <> 0 /\
    exists v, mem s a = Some (T,Some v))) = true -> P s ->
  exists t, load a T s = Some t.
Proof.
  intros Sound Checked Pre.
  destruct (Sound _ Checked s Pre) as [O [N [v M]]].
  exists (Machine (mem s) (owns s) v); apply load_defined; auto.
Qed.
