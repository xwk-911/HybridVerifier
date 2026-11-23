From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume.
Import ListNotations.
Set Implicit Arguments.

Fixpoint neq_storage (a : term) hs : list sprop :=
  match hs with
  | [] => []
  | Storage c :: rest => sprop_not (sprop_eq a (address c)) :: neq_storage a rest
  | Predicate _ _ :: rest => neq_storage a rest
  end.
Fixpoint sep_facts hs : list sprop :=
  match hs with
  | [] => []
  | Storage c :: rest => neq_storage (address c) rest ++ sep_facts rest
  | Predicate _ _ :: rest => sep_facts rest
  end.
Definition consolidate s := with_pi s (sep_facts (h (freeze s)) ++ pi (freeze s)).

Lemma storage_footprint pred rho c m p :
  resource_meaning pred rho (Storage c) m p -> p (denote rho (address c)).
Proof.
  destruct c as [a T [v|]]; cbn; intros [_ [_ Own]]; apply Own; reflexivity.
Qed.
Lemma heap_storage_footprint pred rho hs c m p :
  heap_meaning pred rho hs m p -> In (Storage c) hs -> p (denote rho (address c)).
Proof.
  revert p; induction hs as [|r hs IH]; intros p H Hin; [contradiction|].
  destruct H as [pa [pr [D [J [HR HT]]]]].
  apply J; destruct Hin as [E|Hin].
  - subst r; left; eapply storage_footprint; eauto.
  - right; eapply IH; eauto.
Qed.
Lemma neq_storage_sound pred rho a hs m p :
  heap_meaning pred rho hs m p -> ~ p (denote rho a) ->
  Forall (fun P => prop_meaning P rho) (neq_storage a hs).
Proof.
  revert p; induction hs as [|r hs IH]; intros p H Not; [constructor|].
  destruct H as [pa [pr [D [J [HR HT]]]]].
  assert (~ pr (denote rho a)) as Nrest by (intro Own; apply Not; apply J; auto).
  destruct r as [c|id ts]; cbn.
  - constructor.
    + intro Eq. apply Not; apply J; left; rewrite Eq; eapply storage_footprint; eauto.
    + eapply IH; eauto.
  - eapply IH; eauto.
Qed.
Theorem sep_facts_sound pred rho hs m p :
  heap_meaning pred rho hs m p -> Forall (fun P => prop_meaning P rho) (sep_facts hs).
Proof.
  revert p; induction hs as [|r hs IH]; intros p H; [constructor|].
  destruct H as [pa [pr [D [J [HR HT]]]]].
  destruct r as [c|id ts]; cbn.
  - apply Forall_app; split; [|eapply IH; eauto].
    eapply neq_storage_sound; [exact HT|].
    intro Own; apply (D (denote rho (address c))); [exact (@storage_footprint pred rho c m pa HR)|exact Own].
  - eapply IH; eauto.
Qed.
Theorem consolidate_sound pred nl rho s w :
  models pred nl rho s w -> models pred nl rho (consolidate s) w.
Proof.
  intros [HH [HO [HG [HP HN]]]].
  unfold consolidate,with_pi,models,snapshot_models; cbn.
  split; [exact HH|]. split; [exact HO|]. split; [exact HG|]. split; [|exact HN].
  apply Forall_app; split; [|exact HP]. destruct HH as [p [Sub H]].
  eapply sep_facts_sound; exact H.
Qed.
Theorem consolidate_heap_wf s : heap_wf (freeze s) -> heap_wf (freeze (consolidate s)).
Proof. exact (fun H => H). Qed.
