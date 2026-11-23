From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume MemoryFrame
  ProgramExec ProgramEffects StorageShape Havoc.
Import ListNotations.
Set Implicit Arguments.
Definition untouched_resource pred rho before eff r := forall p,
  resource_meaning pred rho r (wmem before) p -> forall a, p a -> ~touches eff a.
Definition havoc_resource_scope (selected : resource -> bool) pred rho before eff calls r := match r with
  | Storage c => if selected r then ~call_touches calls (denote rho (address c))
      else untouched_resource pred rho before eff r
  | Predicate _ _ => untouched_resource pred rho before eff r end.
Definition havoc_scope selected pred rho before eff calls hs :=
  forall r, In r hs -> havoc_resource_scope selected pred rho before eff calls r.

Lemma unchanged_resource_from_effect pred rho r before after eff p :
  predicates_local pred -> effect_frame eff before after -> subperm p (wperm before) ->
  untouched_resource pred rho before eff r -> resource_meaning pred rho r (wmem before) p ->
  subperm p (wperm after) /\ resource_meaning pred rho r (wmem after) p.
Proof.
  intros Local Frame Sub Untouched Resource.
  assert (forall a, p a -> wperm after a /\ wmem before a=wmem after a) as Preserved.
  { intros a Own; apply (effects_away Frame); [apply Sub,Own|exact (Untouched p Resource a Own)]. }
  split; [intros a Own; exact (proj1 (Preserved a Own))|].
  apply (@resource_local pred rho r Local (wmem before)); [intros a Own; exact (proj2 (Preserved a Own))|exact Resource].
Qed.
Lemma resource_implies_storage_shape pred rho c before p :
  subperm p (wperm before) -> resource_meaning pred rho (Storage c) (wmem before) p ->
  storage_shape (match contents c with Some _=>true | None=>false end) before (denote rho (address c)) (ctype c).
Proof.
  intros Sub Resource; destruct c as [a T [v|]]; cbn in Resource |- *; destruct Resource as [N [Value Foot]].
  - split; [apply Sub,Foot; reflexivity|]. split; [exact N|exists (denote rho v); exact Value].
  - split; [apply Sub,Foot; reflexivity|]. split; [exact N|exact Value].
Qed.
Lemma changed_resource_from_shape selected pred rho c before after calls p :
  preserves_storage_outside (call_touches calls) before after -> selected (Storage c)=true ->
  ~call_touches calls (denote rho (address c)) -> subperm p (wperm before) ->
  resource_meaning pred rho (Storage c) (wmem before) p ->
  subperm p (wperm after) /\ havoc_resource_meaning selected pred rho (Storage c) (wmem after) p.
Proof.
  intros Shape Selected Private Sub Resource.
  pose proof (@resource_implies_storage_shape pred rho c before p Sub Resource) as Before.
  pose proof (Shape _ _ _ Private Before) as [Owned [Nonzero NewValue]].
  destruct c as [a T [v|]]; cbn in Resource,Owned,Nonzero,NewValue |- *; destruct Resource as [_ [_ Foot]].
  - rewrite Selected; split.
    + intros b H; apply Foot in H; subst b; exact Owned.
    + destruct NewValue as [new New]; exists new; split; [exact Nonzero|]. split; assumption.
  - split.
    + intros b H; apply Foot in H; subst b; exact Owned.
    + split; [exact Nonzero|]. split; assumption.
Qed.
Lemma havoc_resource_from_effect selected pred rho r before after eff calls p :
  predicates_local pred -> effect_frame eff before after -> preserves_storage_outside (call_touches calls) before after ->
  subperm p (wperm before) -> havoc_resource_scope selected pred rho before eff calls r ->
  resource_meaning pred rho r (wmem before) p ->
  subperm p (wperm after) /\ havoc_resource_meaning selected pred rho r (wmem after) p.
Proof.
  intros Local Frame Shape Sub Scope Resource; destruct r as [c|id args].
  - cbn in Scope; destruct (selected (Storage c)) eqn:Sel.
    + eapply changed_resource_from_shape; eauto.
    + destruct (@unchanged_resource_from_effect pred rho (Storage c) before after eff p Local Frame Sub Scope Resource) as [Own After].
      split; [exact Own|]. destruct c as [a T [v|]]; cbn; [rewrite Sel|]; exact After.
  - eapply unchanged_resource_from_effect; eauto.
Qed.
Theorem havoc_heap_shape_from_effect hs : forall selected pred rho before after eff calls p,
  predicates_local pred -> effect_frame eff before after -> preserves_storage_outside (call_touches calls) before after ->
  subperm p (wperm before) -> havoc_scope selected pred rho before eff calls hs ->
  heap_meaning pred rho hs (wmem before) p ->
  subperm p (wperm after) /\ havoc_heap_meaning selected pred rho hs (wmem after) p.
Proof.
  induction hs as [|r hs IH]; intros selected pred rho before after eff calls p Local Frame Shape Sub Scope Heap.
  - split; [intros a Own; exfalso; exact (Heap a Own)|exact Heap].
  - destruct Heap as [pr [ph [D [Join [R H]]]]].
    assert (subperm pr (wperm before)) as Sr by (intros a Own; apply Sub,Join; auto).
    assert (subperm ph (wperm before)) as Sh by (intros a Own; apply Sub,Join; auto).
    destruct (@havoc_resource_from_effect selected pred rho r before after eff calls pr
      Local Frame Shape Sr (Scope r (or_introl eq_refl)) R) as [Pr Rafter].
    destruct (IH selected pred rho before after eff calls ph Local Frame Shape Sh
      ltac:(intros r' Member; apply Scope; right; exact Member) H) as [Ph Hafter].
    split.
    + intros a Own; apply Join in Own; destruct Own; auto.
    + exists pr,ph; split; [exact D|]. split; [exact Join|]. split; assumption.
Qed.

(* All preservation premises above are supplied by an actual concrete prefix.
   The remaining scope condition says WHICH cells may change; it does not
   assume a state simulation or the soundness of the loop rule. *)
Theorem loop_prefix_supplies_havoc_shape pred specs impl rho guard body count before after eff hs p :
  predicates_local pred -> loop_effect_prefix pred specs impl rho guard body count before after eff ->
  subperm p (wperm before) -> heap_meaning pred rho hs (wmem before) p ->
  exists calls, Forall (observed_valid pred specs rho) calls /\ forall selected,
    havoc_scope selected pred rho before eff calls hs ->
    subperm p (wperm after) /\ havoc_heap_meaning selected pred rho hs (wmem after) p.
Proof.
  intros Local Prefix Sub Heap.
  destruct (@loop_prefix_preserves_storage pred specs impl rho guard body count before after eff Prefix)
    as [calls [Valid [Subset Shape]]].
  exists calls; split; [exact Valid|]. intros selected Scope.
  eapply havoc_heap_shape_from_effect; [exact Local|eapply loop_prefix_preserves_frame; exact Prefix|exact Shape|exact Sub|exact Scope|exact Heap].
Qed.
