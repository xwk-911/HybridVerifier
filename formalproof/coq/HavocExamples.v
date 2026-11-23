From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume
  Havoc SourceExamples.
Import ListNotations.

(* p and old are distinct LOCAL STORAGE CELLS, not the pointers they contain.
   Both initially contain the same pointer value; only p is modified. *)
Definition two_locals := [Storage (Cell (Lit 1) 0 (Some (Sym 0)));
  Storage (Cell (Lit 2) 0 (Some (Sym 0)))].
Definition p_selected r := match r with Storage (Cell (Lit 1) _ _) => true | _ => false end.
Definition local_cells r := match r with
  Storage (Cell (Lit 1) _ _) | Storage (Cell (Lit 2) _ _) => true | _ => false end.
Definition historical_value := sprop_eq (Sym 0) (Lit 10).
Definition pointer_entry := State (Snapshot true [NLAtom 0 [Sym 0]]
  (two_locals ++ [Storage (Cell (Lit 3) 0 (Some (Lit 99)))])
  [Storage (Cell (Lit 3) 0 (Some (Lit 99)))] [(0,Lit 1);(1,Lit 2)] [historical_value]) [].
Definition pointer_seed := State (Snapshot false []
  [Storage (Cell (Lit 1) 0 (Some (Sym 1)));Storage (Cell (Lit 2) 0 (Some (Sym 0)))]
  [] [(0,Lit 1);(1,Lit 2)] [historical_value]) [].
Example havoc_changes_contents_not_addresses :
  loop_seed local_cells p_selected pointer_entry 1 = (pointer_seed,2).
Proof. reflexivity. Qed.
Example complete_invariant_seed_forgets_old_hybrid_context :
  isHybrid (freeze pointer_seed)=false /\ eta (freeze pointer_seed)=[] /\
  hopt (freeze pointer_seed)=[] /\ gamma (freeze pointer_seed)=gamma (freeze pointer_entry) /\
  pi (freeze pointer_seed)=pi (freeze pointer_entry).
Proof. repeat split; reflexivity. Qed.
Definition pointer_rho : valuation := fun _ => 10.
Definition pointer_memory (v : nat) : memory := fun a =>
  if Nat.eq_dec a 1 then Some (0,Some v)
  else if Nat.eq_dec a 2 then Some (0,Some 10) else None.
Definition pointer_permission : permission := fun a => a=1 \/ a=2.
Definition pointer_env : cenv := fun x => if Nat.eq_dec x 0 then Some 1
  else if Nat.eq_dec x 1 then Some 2 else None.
Definition pointer_world v := World (pointer_memory v) pointer_permission pointer_env.
Lemma pointer_shape v : havoc_heap_meaning p_selected no_pred pointer_rho
  (filter local_cells (h (freeze pointer_entry))) (wmem (pointer_world v)) pointer_permission.
Proof.
  exists (fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|].
  split; [intro a; reflexivity|]. split.
  - exists v; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - exists (fun a=>a=2),(fun _=>False); split; [intros a A F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
Qed.
Lemma pointer_entry_bounded : bounded_state 1 pointer_entry.
Proof. intros x H; cbn in H; destruct H as [<-|[<-|[<-|[<-|[]]]]]; lia. Qed.
Theorem arbitrary_modified_value_preserves_old_local v : exists rho',
  agrees_below 1 pointer_rho rho' /\ rho' 0=10 /\ rho' 1=v /\
  models no_pred read_nl rho' pointer_seed (pointer_world v) /\
  heap_wf (freeze pointer_seed) /\ bounded_state 2 pointer_seed.
Proof.
  destruct (@loop_seed_sound local_cells p_selected no_pred read_nl pointer_rho pointer_entry 1
    (pointer_world v) pointer_permission pointer_entry_bounded ltac:(intros a H; exact H)
    (pointer_shape v) ltac:(repeat constructor) ltac:(constructor; [reflexivity|constructor]))
    as [rho' [Agree [Le [Model [Wf B]]]]].
  change (models no_pred read_nl rho' pointer_seed (pointer_world v)) in Model.
  pose proof (@snapshot_resource_holds no_pred read_nl rho' (freeze pointer_seed) (pointer_world v)
    (Storage (Cell (Lit 1) 0 (Some (Sym 1)))) Model ltac:(left; left; reflexivity)) as Holds.
  pose proof (@storage_holds_cell no_pred rho' (pointer_world v) (Cell (Lit 1) 0 (Some (Sym 1))) Holds)
    as [_ [_ Value]].
  cbn in Value; assert (rho' 1=v) as Eq by congruence.
  exists rho'; split; [exact Agree|]. split; [apply Agree; lia|]. split; [congruence|]. split; [exact Model|]. split; [exact Wf|exact B].
Qed.
Example two_selected_locals_get_distinct_fresh_symbols :
  havoc_heap (fun _=>true) two_locals 1 =
    ([Storage (Cell (Lit 1) 0 (Some (Sym 1)));Storage (Cell (Lit 2) 0 (Some (Sym 2)))],3).
Proof. reflexivity. Qed.
Example havoc_does_not_invent_initialization :
  havoc_heap (fun _=>true) [Storage (Cell (Lit 1) 0 None)] 1 =
    ([Storage (Cell (Lit 1) 0 None)],1).
Proof. reflexivity. Qed.
