From Coq Require Import List Bool.
From HybridQCP Require Import SymbolicState.
Import ListNotations.

(* Refinement contracts for the native observer correction, not a C/JSON
   decoder proof. A trace contains abstract statement IDs. None is an unbound
   template; Some [] is a bound empty prefix and may never borrow live steps. *)
Definition seal_trace (source_bound:bool) (stored:option(list nat)) :=
  match stored with
  | Some prefix => Some prefix
  | None => if source_bound then Some [] else None
  end.
Definition render_trace source_bound stored live :=
  match seal_trace source_bound stored with Some prefix=>prefix | None=>live end.
Definition fill_trace source_bound stored incoming :=
  match seal_trace source_bound stored with Some prefix=>Some prefix | None=>incoming end.

Theorem bound_absent_trace_is_empty : seal_trace true None=Some [].
Proof. reflexivity. Qed.
Theorem bound_render_ignores_later_trace stored live1 live2 :
  render_trace true stored live1=render_trace true stored live2.
Proof. destruct stored; reflexivity. Qed.
Theorem explicit_empty_never_uses_live bound live :
  render_trace bound (Some []) live=[].
Proof. reflexivity. Qed.
Theorem explicit_prefix_keeps_all_steps bound prefix live :
  render_trace bound (Some prefix) live=prefix.
Proof. reflexivity. Qed.
Theorem unbound_template_still_uses_live live : render_trace false None live=live.
Proof. reflexivity. Qed.
Theorem bound_trace_cannot_be_extended stored incoming :
  fill_trace true stored incoming=seal_trace true stored.
Proof. destruct stored; reflexivity. Qed.
Theorem empty_prefix_cannot_be_filled bound incoming :
  fill_trace bound (Some []) incoming=Some [].
Proof. reflexivity. Qed.

(* The exact native manual VC key already binds its frozen snapshots, original
   premise/goal, aliases, kind and source location. The native serialization
   and hash are trusted representation interfaces; no collision-freedom or
   extraction theorem is assumed/proved here. In particular the observer's
   current annotation ID is deliberately not an identity input. *)
Record frozen_manual := FrozenManual {
  frozen_goal : hybrid_vc;
  frozen_manual_key : nat
}.
Definition manual_source_key (goal:frozen_manual) (_annotation_head:option nat) :=
  frozen_manual_key goal.
Definition manual_valid pred nl (goal:frozen_manual) (_annotation_head:option nat) :=
  vc_valid pred nl (frozen_goal goal).

Theorem manual_source_key_ignores_observer goal head1 head2 :
  manual_source_key goal head1=manual_source_key goal head2.
Proof. reflexivity. Qed.
Theorem manual_validity_ignores_observer pred nl goal head1 head2 :
  manual_valid pred nl goal head1 <-> manual_valid pred nl goal head2.
Proof. reflexivity. Qed.
Theorem observer_cannot_validate_false_goal pred nl goal head :
  ~vc_valid pred nl (frozen_goal goal) -> ~manual_valid pred nl goal head.
Proof. exact (fun Invalid=>Invalid). Qed.

Definition manual_checker_eligible (hybrid_source frozen_nl target_nl:bool)
    (_annotation_head:option nat) := hybrid_source || frozen_nl || target_nl.
Theorem checker_eligibility_ignores_observer hybrid_source frozen_nl target_nl head1 head2 :
  manual_checker_eligible hybrid_source frozen_nl target_nl head1 =
  manual_checker_eligible hybrid_source frozen_nl target_nl head2.
Proof. reflexivity. Qed.
Theorem pure_manual_cannot_borrow_later_nl head :
  manual_checker_eligible false false false head=false.
Proof. reflexivity. Qed.

Print Assumptions bound_absent_trace_is_empty.
Print Assumptions bound_render_ignores_later_trace.
Print Assumptions explicit_empty_never_uses_live.
Print Assumptions explicit_prefix_keeps_all_steps.
Print Assumptions unbound_template_still_uses_live.
Print Assumptions bound_trace_cannot_be_extended.
Print Assumptions empty_prefix_cannot_be_filled.
Print Assumptions manual_source_key_ignores_observer.
Print Assumptions manual_validity_ignores_observer.
Print Assumptions observer_cannot_validate_false_goal.
Print Assumptions checker_eligibility_ignores_observer.
Print Assumptions pure_manual_cannot_borrow_later_nl.
