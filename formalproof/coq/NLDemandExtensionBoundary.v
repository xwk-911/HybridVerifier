From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame NLFootprintSupport
 PredicateFormulaLocality ReadSourceWorldExtension.
Import ListNotations.
Set Implicit Arguments.
Definition outside_permission_nl :nl_interpretation :=fun _ _ w=>~wperm w 1.
Definition outside_permission_demand :nl_demand :=fun _ _=>[1].
Lemma outside_permission_demand_sound :nl_demand_sound outside_permission_nl outside_permission_demand.
Proof.
 intros id args w w' Owned New Mem Outside; inversion Owned; subst.
 exfalso; apply Outside; assumption.
Qed.
Lemma outside_permission_nl_local :nl_footprint_local outside_permission_nl.
Proof. intros m m' p env Agree id args Truth; exact Truth. Qed.
Theorem demand_sound_does_not_imply_extension :exists w w',read_world_extension w w' /\
 outside_permission_nl 0 [] w /\~outside_permission_nl 0 [] w'.
Proof.
 set(m:=fun a=>if Nat.eq_dec a 1 then Some(0,Some 0)else None).
 exists(World m(fun _=>False)(fun _=>None)),(World m(fun a=>a=1)(fun _=>None)).
 split.
 - split; [intros a Impossible; contradiction|]. split; [intros a Impossible; contradiction|intros x a Binding; exact Binding].
 - split; [intro Impossible; exact Impossible|]. intro Outside; apply Outside; reflexivity.
Qed.
