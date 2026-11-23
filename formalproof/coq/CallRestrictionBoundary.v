From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadArguments ReadSourceAssertions TemplateCall HybridCallBoundary PartitionedSourcePartialContract SeparatedSourceExit.
From HybridQCP Require Import RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
Definition permission_sensitive_returns :function_semantics :=fun fn args before value after=>
 after=before /\((wperm before 1 /\value=1) \/(~wperm before 1 /\value=0)).
Lemma permission_sensitive_partial_contract pred nl fn :
 source_partial_contract pred nl permission_sensitive_returns fn(fun args before=>wperm before)(ReadAtom ReadEmp[])(ReadAtom ReadEmp[]).
Proof.
 intros rho values before logical Sub Pre value after[Equal Choice]; subst after.
 exists(fun _=>False); split.
 - constructor; [intros a Own; reflexivity|intros a Own; exact Own|reflexivity].
 - split.
   + exists[]; split; [constructor|]. split; [reflexivity|intros a Impossible; exact Impossible].
   + split; intros a Impossible; contradiction.
Qed.
Theorem partial_contract_does_not_imply_call_restriction :
 exists frame small full,
 frame_restricted_world frame small full /\
 permission_sensitive_returns 0[]full 1 full /\permission_sensitive_returns 0[]small 0 small /\
 ~exists small_after,permission_sensitive_returns 0[]small 1 small_after.
Proof.
 set(frame:=fun a:nat=>a=1).
 set(m:=fun a=>if Nat.eq_dec a 1 then Some(0,Some 0)else None).
 set(full:=World m frame(fun _=>None)).
 set(small:=world_without_permission full frame).
 exists frame,small,full; split.
 - apply restrict_world_initial; intros a Own; exact Own.
 - split.
   + split; [reflexivity|left; split; reflexivity].
   + split.
     * split; [reflexivity|right; split; [intros[Owned Outside]; exact(Outside Owned)|reflexivity]].
     * intros[small_after[Same[[Owned Equal]|[Outside Equal]]]]; [exact(proj2 Owned(proj1 Owned))|discriminate].
Qed.
