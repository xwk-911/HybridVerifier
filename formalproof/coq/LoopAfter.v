From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec HybridContracts GuardedInvariant Havoc HavocExit.
Import ListNotations.
Set Implicit Arguments.

Definition negate_guard guard := CUnary (fun v=>if Nat.eqb v 0 then 1 else 0) guard.
Definition produce_exit_guarded check s invariant guard n log Q :=
  produce_guarded check s invariant (negate_guard guard) n log Q.
Lemma negate_guard_vars guard : cexpr_vars (negate_guard guard)=cexpr_vars guard.
Proof. reflexivity. Qed.
Lemma negate_false_guard rho w guard : cevaluates rho w guard 0 -> cevaluates rho w (negate_guard guard) 1.
Proof. intro E; exact (@CE_unary rho w (fun v=>if Nat.eqb v 0 then 1 else 0) guard 0 E). Qed.
Lemma produce_exit_guarded_keeps_log check s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(produce_exit_guarded check s invariant guard n log Q)).
Proof. apply produce_guarded_keeps_log. Qed.
Theorem produce_exit_guarded_sound pred nl rho check s w invariant guard n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard 0 -> (forall next, preserves_log(Q next)) ->
  produce_exit_guarded check s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  program_post pred nl rho n w Q.
Proof.
  intros Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D Guard Keep Run Valid.
  destruct (@produce_guarded_sound pred nl rho check s w invariant (negate_guard guard) 1 n po pc log Q final
    Sound Model Wf Bs Bi Bg Heap Subo Inv Subc D (negate_false_guard Guard) ltac:(discriminate) Keep Run Valid)
    as [rho1 [next [out [ll [lf [A [Le [B [M [W [End [Vl Vf]]]]]]]]]]]].
  exists rho1,next,out,ll,lf; tauto.
Qed.

(* Actual exit reconstruction after entry consumption. The old NL description
   is cleared and optimistic caches potentially aliasing modified local storage
   are invalidated by loop_exit_seed before I and NOT guard are produced. *)
Definition reconstruct_loop_exit check selected s invariant guard n log Q :=
  let '(base,next) := loop_exit_seed check selected s n in
  produce_exit_guarded check base invariant guard next log Q.
Lemma reconstruct_loop_exit_keeps_log check selected s invariant guard n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(reconstruct_loop_exit check selected s invariant guard n log Q)).
Proof.
  unfold reconstruct_loop_exit; destruct (loop_exit_seed check selected s n); apply produce_exit_guarded_keeps_log.
Qed.
Theorem reconstruct_loop_exit_sound pred nl rho check selected s invariant guard n before after po pc log Q final :
  symcheck_sound check -> symbolic_models pred rho (freeze s) before -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  havoc_frame rho (havoc_addresses selected (h(freeze s))) before after ->
  havoc_heap_meaning selected pred rho (h(freeze s)) (wmem after) po -> subperm po (wperm after) ->
  hybrid_meaning pred nl rho after invariant pc -> subperm pc (wperm after) -> disjoint pc po ->
  cevaluates rho after guard 0 -> (forall next, preserves_log(Q next)) ->
  reconstruct_loop_exit check selected s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  program_post pred nl rho n after Q.
Proof.
  intros Sound Model Wf Bs Bi Bg Frame Shape Subo Inv Subc D Guard Keep Run Valid.
  destruct (@loop_exit_seed_sound_footprint pred nl rho check selected s n before after po
    Sound Model Wf Bs Frame Shape Subo) as [rho1 [A [Le [M [W [B H]]]]]].
  unfold reconstruct_loop_exit in Run; destruct (loop_exit_seed check selected s n) as [base next]; cbn in Le,M,W,B,H.
  assert (hybrid_meaning pred nl rho1 after invariant pc) as Inv1.
  { apply (@hybrid_meaning_agree invariant pred nl rho rho1 after pc (bounded_agreement Bi A)); exact Inv. }
  assert (cevaluates rho1 after guard 0) as Guard1.
  { eapply cevaluates_agree; [exact (bounded_agreement Bg A)|exact Guard]. }
  apply (@program_post_weaken pred nl rho rho1 n next after Q A Le).
  exact (@produce_exit_guarded_sound pred nl rho1 check base after invariant guard next po pc log Q final
    Sound M W B (@below_mono n next _ Le Bi) (@below_mono n next _ Le Bg) H Subo Inv1 Subc D Guard1 Keep Run Valid).
Qed.
