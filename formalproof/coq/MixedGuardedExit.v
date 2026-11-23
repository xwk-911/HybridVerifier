From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
  BranchCPS PredicateConsume ResourceFilter QuantifiedSupport ProductionBinders
  MemoryFrame Havoc HavocExit TracedLoopExit ProgramExec Expressions ConditionalEval LoopControl LoopBodyInterface MixedAssertions MixedLoopRules MixedLoopPrefixes RetainedHeap.
Import ListNotations.

(* Repair the exit boundary: consumption of a precise invariant does not
   establish that its entire residual survives an imprecise loop body.
   Retain only resources whose loop-wide protection has been established.
   Dropped resources can still be re-established by the invariant or checked
   by the continuation. This does not forbid any source statement or formula.
   Cache facts need their own preservation evidence; this boundary clears them. *)
Definition guarded_loop_residual retain s :=
  with_heaps s (filter retain(h(freeze s))) [].

Lemma guarded_residual_symbolic pred rho retain s w :
  symbolic_models pred rho(freeze s)w ->
  symbolic_models pred rho(freeze(guarded_loop_residual retain s))w.
Proof.
  intros [[p[Sub Heap]][Opt[Env Path]]].
  destruct(@filter_heap_subperm pred rho retain(h(freeze s))(wmem w)p Heap)
    as[q[Sq Hq]].
  split; [exists q; split; [intros a Own; apply Sub,Sq,Own|exact Hq]|].
  split; [constructor|]. split; assumption.
Qed.

Definition mixed_guarded_loop_after pred nl cert check kc retain selected select s inv guard n log Q :=
  mixed_consume_loop_entry pred nl cert check kc select s inv guard n log(fun next out ll=>
    mixed_reconstruct_loop_exit check selected(guarded_loop_residual retain out)inv guard next ll Q).

Definition mixed_guarded_exec_loop pred nl cert check kb kc retain selected select loc run s inv guard n log Q :=
  let '(seed,next):=loop_seed kb selected s n in
  loop_checks s loc guard
    (fun ll=>mixed_check_framed_with pred nl cert check kc select run seed inv guard next ll)
    (fun ll=>mixed_guarded_loop_after pred nl cert check kc retain selected select s inv guard n ll Q)log.

Lemma guarded_loop_after_keeps_log pred nl cert check kc retain selected select s inv guard n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(mixed_guarded_loop_after pred nl cert check kc retain selected select s inv guard n log Q)).
Proof.
  intros Keep; apply mixed_consume_loop_entry_keeps_log; intros next out ll vc Member.
  apply mixed_reconstruct_loop_exit_keeps_log; assumption.
Qed.

Lemma guarded_exec_loop_keeps_log pred nl cert check kb kc retain selected select loc run s inv guard n log Q :
  body_keeps_log run ->(forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(mixed_guarded_exec_loop pred nl cert check kb kc retain selected select loc run s inv guard n log Q)).
Proof.
  intros Body Keep; unfold mixed_guarded_exec_loop; destruct(loop_seed kb selected s n).
  intros v Member; eapply loop_checks_keeps_log; [| |exact Member].
  - intros ll vc Hin; apply mixed_framed_with_keeps_log; assumption.
  - intros ll vc Hin; apply guarded_loop_after_keeps_log; assumption.
Qed.

Lemma guarded_residual_wf retain s : heap_wf(freeze(guarded_loop_residual retain s)).
Proof. split; [constructor|intros _; reflexivity]. Qed.
Lemma guarded_residual_bounded retain s n : bounded_state n s ->bounded_state n(guarded_loop_residual retain s).
Proof.
 intros B z Member; apply B.
 unfold snapshot_vars in *; cbn in Member|-*; repeat rewrite in_app_iff in *.
 destruct Member as[Heap|[Env|[Path|NL]]]; [left|tauto|tauto|tauto].
 eapply retained_variables; [apply retained_filter|exact Heap].
Qed.

(* This boundary theorem exposes preservation only for the retained footprint,
   not for the discarded original residual. Deriving Scope from source body
   effects remains the obligation of the recursive source executor. *)
Theorem guarded_reconstruction_sound pred nl rho check retain selected s inv guard n after pc log Q final :
 symcheck_sound check ->bounded_state n s ->below n(hformula_vars inv) ->below n(cexpr_vars guard) ->
 mixed_exit_resource_scope pred nl rho rho check selected(guarded_loop_residual retain s)inv after ->
 mixed_meaning pred nl rho[]after inv pc ->subperm pc(wperm after) ->cevaluates rho after guard 0 ->
 (forall next,preserves_log(Q next)) ->
 mixed_reconstruct_loop_exit check selected(guarded_loop_residual retain s)inv guard n log Q=(true,final) ->
 log_valid pred nl final ->program_post pred nl rho n after Q.
Proof.
 intros Sound Bound Bi Bg Scope Inv Subc Guard Keep Run Valid.
 destruct(Scope pc Subc Inv)as[po[Base[Shape[Subo D]]]].
 destruct(@exit_seed_realizes pred nl rho check selected(guarded_loop_residual retain s)n after po
  (guarded_residual_wf retain s)(guarded_residual_bounded retain s n Bound)Base Shape Subo)
  as[rho'[Agree[Le[Model[Wf[Bound' Heap]]]]]].
 assert(mixed_meaning pred nl rho'[]after inv pc)as Inv'.
 { apply(@mixed_meaning_agree inv pred nl rho rho'[]after pc(bounded_agreement Bi Agree)); exact Inv. }
 assert(cevaluates rho' after guard 0)as Guard'.
 { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
 unfold mixed_reconstruct_loop_exit in Run; destruct(loop_exit_seed check selected(guarded_loop_residual retain s)n)
  as[seed next]; cbn in Le,Model,Wf,Bound',Heap.
 apply(@program_post_weaken pred nl rho rho' n next after Q Agree Le).
 exact(@mixed_produce_exit_guarded_sound pred nl rho' check seed after inv guard next po pc log Q final
  Sound Model Wf Bound'(@below_mono n next _ Le Bi)(@below_mono n next _ Le Bg)Heap Subo Inv' Subc D Guard' Keep Run Valid).
Qed.
