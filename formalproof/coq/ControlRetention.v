From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval PredicateConsume
  ConsumeSplit ConsumeFrame ConditionalConsume RetainedHeap ConsumeRetention.
Import ListNotations.
Set Implicit Arguments.

(* Follow the branch selected by the current concrete valuation. The returned
   state is an actual successful continuation input, not an arbitrary subheap. *)
Theorem consume_control_retained_path f : forall pred nl rho cert check s hs os w log K final,
  symcheck_sound check ->models pred nl rho s w ->consume_cont_keeps K ->
  consume_control pred cert check s hs os f log K=(true,final) ->log_valid pred nl final ->
  exists out last,retained_resources(remaining_h out)hs /\models pred nl rho(eval_state out)w /\
    K out=(true,last) /\log_valid pred nl last.
Proof.
  induction f as[a|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs os w log K final Sound Model Keep Run Valid; cbn in Run.
  - destruct(consume_split pred cert check s hs os a log)as[out|failed]eqn:E; [|discriminate].
    assert(log_valid pred nl(consume_log out))as Vo.
    { eapply valid_sublog; [|exact Valid]. intros v H; specialize(Keep out v H); rewrite Run in Keep; exact Keep. }
    exists out,final; split; [eapply consume_split_retention; exact E|]. split.
    + eapply consume_split_evaluation_state_sound; eassumption.
    + auto.
  - assert(consume_cont_keeps(fun out=>consume_control pred cert check(eval_state out)(remaining_h out)(remaining_opt out)b(consume_log out)K))as Ka.
    { intros out v H; apply consume_control_keeps; assumption. }
    destruct(IHa pred nl rho cert check s hs os w log _ final Sound Model Ka Run Valid)
      as[first[mid[Ra[Ma[Next Vm]]]]].
    destruct(IHb pred nl rho cert check(eval_state first)(remaining_h first)(remaining_opt first)w(consume_log first)K mid
      Sound Ma Keep Next Vm)as[out[last[Rb[Mb[End Vlast]]]]].
    exists out,last; split; [eapply retained_trans; eassumption|auto].
  - destruct(Nat.eqb(denote rho t)0)eqn:Zero.
    + assert(~prop_meaning(truthy t)rho)as FalseGuard by(apply Nat.eqb_eq in Zero; cbn; tauto).
      destruct(@branch_false_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_control pred cert check st hs os a ll K)
        (fun st ll=>consume_control pred cert check st hs os b ll K)log final Sound Model FalseGuard Run Valid)
        as[before[after[R[V M]]]]. eapply IHb; eassumption.
    + assert(prop_meaning(truthy t)rho)as TrueGuard by(apply Nat.eqb_neq in Zero; exact Zero).
      assert(preserves_log(fun st ll=>consume_control pred cert check st hs os b ll K))as Fkeep.
      { intros st ll v H; apply consume_control_keeps; assumption. }
      destruct(@branch_true_sound pred nl rho s w check(truthy t)
        (fun st ll=>consume_control pred cert check st hs os a ll K)
        (fun st ll=>consume_control pred cert check st hs os b ll K)log final Sound Model TrueGuard Fkeep Run Valid)
        as[after[R[V M]]]. eapply IHa; eassumption.
Qed.
