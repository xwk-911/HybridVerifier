From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ResourceProduction ProduceCPS
  MemoryFrame WriteCPS CallBoundary ContractCall ReturnCall.
Import ListNotations.
Set Implicit Arguments.

(* The actual external result, rather than an arbitrary valuation, interprets
   the fresh return symbol. The relation describes a terminating external call;
   each possible result is constrained, and at least one result must exist. *)
Definition returning_contract pred nl (step : world -> nat -> world -> Prop) pre post n :=
  forall rho w pc, subperm pc (wperm w) -> formula_meaning pred rho [] pre (wmem w) pc ->
    (exists v middle, step w v middle) /\
    (forall v middle, step w v middle -> exists pp,
      call_frame_effect w pc middle /\
      production_meaning pred nl (assign_symbol rho n v) middle post pp /\
      subperm pp (wperm middle) /\ disjoint pp (subtract_perm (wperm w) pc)).
Definition returned_step (step : world -> nat -> world -> Prop) rho event w middle :=
  step w (denote rho (call_result event)) middle.
Definition fresh_call_event loc fn args destination T n := CallEvent loc fn args destination T (Sym n).
Definition fresh_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q :=
  call_return_cps pred cert check upd code before s (fresh_call_event loc fn args destination T n)
    pre plan post log (Q (S n)).
Lemma fresh_return_agrees rho n v : agrees_below n rho (assign_symbol rho n v).
Proof. intros x H; unfold assign_symbol; destruct (Nat.eq_dec x n); congruence || lia. Qed.
Lemma fresh_return_value rho n v : denote (assign_symbol rho n v) (Sym n) = v.
Proof. cbn; unfold assign_symbol; destruct (Nat.eq_dec n n); congruence. Qed.
Lemma returning_contract_result pred nl rho step pre post n w v middle :
  below n (qformula_vars pre) -> returning_contract pred nl step pre post n -> step w v middle ->
  external_result pred nl (assign_symbol rho n v) pre post w middle.
Proof.
  intros Bound Contract Step pc Sub Pre.
  assert (agree_on (qformula_vars pre) rho (assign_symbol rho n v)) as Agree.
  { intros x H; symmetry; apply fresh_return_agrees,Bound,H. }
  apply (@formula_meaning_agree pre pred rho (assign_symbol rho n v) [] (wmem w) pc Agree) in Pre.
  exact (proj2 (Contract rho w pc Sub Pre) v middle Step).
Qed.

Theorem fresh_call_sound pred nl rho cert check upd code before s loc fn args destination T n
    pre plan post step w v middle log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  returning_contract pred nl step pre post n -> call_updater_sound pred nl (returned_step step) upd ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n before -> bounded_state n s -> below n (qformula_vars pre) ->
  below n (term_vars destination) -> (forall next, preserves_log (Q next)) ->
  fresh_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q = (true,final) ->
  log_valid pred nl final -> step w v middle ->
  exists out w' local_log after_log,
    agrees_below n rho (assign_symbol rho n v) /\
    concrete_write middle (denote rho destination) T v w' /\
    models pred nl (assign_symbol rho n v) out w' /\ heap_wf (freeze out) /\
    In (Storage (Cell destination T (Some (Sym n)))) (h (freeze out)) /\
    Q (S n) out local_log = (true,after_log) /\
    log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Update Before Model Wf Bb Bs Bpre Bdest Keep Run Valid Step.
  assert (models pred nl (assign_symbol rho n v) before w) as Before'.
  { apply fresh_preserves_full_snapshot; [apply below_no_self; exact Bb|exact Before]. }
  assert (models pred nl (assign_symbol rho n v) s w) as Model'.
  { apply fresh_preserves_full_snapshot; [apply below_no_self; exact Bs|exact Model]. }
  assert (external_result pred nl (assign_symbol rho n v) pre post w middle) as Contract'.
  { eapply returning_contract_result; eauto. }
  assert (returned_step step (assign_symbol rho n v) (fresh_call_event loc fn args destination T n) w middle) as Step'.
  { unfold returned_step; cbn [fresh_call_event call_result]; rewrite fresh_return_value; exact Step. }
  destruct (@call_return_at_result_sound pred nl (assign_symbol rho n v) cert check upd code before s
    (fresh_call_event loc fn args destination T n) w middle pre plan post (returned_step step) log (Q (S n)) final
    Sound Policy Local Contract' Update Before' Model' Wf (Keep (S n)) Run Valid Step')
    as [out [w' [local_log [after_log [Write [M [W [Cell [End [Vl Va]]]]]]]]]].
  cbn [fresh_call_event call_destination call_destination_type call_result] in Write,Cell.
  rewrite fresh_return_value in Write.
  rewrite (@term_below_agree n rho (assign_symbol rho n v) destination Bdest (@fresh_return_agrees rho n v)) in Write.
  exists out,w',local_log,after_log; split; [apply fresh_return_agrees|tauto].
Qed.

Theorem fresh_call_has_result pred nl rho cert check upd code before s loc fn args destination T n
    pre plan post step w log Q final :
  symcheck_sound check -> policy_sound pred cert -> returning_contract pred nl step pre post n ->
  models pred nl rho s w -> heap_wf (freeze s) -> (forall next, preserves_log (Q next)) ->
  fresh_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q = (true,final) ->
  log_valid pred nl final -> exists v middle, step w v middle.
Proof.
  intros Sound Policy Contract Model Wf Keep Run Valid.
  unfold fresh_call_cps,call_return_cps in Run.
  eapply (@contract_call_precondition pred nl rho cert check s w pre plan post log _ final)
    in Run; [|exact Sound|exact Policy|exact Model|exact Wf| |exact Valid].
  - destruct Run as [pc [Sub Pre]]; exact (proj1 (Contract rho w pc Sub Pre)).
  - intros returned local_log; apply write_cps_keeps_log.
    intros written write_log v H; apply Keep; exact H.
Qed.
