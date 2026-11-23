From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume ResourceProduction ProduceCPS ProductionBinders ProductionBounds Expand.
Import ListNotations.
Set Implicit Arguments.

(* Denotation of QCP's ELABORATED surface pure assertion. Fresh values are
   existentially bound; the implicit resources form a separating heap. This
   is stronger than ordinary expression truth, as the counterexample shows.
   It is not an oracle asserting soundness of expansion or execution. *)
Definition expanded_pure_meaning pred rho n out m pc := exists rho',
  agrees_below n rho rho' /\ heap_meaning pred rho' (expanded_delta out) m pc /\
  denote rho' (expanded_value out) <> 0.
Definition expand_pure check s e n log (Q : nat -> continuation) :=
  match expand_expr check s e n with
  | None => (false,log)
  | Some out => Q (expanded_next out) (assume (expanded_state s out) (truthy (expanded_value out))) log end.
Lemma expand_pure_keeps_log check s e n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log -> In v (snd (expand_pure check s e n log Q)).
Proof.
  intros Keep v H; unfold expand_pure; destruct (expand_expr check s e n); [apply Keep|]; exact H.
Qed.
Theorem expand_pure_sound pred nl rho check s w e n out po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (expr_vars e) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  expand_expr check s e n = Some out -> expanded_pure_meaning pred rho n out (wmem w) pc ->
  subperm pc (wperm w) -> disjoint pc po -> (forall next, preserves_log (Q next)) ->
  expand_pure check s e n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' s',
    agrees_below n rho rho' /\ n <= expanded_next out /\ bounded_state (expanded_next out) s' /\
    models pred nl rho' s' w /\ heap_wf (freeze s') /\
    evaluates rho w e (denote rho' (expanded_value out)) /\ denote rho' (expanded_value out) <> 0 /\
    hopt (freeze s') = hopt (freeze s) /\
    Q (expanded_next out) s' log = (true,final) /\ log_valid pred nl log.
Proof.
  intros Sound Model Wf Bs Be Old Subo Parsed [rho' [Agree [Delta True]]] Subc D Keep Run Valid.
  unfold expand_pure in Run; rewrite Parsed in Run.
  assert (models pred nl rho' s w) as Model'.
  { apply (@snapshot_agree pred nl rho rho' (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (heap_meaning pred rho' (h (freeze s)) (wmem w) po) as Old'.
  { apply (@heap_agree pred rho rho' (h (freeze s)) (bounded_agreement (bound_h Bs) Agree)); exact Old. }
  assert (models pred nl rho' (expanded_state s out) w) as Expanded.
  { eapply produce_resources_sound; [exact Model'|]. exists po,pc; tauto. }
  pose proof (@expand_expr_correct e pred nl rho' check s w n out Sound Parsed Expanded) as Eval.
  assert (evaluates rho w e (denote rho' (expanded_value out))) as OriginalEval.
  { eapply evaluates_agree; [|exact Eval]. intros x H; apply Agree,Be,H. }
  destruct (@expand_expr_bounded e check s n out Bs Be Parsed) as [Le [Bout Bvalue]].
  exists rho',(assume (expanded_state s out) (truthy (expanded_value out))).
  split; [exact Agree|]. split; [exact Le|]. split.
  - apply assume_bounded; [exact Bout|apply truthy_bounded; exact Bvalue].
  - split; [apply assume_models; auto|]. split; [exact Wf|].
    split; [exact OriginalEval|]. split; [exact True|]. split; [reflexivity|].
    split; [exact Run|]. eapply continuation_input_valid; eauto.
Qed.
