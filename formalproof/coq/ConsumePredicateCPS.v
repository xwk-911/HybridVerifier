From Coq Require Import List.
From HybridQCP Require Import Memory SymbolicState ReadCPS BranchCPS PredicateConsume Consolidate.
Import ListNotations.
Set Implicit Arguments.

(* Source outer consume for an already evaluated predicate application.
   Expression arguments and logical binders are connected separately; this
   function does not claim to implement that pending syntax/lowering phase. *)
Definition consume_predicate pred check s id ts log (Q : continuation) :=
  let '(s',log') := addcheck s 0 (predicate_goal pred id ts) log in
  consume_pred_cps pred check (consolidate s') id ts log' Q.

Theorem consume_predicate_sound pred nl rho check s w id ts log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  consume_predicate pred check s id ts log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log,
    subperm pc (wperm w) /\ pred id (terms_denote rho ts) (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    Q out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Model Wf Keep Run Valid.
  unfold consume_predicate,consume_pred_cps in Run; cbn in Run.
  set (s0 := consolidate (fst (addcheck s 0 (predicate_goal pred id ts) log))) in *.
  set (log0 := snd (addcheck s 0 (predicate_goal pred id ts) log)) in *.
  change (match source_consume_pred_step pred check s0 id ts log0 with
    Some (out,local_log) => Q out local_log | None => (false,log0) end = (true,final)) in Run.
  destruct (source_consume_pred_step pred check s0 id ts log0) as [[out local_log]|] eqn:Step; [|discriminate].
  assert (log_valid pred nl local_log) as LocalValid.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    specialize (Keep out local_log v H); rewrite Run in Keep; exact Keep. }
  assert (models pred nl rho s0 w) as M0.
  { apply consolidate_sound; exact Model. }
  assert (heap_wf (freeze s0)) as W0.
  { apply consolidate_heap_wf; exact Wf. }
  destruct (@source_pred_step_sound pred nl rho check s0 w id ts log0 out local_log
    Sound M0 W0 Step LocalValid) as [pc [Sub [Consumed Remainder]]].
  exists pc,out,local_log; tauto.
Qed.
Theorem consume_predicate_keeps_log pred check s id ts log Q :
  heap_wf (freeze s) -> preserves_log Q -> forall v, In v log ->
    In v (snd (consume_predicate pred check s id ts log Q)).
Proof.
  intros Wf Keep v Hin; unfold consume_predicate,consume_pred_cps; cbn.
  rewrite source_pred_step_equivalent; [|exact Wf].
  destruct (consume_pred_step pred check
    (consolidate (State (freeze s) (HVC 0 (freeze s) (predicate_goal pred id ts)::vcs s)))
    id ts (HVC 0 (freeze s) (predicate_goal pred id ts)::log)) as [[out local_log]|] eqn:E;
    cbn; [|auto].
  apply Keep. eapply consume_pred_keeps_log; [exact E|simpl; auto].
Qed.
