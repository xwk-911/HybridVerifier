From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume HeapWellFormed EvalWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import AssignmentCPS TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds BorrowedAccessBounds.
Definition exec_tagged_assignment pred check upd code loc choose tags s lhs rhs T n log (Q : tagged_resources -> nat -> continuation) :=
  addr_cps check s lhs n log (fun a =>
    ceval Executing check (output_state a) rhs (next_symbol a) (output_log a) (fun v =>
      write_tagged_slot_cps pred check upd code s (choose (output_state v)(output_value a)) tags (output_state v)
        (WriteEvent loc (output_value a) T (output_value v)) (output_log v) (fun out_tags=>Q out_tags (next_symbol v)))).
Lemma exec_tagged_assignment_keeps_log pred check upd code loc choose tags s lhs rhs T n log Q :
  (forall out_tags next, preserves_log (Q out_tags next)) -> forall v, In v log ->
  In v (snd (exec_tagged_assignment pred check upd code loc choose tags s lhs rhs T n log Q)).
Proof.
  intros Keep v H; apply addr_keeps_log; [|exact H]. intros a u Ha.
  apply ceval_keeps_log; [|exact Ha]. intros b z Hb; apply write_tagged_slot_keeps; [intros; apply Keep|assumption].
Qed.
Theorem exec_tagged_assignment_sound pred nl rho check upd code loc choose tags s w lhs rhs T n log Q final owned borrowed :
  symcheck_sound check -> predicates_local pred -> write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s ->tagged_access_model pred rho w tags owned borrowed ->below n(access_vars tags) ->
  below n (lvalue_vars lhs) -> below n (cexpr_vars rhs) -> (forall out_tags next, preserves_log (Q out_tags next)) ->
  exec_tagged_assignment pred check upd code loc choose tags s lhs rhs T n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out w' local_log local_final out_tags,
    agrees_below n rho rho' /\ n <= next /\ assignment_executes rho w lhs rhs T w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\tagged_access_model pred rho' w' out_tags owned borrowed /\below next(access_vars out_tags) /\
    Q out_tags next out local_log = (true,local_final) /\ log_valid pred nl local_log /\ log_valid pred nl local_final.
Proof.
  intros Sound Local Update Scope Model Wf Bs Access TagsBound Bl Br Keep Run Valid.
  unfold exec_tagged_assignment in Run.
  set (Ka := fun a : answer => ceval Executing check (output_state a) rhs (next_symbol a) (output_log a)
    (fun v => write_tagged_slot_cps pred check upd code s (choose (output_state v)(output_value a)) tags (output_state v)
      (WriteEvent loc (output_value a) T (output_value v)) (output_log v) (fun out_tags=>Q out_tags (next_symbol v)))) in *.
  assert (kont_keeps_log Ka) as KaKeep.
  { intros a u H; apply ceval_keeps_log; [|exact H]. intros v z Hz; apply write_tagged_slot_keeps; [intros; apply Keep|assumption]. }
  destruct (@addr_sound pred nl rho check s w lhs n log Ka final Sound Model Wf Bs Bl KaKeep Run Valid)
    as [rho1 [a [afinal [A1 [L1 [Ba [Baddr [Ma [Wa [Address [RhsRun Va]]]]]]]]]]].
  unfold Ka in RhsRun.
  set (Kv := fun v : answer => write_tagged_slot_cps pred check upd code s (choose (output_state v)(output_value a)) tags (output_state v)
    (WriteEvent loc (output_value a) T (output_value v)) (output_log v) (fun out_tags=>Q out_tags (next_symbol v))) in *.
  assert (kont_keeps_log Kv) as KvKeep by (intros v z Hz; apply write_tagged_slot_keeps; [intros; apply Keep|assumption]).
  destruct (@ceval_sound_wf rhs pred nl rho1 Executing check (output_state a) w (next_symbol a) (output_log a) Kv afinal
    Sound Ma Wa Ba (@below_mono n (next_symbol a) _ L1 Br) ltac:(discriminate) KvKeep RhsRun Va)
    as [rho2 [v [vfinal [A2 [L2 [Bv [Bvalue [Mv [Wv [Eval [WriteRun Vv]]]]]]]]]]].
  assert (agrees_below n rho rho2) as Agree.
  { intros x H; rewrite A2; [apply A1; exact H|lia]. }
  assert (models pred nl rho2 s w) as Before.
  { apply (@snapshot_agree pred nl rho rho2 (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (bounded_state (next_symbol v) s) as Bbefore by (eapply below_mono with (n:=n); [lia|exact Bs]).
  unfold Kv in WriteRun.
  set(index:=choose(output_state v)(output_value a)).
  assert(nth_error tags index<>None)as HasSlot.
  { intro Empty; unfold write_tagged_slot_cps in WriteRun; change(choose(output_state v)(output_value a))with index in WriteRun; rewrite Empty in WriteRun; discriminate. }
  destruct(nth_error tags index)as[[tag resource]|]eqn:Selected; [|contradiction].
  destruct tag; [|unfold write_tagged_slot_cps in WriteRun; change(choose(output_state v)(output_value a))with index in WriteRun; rewrite Selected in WriteRun; discriminate].
  destruct resource as[[old_address U content]|id parameters]; [|unfold write_tagged_slot_cps in WriteRun; change(choose(output_state v)(output_value a))with index in WriteRun; rewrite Selected in WriteRun; discriminate].
  assert(tagged_access_model pred rho2 w tags owned borrowed)as Access2 by(eapply tagged_access_agrees; eassumption).
  destruct(@write_tagged_slot_sound_bounded pred nl rho2 check upd code s index tags(output_state v)w
    (WriteEvent loc(output_value a)T(output_value v))(next_symbol v)(output_log v)(fun out_tags=>Q out_tags(next_symbol v))vfinal old_address U content owned borrowed
    Sound Local Update Scope Before Mv Wv Bbefore Bv(@below_mono(next_symbol a)(next_symbol v)_ L2 Baddr)
    Bvalue Access2 Selected(fun out_tags=>Keep out_tags(next_symbol v))WriteRun Vv)
    as(out & w' & local_log & Write & Mout & Wout & Bound & AccessOut & K & Vlocal).
  assert (denote rho2 (output_value a) = denote rho1 (output_value a)) as AddrEq.
  { symmetry; apply term_agree; exact (bounded_agreement Baddr A2). }
  assert (cevaluates rho w rhs (denote rho2 (output_value v))) as EvalOriginal.
  { eapply cevaluates_agree; [|exact Eval]. intros x H; apply A1,Br,H. }
  exists rho2,(next_symbol v),out,w',local_log,vfinal,(written_access_tags index tags(output_value a)T(output_value v)).
  split; [exact Agree|]. split; [lia|]. split.
  - exists (denote rho2 (output_value a)),(denote rho2 (output_value v)).
    split; [rewrite AddrEq; exact Address|]. split; assumption.
  - split; [exact Mout|]. split; [exact Wout|]. split; [exact Bound|]. split; [exact AccessOut|]. split.
    + apply written_access_bounded; [eapply below_mono with(n:=n); [lia|exact TagsBound]|exact(@below_mono(next_symbol a)(next_symbol v)_ L2 Baddr)|exact Bvalue].
    + split; [exact K|]. split; assumption.
Qed.
