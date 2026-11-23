From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume HeapWellFormed EvalWellFormed ProductionBinders MemoryFrame QuantifiedSupport WriteCPS WriteBounds AssignmentCPS.
Import ListNotations.
Set Implicit Arguments.

(* Source CPS statement constructors proved so far. Calls, loops, allocation,
   declarations and leaving scopes are not replaced by opaque primitives. *)
Inductive statement := SSkip | SAssign (loc : nat) (lhs : lvalue) (rhs : cexpr) (T : nat)
  | SSeq (first second : statement) | SIf (guard : cexpr) (yes no : statement).
Fixpoint statement_vars stmt := match stmt with
  | SSkip => [] | SAssign _ l e _ => lvalue_vars l ++ cexpr_vars e
  | SSeq a b => statement_vars a ++ statement_vars b
  | SIf g a b => cexpr_vars g ++ statement_vars a ++ statement_vars b end.
Fixpoint source_exec pred check upd code s stmt n log (Q : nat -> continuation) := match stmt with
  | SSkip => Q n s log
  | SAssign loc l e T => exec_assignment pred check upd code loc s l e T n log Q
  | SSeq a b => source_exec pred check upd code s a n log
      (fun n1 s1 l1 => source_exec pred check upd code s1 b n1 l1 Q)
  | SIf g a b => ceval Executing check s g n log (fun out =>
      BranchCPS.branch check (output_state out) (truthy (output_value out))
        (fun st lt => source_exec pred check upd code st a (next_symbol out) lt Q)
        (fun sf lf => source_exec pred check upd code sf b (next_symbol out) lf Q) (output_log out)) end.
Inductive source_runs (rho : valuation) : world -> statement -> world -> Prop :=
  | Run_skip w : source_runs rho w SSkip w
  | Run_assign w w' loc l e T : assignment_executes rho w l e T w' -> source_runs rho w (SAssign loc l e T) w'
  | Run_seq w w1 w2 a b : source_runs rho w a w1 -> source_runs rho w1 b w2 -> source_runs rho w (SSeq a b) w2
  | Run_if_true w w' g a b v : cevaluates rho w g v -> v <> 0 -> source_runs rho w a w' -> source_runs rho w (SIf g a b) w'
  | Run_if_false w w' g a b : cevaluates rho w g 0 -> source_runs rho w b w' -> source_runs rho w (SIf g a b) w'.
Lemma addresses_agree rho rho' w l a : agree_on (lvalue_vars l) rho rho' ->
  addresses rho w l a -> addresses rho' w l a.
Proof.
 intros Agree Addr; revert Agree; induction Addr; intro Agree; cbn in Agree.
 - constructor; exact H.
 - constructor; eapply cevaluates_agree; eassumption.
 - constructor; apply IHAddr,Agree.
 - apply agree_app in Agree as[A I]; constructor; eapply cevaluates_agree; eassumption.
Qed.
Lemma source_runs_agree rho rho' w stmt w' : source_runs rho w stmt w' ->
  agree_on (statement_vars stmt) rho rho' -> source_runs rho' w stmt w'.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor.
  - apply Run_assign. destruct H as [addr [v [A [E Write]]]]. exists addr,v; split.
    + eapply addresses_agree; [intros x Hx; apply Agree,in_or_app; auto|exact A].
    + split; [eapply cevaluates_agree; [intros x Hx; apply Agree,in_or_app; auto|exact E]|exact Write].
  - econstructor; [apply IHRun1|apply IHRun2]; intros x Hx; apply Agree,in_or_app; auto.
  - eapply Run_if_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros x Hx; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply Run_if_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros x Hx; apply Agree; repeat rewrite in_app_iff; auto.
Qed.
Theorem source_exec_keeps_log stmt : forall pred check upd code s n log Q,
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (source_exec pred check upd code s stmt n log Q)).
Proof.
  induction stmt as [|loc l e T|a IHa b IHb|g a IHa b IHb];
    intros pred check upd code s n log Q Keep v H; cbn.
  - apply Keep; exact H.
  - apply exec_assignment_keeps_log; auto.
  - apply IHa; [|exact H]. intros next st lt u Hu; apply IHb; auto.
  - apply ceval_keeps_log; [|exact H]. intros out u Hu; apply branch_keeps_log; auto;
      intros st lt z Hz; [apply IHa|apply IHb]; auto.
Qed.
Definition execution_result pred nl rho w n stmt (Q : nat -> continuation) :=
  exists rho' next out w' local_log local_final,
    agrees_below n rho rho' /\ n <= next /\ source_runs rho w stmt w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
    Q next out local_log = (true,local_final) /\ log_valid pred nl local_log /\ log_valid pred nl local_final.
Lemma pack_execution pred nl rho rho' w n stmt Q next out w' local_log local_final :
  agrees_below n rho rho' -> n<=next -> source_runs rho w stmt w' ->
  models pred nl rho' out w' -> heap_wf (freeze out) -> bounded_state next out ->
  Q next out local_log=(true,local_final) -> log_valid pred nl local_log -> log_valid pred nl local_final ->
  execution_result pred nl rho w n stmt Q.
Proof. intros; exists rho',next,out,w',local_log,local_final; tauto. Qed.
Theorem source_exec_sound stmt : forall pred nl rho check upd code s w n log Q final,
  symcheck_sound check -> predicates_local pred -> write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (statement_vars stmt) ->
  (forall next, preserves_log (Q next)) ->
  source_exec pred check upd code s stmt n log Q=(true,final) -> log_valid pred nl final ->
  execution_result pred nl rho w n stmt Q.
Proof.
  induction stmt as [|loc lhs rhs T|a IHa b IHb|g a IHa b IHb];
    intros pred nl rho check upd code s w n log Q final Sound Local Update Scope Model Wf Bs Bstmt Keep Run Valid;
    cbn in Run,Bstmt.
  - eapply (@pack_execution pred nl rho rho w n SSkip Q n s w log final); try eassumption.
    + intros x H; reflexivity.
    + lia.
    + constructor.
    + eapply ProduceCPS.continuation_input_valid; eauto.
  - apply below_app in Bstmt as [Bl Br].
    destruct (@exec_assignment_sound pred nl rho check upd code loc s w lhs rhs T n log Q final
      Sound Local Update Scope Model Wf Bs Bl Br Keep Run Valid)
      as [rho' [next [out [w' [ll [lf [Ag [Le [R [M [W [B [K [Vl Vf]]]]]]]]]]]]]].
    eapply (@pack_execution pred nl rho rho' w n (SAssign loc lhs rhs T) Q next out w' ll lf); try eassumption.
    constructor; exact R.
  - apply below_app in Bstmt as [Ba Bb].
    assert (forall next, preserves_log (fun st lt => source_exec pred check upd code st b next lt Q)) as Kb.
    { intros next st lt v H; apply source_exec_keeps_log; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ Sound Local Update Scope Model Wf Bs Ba Kb Run Valid)
      as [rho1 [n1 [s1 [w1 [l1 [f1 [Ag1 [L1 [R1 [M1 [W1 [B1 [R2 [Vl1 Vf1]]]]]]]]]]]]]].
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ Sound Local Update Scope M1 W1 B1
      (@below_mono n n1 _ L1 Bb) Keep R2 Vf1)
      as [rho2 [n2 [s2 [w2 [l2 [f2 [Ag2 [L2 [Run2 [M2 [W2 [B2 [K [Vl2 Vf2]]]]]]]]]]]]]].
    eapply (@pack_execution pred nl rho rho2 w n (SSeq a b) Q n2 s2 w2 l2 f2); try eassumption.
    + intros x H; rewrite Ag2; [apply Ag1; exact H|lia].
    + lia.
    + econstructor; [exact R1|]. eapply source_runs_agree; [exact Run2|].
      intros x H; apply Ag1,Bb,H.
  - apply below_app in Bstmt as [Bg Bstmt]; apply below_app in Bstmt as [Ba Bb].
    set (Kg := fun out : answer => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => source_exec pred check upd code st a (next_symbol out) lt Q)
      (fun sf lf => source_exec pred check upd code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Gkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt u Hu; apply source_exec_keeps_log; auto. }
    destruct (@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Gkeep Run Valid)
      as [rho1 [guard [fg [Ag1 [L1 [B1 [Bt [M1 [W1 [Eval [BranchRun Vg]]]]]]]]]]].
    unfold Kg in BranchRun.
    destruct (Nat.eq_dec (denote rho1 (output_value guard)) 0) as [Zero|Nonzero].
    + assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => source_exec pred check upd code st a (next_symbol guard) lt Q)
        (fun sf lf => source_exec pred check upd code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard BranchRun Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ Sound Local Update Scope Mb W1 Bound
        (@below_mono n (next_symbol guard) _ L1 Bb) Keep Rb Vb)
        as [rho2 [n2 [s2 [w2 [l2 [f2 [Ag2 [L2 [R2 [M2 [W2 [B2 [K [Vl2 Vf2]]]]]]]]]]]]]].
      eapply (@pack_execution pred nl rho rho2 w n (SIf g a b) Q n2 s2 w2 l2 f2); try eassumption.
      * intros x H; rewrite Ag2; [apply Ag1; exact H|lia].
      * lia.
      * apply Run_if_false; [rewrite <- Zero; exact Eval|]. eapply source_runs_agree; [exact R2|].
        intros x H; apply Ag1,Bb,H.
    + assert (preserves_log (fun sf lf => source_exec pred check upd code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt v H; apply source_exec_keeps_log; auto. }
      destruct (@branch_true_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => source_exec pred check upd code st a (next_symbol guard) lt Q)
        (fun sf lf => source_exec pred check upd code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep BranchRun Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ Sound Local Update Scope Ma W1 Bound
        (@below_mono n (next_symbol guard) _ L1 Ba) Keep Ra Va)
        as [rho2 [n2 [s2 [w2 [l2 [f2 [Ag2 [L2 [R2 [M2 [W2 [B2 [K [Vl2 Vf2]]]]]]]]]]]]]].
      eapply (@pack_execution pred nl rho rho2 w n (SIf g a b) Q n2 s2 w2 l2 f2); try eassumption.
      * intros x H; rewrite Ag2; [apply Ag1; exact H|lia].
      * lia.
      * eapply Run_if_true; [exact Eval|exact Nonzero|]. eapply source_runs_agree; [exact R2|].
        intros x H; apply Ag1,Ba,H.
Qed.
