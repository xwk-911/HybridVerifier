From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds AssignmentCPS SourceExec
  ReturnCall CallBounds CallArguments TemplateCall SourceCall.
Import ListNotations.
Set Implicit Arguments.
Record function_spec := FunctionSpec { requires : qformula; ensures : qformula; select_plan : plan_selector }.
Definition specification_table := nat -> function_spec.
Inductive program := PSkip | PAssign (loc : nat) (lhs : lvalue) (rhs : cexpr) (T : nat)
  | PCall (loc fn : nat) (args : list cexpr) (destination T : nat)
  | PSeq (first second : program) | PIf (guard : cexpr) (yes no : program).
Fixpoint program_vars (specs : specification_table) p := match p with
  | PSkip => [] | PAssign _ l e _ => lvalue_vars l ++ cexpr_vars e
  | PCall _ fn es _ _ => flat_map cexpr_vars es ++ qformula_vars (requires (specs fn)) ++ qformula_vars (ensures (specs fn))
  | PSeq a b => program_vars specs a ++ program_vars specs b
  | PIf g a b => cexpr_vars g ++ program_vars specs a ++ program_vars specs b end.
Fixpoint exec_program pred cert check write_update call_update specs code s p n log (Q : nat -> continuation) := match p with
  | PSkip => Q n s log
  | PAssign loc l e T => exec_assignment pred check write_update code loc s l e T n log Q
  | PCall loc fn es x T => exec_source_call pred cert check call_update code loc s fn es x T
      (requires (specs fn)) (ensures (specs fn)) (select_plan (specs fn)) n log Q
  | PSeq a b => exec_program pred cert check write_update call_update specs code s a n log
      (fun n1 s1 l1 => exec_program pred cert check write_update call_update specs code s1 b n1 l1 Q)
  | PIf g a b => ceval Executing check s g n log (fun out => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_program pred cert check write_update call_update specs code st a (next_symbol out) lt Q)
      (fun sf lf => exec_program pred cert check write_update call_update specs code sf b (next_symbol out) lf Q) (output_log out)) end.
Inductive program_runs (impl : function_semantics) (rho : valuation) : world -> program -> world -> Prop :=
  | PR_skip w : program_runs impl rho w PSkip w
  | PR_assign w w' loc l e T : assignment_executes rho w l e T w' -> program_runs impl rho w (PAssign loc l e T) w'
  | PR_call w middle w' loc fn es x T values address result :
      arguments_evaluate rho w es values -> wenv w x = Some address -> impl fn values w result middle ->
      concrete_write middle address T result w' -> program_runs impl rho w (PCall loc fn es x T) w'
  | PR_seq w w1 w2 a b : program_runs impl rho w a w1 -> program_runs impl rho w1 b w2 -> program_runs impl rho w (PSeq a b) w2
  | PR_if_true w w' g a b v : cevaluates rho w g v -> v<>0 -> program_runs impl rho w a w' -> program_runs impl rho w (PIf g a b) w'
  | PR_if_false w w' g a b : cevaluates rho w g 0 -> program_runs impl rho w b w' -> program_runs impl rho w (PIf g a b) w'.

(* Concrete safety, including all intermediate results of a nondeterministic
   call. It is a property of execution, not a replacement VC generator. *)
Fixpoint program_safe impl rho w p : Prop := match p with
  | PSkip => True
  | PAssign _ l e T => exists w', assignment_executes rho w l e T w'
  | PCall _ fn es x T => exists values address,
      arguments_evaluate rho w es values /\ wenv w x = Some address /\
      (exists v middle, impl fn values w v middle) /\
      (forall v middle, impl fn values w v middle -> exists w', concrete_write middle address T v w')
  | PSeq a b => program_safe impl rho w a /\ forall w1, program_runs impl rho w a w1 -> program_safe impl rho w1 b
  | PIf g a b => exists v, cevaluates rho w g v /\
      (v<>0 -> program_safe impl rho w a) /\ (v=0 -> program_safe impl rho w b) end.
Lemma concrete_write_deterministic w a T v w1 w2 : concrete_write w a T v w1 -> concrete_write w a T v w2 -> w1=w2.
Proof. intros E1 E2; inversion E1; inversion E2; reflexivity. Qed.
Lemma addresses_deterministic rho w l a : addresses rho w l a -> forall b, addresses rho w l b -> a=b.
Proof.
 intro Addr; induction Addr; intros b Other; inversion Other; subst.
 - congruence.
 - eapply cevaluates_deterministic; eauto.
 - f_equal; eapply IHAddr; eassumption.
 - assert(a=a0)by(eapply cevaluates_deterministic; eassumption).
   assert(i=i0)by(eapply cevaluates_deterministic; eassumption); congruence.
Qed.
Lemma assignment_deterministic rho w l e T w1 w2 :
  assignment_executes rho w l e T w1 -> assignment_executes rho w l e T w2 -> w1=w2.
Proof.
  intros [a [v [A [E Write]]]] [a' [v' [A' [E' Write']]]].
  assert (a=a') by (eapply addresses_deterministic; eauto); subst a'.
  assert (v=v') by (eapply cevaluates_deterministic; eauto); subst v'.
  eapply concrete_write_deterministic; eauto.
Qed.
Lemma assignment_agree rho rho' w l e T w' : agree_on (lvalue_vars l ++ cexpr_vars e) rho rho' ->
  assignment_executes rho w l e T w' -> assignment_executes rho' w l e T w'.
Proof.
  intros Agree [a [v [A [E Write]]]]; exists a,v; split.
  - eapply addresses_agree; [intros z H; apply Agree,in_or_app; auto|exact A].
  - split; [eapply cevaluates_agree; [intros z H; apply Agree,in_or_app; auto|exact E]|exact Write].
Qed.
Lemma program_runs_agree specs impl rho rho' w p w' : program_runs impl rho w p w' ->
  agree_on (program_vars specs p) rho rho' -> program_runs impl rho' w p w'.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor.
  - constructor; eapply assignment_agree; eauto.
  - econstructor; [eapply arguments_evaluate_agree; [|exact H]|exact H0|exact H1|exact H2].
    intros z Hz; apply Agree,in_or_app; auto.
  - econstructor; [apply IHRun1|apply IHRun2]; intros z Hz; apply Agree,in_or_app; auto.
  - eapply PR_if_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply PR_if_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros z Hz; apply Agree; repeat rewrite in_app_iff; auto.
Qed.
Lemma program_safe_agree p : forall specs impl rho rho' w,
  agree_on (program_vars specs p) rho rho' -> program_safe impl rho w p -> program_safe impl rho' w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros specs impl rho rho' w Agree Safe; cbn in Agree,Safe |- *.
  - exact I.
  - destruct Safe as [w' H]; exists w'; eapply assignment_agree; eauto.
  - destruct Safe as [values [address [Args [Addr [Exists All]]]]]; exists values,address.
    split; [|tauto]. eapply arguments_evaluate_agree; [|exact Args]. intros z H; apply Agree,in_or_app; auto.
  - destruct Safe as [Sa Sb]; split.
    + apply (IHa specs impl rho rho' w); [intros z H; apply Agree,in_or_app; auto|exact Sa].
    + intros w1 Run; apply (IHb specs impl rho rho' w1); [intros z H; apply Agree,in_or_app; auto|].
      apply Sb. eapply (@program_runs_agree specs impl rho' rho); [exact Run|].
      intros z H; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as [v [E [Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact E]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro H.
      * apply (IHa specs impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply Yes,H].
      * apply (IHb specs impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply No,H].
Qed.
Lemma program_safe_has_run p : forall impl rho w, program_safe impl rho w p -> exists w', program_runs impl rho w p w'.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb]; intros impl rho w Safe; cbn in Safe.
  - exists w; constructor.
  - destruct Safe as [w' Run]; exists w'; constructor; exact Run.
  - destruct Safe as [values [address [Args [Addr [[v [middle Step]] All]]]]].
    destruct (All v middle Step) as [w' Write]; exists w'; econstructor; eauto.
  - destruct Safe as [Sa Sb]; destruct (IHa impl rho w Sa) as [w1 Ra].
    destruct (IHb impl rho w1 (Sb w1 Ra)) as [w2 Rb]; exists w2; econstructor; eauto.
  - destruct Safe as [v [E [Yes No]]]; destruct (Nat.eq_dec v 0) as [Zero|Nonzero].
    + subst v; destruct (IHb impl rho w (No eq_refl)) as [w' Run]; exists w'; eapply PR_if_false; eauto.
    + destruct (IHa impl rho w (Yes Nonzero)) as [w' Run]; exists w'; eapply PR_if_true; eauto.
Qed.

Record program_interfaces pred nl cert check write_update call_update (specs : specification_table) impl : Prop := {
  program_solver : symcheck_sound check;
  program_policy : policy_sound pred cert;
  program_predicates : predicates_local pred;
  program_write_update : write_updater_sound pred nl write_update;
  program_write_scope : write_updater_scoped write_update;
  program_call_update : call_updater_sound pred nl (interpreted_call impl) call_update;
  program_call_scope : call_updater_scoped call_update;
  program_contracts : forall fn, declared_contract pred impl fn (requires (specs fn)) (ensures (specs fn));
  program_selectors : forall fn, selector_scoped (select_plan (specs fn))
}.
Theorem exec_program_keeps_log p : forall pred cert check wu cu specs code s n log Q,
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_program pred cert check wu cu specs code s p n log Q)).
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred cert check wu cu specs code s n log Q Keep v H; cbn.
  - apply Keep; exact H.
  - apply exec_assignment_keeps_log; auto.
  - apply exec_source_call_keeps_log; auto.
  - apply IHa; [|exact H]. intros next st lt z Hz; apply IHb; auto.
  - apply ceval_keeps_log; [|exact H]. intros out z Hz; apply branch_keeps_log; auto;
      intros st lt u Hu; [apply IHa|apply IHb]; auto.
Qed.
Definition program_post pred nl rho n w' (Q : nat -> continuation) := exists rho' next out local_log after_log,
  agrees_below n rho rho' /\ n<=next /\ models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
  Q next out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Definition program_result pred nl impl rho w n p Q := program_safe impl rho w p /\
  forall w', program_runs impl rho w p w' -> program_post pred nl rho n w' Q.
Lemma program_post_weaken pred nl rho rho1 n n1 w' Q : agrees_below n rho rho1 -> n<=n1 ->
  program_post pred nl rho1 n1 w' Q -> program_post pred nl rho n w' Q.
Proof.
  intros A L [rho2 [next [out [ll [lf [A2 [L2 Rest]]]]]]].
  exists rho2,next,out,ll,lf; split; [|split; [lia|exact Rest]].
  intros z H; rewrite A2; [apply A; exact H|lia].
Qed.
Lemma program_result_rebase specs pred nl impl rho rho1 w n n1 p Q : agrees_below n rho rho1 -> n<=n1 ->
  below n (program_vars specs p) -> program_result pred nl impl rho1 w n1 p Q -> program_result pred nl impl rho w n p Q.
Proof.
  intros A L B [Safe All]; split.
  - eapply (@program_safe_agree p specs impl rho1 rho w); [intros z H; apply A,B,H|exact Safe].
  - intros w' Run; apply (@program_post_weaken pred nl rho rho1 n n1 w' Q A L),All.
    eapply (@program_runs_agree specs impl rho rho1); [exact Run|]. intros z H; symmetry; apply A,B,H.
Qed.
Lemma program_result_if_true pred nl impl rho w n g a b v Q : cevaluates rho w g v -> v<>0 ->
  program_result pred nl impl rho w n a Q -> program_result pred nl impl rho w n (PIf g a b) Q.
Proof.
  intros Eval Nonzero [Safe All]; split.
  - exists v; split; [exact Eval|]. split; [auto|intro H; contradiction].
  - intros w' Run; inversion Run; subst.
    + apply All; assumption.
    + assert (v=0) by (eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma program_result_if_false pred nl impl rho w n g a b Q : cevaluates rho w g 0 ->
  program_result pred nl impl rho w n b Q -> program_result pred nl impl rho w n (PIf g a b) Q.
Proof.
  intros Eval [Safe All]; split.
  - exists 0; split; [exact Eval|]. split; [intro H; contradiction|auto].
  - intros w' Run; inversion Run; subst.
    + assert (v=0) by (eapply cevaluates_deterministic; eauto); contradiction.
    + apply All; assumption.
Qed.

Theorem exec_program_sound p : forall pred nl impl cert check wu cu specs code s w rho n log Q final,
  program_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_program pred cert check wu cu specs code s p n log Q = (true,final) -> log_valid pred nl final ->
  program_result pred nl impl rho w n p Q.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred nl impl cert check wu cu specs code s w rho n log Q final Interfaces Model Wf Bs Bp Keep Run Valid;
    pose proof Interfaces as [Sound Policy Local WU WS CU CS Contracts Selectors]; cbn in Run,Bp.
  - split; [exact I|]. intros w' Actual; inversion Actual; subst.
    exists rho,n,s,log,final; split; [intros z H; reflexivity|]. split; [lia|].
    split; [exact Model|]. split; [exact Wf|]. split; [exact Bs|]. split; [exact Run|]. split; [|exact Valid].
    eapply ProduceCPS.continuation_input_valid; eauto.
  - apply below_app in Bp as [Bl Be].
    destruct (@exec_assignment_sound pred nl rho check wu code loc s w l e T n log Q final
      Sound Local WU WS Model Wf Bs Bl Be Keep Run Valid)
      as [rho' [next [out [w' [ll [lf [Ag [Le [Executed [M [Wo [B [End [Vl Vf]]]]]]]]]]]]]].
    split; [exists w'; exact Executed|]. intros actual Actual; inversion Actual; subst.
    assert (w'=actual) by (eapply assignment_deterministic; eauto); subst actual.
    exists rho',next,out,ll,lf; tauto.
  - apply below_app in Bp as [Bes Bp]; apply below_app in Bp as [Bpre Bpost].
    destruct (@exec_source_call_sound pred nl rho cert check cu code loc s fn es x T (requires (specs fn)) (ensures (specs fn))
      (select_plan (specs fn)) n w impl log Q final Sound Policy Local (Contracts fn) CU CS (Selectors fn)
      Model Wf Bs Bes Bpre Bpost Keep Run Valid)
      as [values [address [Args [Addr [Exists All]]]]].
    split.
    + exists values,address; split; [exact Args|]. split; [exact Addr|]. split; [exact Exists|].
      intros v middle Step; destruct (All v middle Step) as [rho' [next [out [w' [ll [lf [Ag [Le [Write Rest]]]]]]]]].
      exists w'; exact Write.
    + intros actual Actual.
      inversion Actual as [| |w0 middle wfinal loc0 fn0 es0 x0 T0 values0 address0 result0 EArgs EAddr EStep EWrite| | |]; subst.
      assert (values=values0) by (eapply arguments_evaluate_deterministic; eauto); subst values0.
      assert (address=address0) by congruence; subst address0.
      destruct (All result0 middle EStep) as [rho' [next [out [w' [ll [lf [Ag [Lt [Write [M [Wo [B [End [Vl Vf]]]]]]]]]]]]]].
      assert (w'=actual) by (eapply concrete_write_deterministic; eauto); subst actual.
      exists rho',next,out,ll,lf; split; [exact Ag|]. split; [lia|tauto].
  - apply below_app in Bp as [Ba Bb].
    assert (forall next, preserves_log (fun st lt => exec_program pred cert check wu cu specs code st b next lt Q)) as Kb.
    { intros next st lt v H; apply exec_program_keeps_log; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Model Wf Bs Ba Kb Run Valid) as [SafeA AllA].
    assert (forall w1, program_runs impl rho w a w1 -> program_result pred nl impl rho w1 n b Q) as Rest.
    { intros w1 Ra; destruct (AllA w1 Ra) as [rho1 [n1 [s1 [l1 [f1 [Ag1 [Le1 [M1 [W1 [B1 [RunB [Vl1 Vf1]]]]]]]]]]]].
      apply (@program_result_rebase specs pred nl impl rho rho1 w1 n n1 b Q Ag1 Le1 Bb).
      apply (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces M1 W1 B1 (@below_mono n n1 _ Le1 Bb) Keep RunB Vf1). }
    split.
    + split; [exact SafeA|]. intros w1 Ra; exact (proj1 (Rest w1 Ra)).
    + intros w' Actual; inversion Actual as [| | |w0 w1 w2 a0 b0 Ra Rb| |]; subst.
      exact (proj2 (Rest w1 Ra) w' Rb).
  - apply below_app in Bp as [Bg Bp]; apply below_app in Bp as [Ba Bb].
    set (Kg := fun out : answer => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_program pred cert check wu cu specs code st a (next_symbol out) lt Q)
      (fun sf lf => exec_program pred cert check wu cu specs code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Gkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt u Hu; apply exec_program_keeps_log; auto. }
    destruct (@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Gkeep Run Valid)
      as [rho1 [guard [fg [Ag1 [Le1 [B1 [Bt [M1 [W1 [Eval [Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct (Nat.eq_dec (denote rho1 (output_value guard)) 0) as [Zero|Nonzero].
    + assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => exec_program pred cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf => exec_program pred cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard Branch Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply program_result_if_false; [rewrite <- Zero; exact Eval|].
      apply (@program_result_rebase specs pred nl impl rho rho1 w n (next_symbol guard) b Q Ag1 Le1 Bb).
      apply (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Mb W1 Bound
        (@below_mono n (next_symbol guard) _ Le1 Bb) Keep Rb Vb).
    + assert (preserves_log (fun sf lf => exec_program pred cert check wu cu specs code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt v H; apply exec_program_keeps_log; auto. }
      destruct (@branch_true_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => exec_program pred cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf => exec_program pred cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep Branch Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      eapply program_result_if_true; [exact Eval|exact Nonzero|].
      apply (@program_result_rebase specs pred nl impl rho rho1 w n (next_symbol guard) a Q Ag1 Le1 Ba).
      apply (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Ma W1 Bound
        (@below_mono n (next_symbol guard) _ Le1 Ba) Keep Ra Va).
Qed.
