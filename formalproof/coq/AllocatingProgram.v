From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds AssignmentCPS SourceExec
  ReturnCall CallBounds CallArguments TemplateCall SourceCall ProgramExec HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall HybridSourceCall MixedAssertions MixedTemplateCall MixedSourceCall MixedProgram DeclarationCPS FiniteExecution FiniteMixedCalls AllocatorSourceCall.
Import ListNotations.
Set Implicit Arguments.
Record allocating_interfaces pred nl cert check write_update call_update (specs : mixed_specification_table) (allocations:nat->option(list nat)) impl : Prop := {
  allocating_program_solver : symcheck_sound check;
  allocating_program_policy : policy_sound pred cert;
  allocating_program_predicates : predicates_local pred;
  allocating_program_write_update : write_updater_sound pred nl write_update;
  allocating_program_write_scope : write_updater_scoped write_update;
  allocating_program_call_update : call_updater_sound pred nl (interpreted_call impl) call_update;
  allocating_program_call_scope : call_updater_scoped call_update;
  allocating_program_contracts : forall fn, finite_mixed_contract pred nl impl fn (mprivate (specs fn)) (mrequires (specs fn)) (mensures (specs fn)) (allocations fn);
  allocating_program_selectors : forall fn, selector_scoped (mselect (specs fn));
  allocating_program_private : forall fn, private_selector_sound pred nl (mkeep (specs fn)) (mprivate (specs fn));
  allocating_program_finite : functions_preserve_finiteness impl
}.
Fixpoint exec_allocating_program pred nl cert check write_update call_update specs allocations code s p n log (Q : nat -> continuation) := match p with
  | PSkip => Q n s log
  | PAssign loc l e T => exec_assignment pred check write_update code loc s l e T n log Q
  | PCall loc fn es x T => exec_source_allocator_call pred nl cert check (mkeep (specs fn)) call_update code loc s fn es x T
      (mrequires (specs fn)) (mensures (specs fn)) (allocations fn) (mselect (specs fn)) n log Q
  | PSeq a b => exec_allocating_program pred nl cert check write_update call_update specs allocations code s a n log
      (fun n1 s1 l1 => exec_allocating_program pred nl cert check write_update call_update specs allocations code s1 b n1 l1 Q)
  | PIf g a b => ceval Executing check s g n log (fun out => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_allocating_program pred nl cert check write_update call_update specs allocations code st a (next_symbol out) lt Q)
      (fun sf lf => exec_allocating_program pred nl cert check write_update call_update specs allocations code sf b (next_symbol out) lf Q) (output_log out)) end.
Theorem exec_allocating_program_keeps_log p : forall pred nl cert check wu cu specs allocations code s n log Q,
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_allocating_program pred nl cert check wu cu specs allocations code s p n log Q)).
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred nl cert check wu cu specs allocations code s n log Q Keep v H; cbn.
  - apply Keep; exact H.
  - apply exec_assignment_keeps_log; auto.
  - apply exec_source_allocator_call_keeps_log; auto.
  - apply IHa; [|exact H]. intros next st lt z Hz; apply IHb; auto.
  - apply ceval_keeps_log; [|exact H]. intros out z Hz; apply branch_keeps_log; auto;
      intros st lt u Hu; [apply IHa|apply IHb]; auto.
Qed.
Theorem exec_allocating_program_sound p : forall pred nl impl cert check wu cu specs allocations code s w rho n log Q final,
  allocating_interfaces pred nl cert check wu cu specs allocations impl ->finite_world w ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (mixed_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_allocating_program pred nl cert check wu cu specs allocations code s p n log Q = (true,final) -> log_valid pred nl final ->
  program_result pred nl impl rho w n p Q.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred nl impl cert check wu cu specs allocations code s w rho n log Q final Interfaces Fin Model Wf Bs Bp Keep Run Valid;
    pose proof Interfaces as [Sound Policy Local WU WS CU CS Contracts Selectors Privates Finite]; cbn in Run,Bp.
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
    destruct (@exec_source_allocator_call_sound pred nl rho cert check (mkeep (specs fn)) cu code loc s fn es x T (mrequires (specs fn)) (mensures (specs fn))
      (allocations fn) (mselect (specs fn)) n w impl (mprivate (specs fn)) log Q final Sound Policy Local (Contracts fn) Fin CU CS (Selectors fn) (Privates fn)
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
    assert (forall next, preserves_log (fun st lt => exec_allocating_program pred nl cert check wu cu specs allocations code st b next lt Q)) as Kb.
    { intros next st lt v H; apply exec_allocating_program_keeps_log; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Fin Model Wf Bs Ba Kb Run Valid) as [SafeA AllA].
    assert (forall w1, program_runs impl rho w a w1 -> program_result pred nl impl rho w1 n b Q) as Rest.
    { intros w1 Ra; destruct (AllA w1 Ra) as [rho1 [n1 [s1 [l1 [f1 [Ag1 [Le1 [M1 [W1 [B1 [RunB [Vl1 Vf1]]]]]]]]]]]].
      apply (@mixed_result_rebase specs pred nl impl rho rho1 w1 n n1 b Q Ag1 Le1 Bb).
      assert(finite_world w1)as Fin1 by(eapply program_preserves_finiteness; eauto).
      apply (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Fin1 M1 W1 B1 (@below_mono n n1 _ Le1 Bb) Keep RunB Vf1). }
    split.
    + split; [exact SafeA|]. intros w1 Ra; exact (proj1 (Rest w1 Ra)).
    + intros w' Actual; inversion Actual as [| | |w0 w1 w2 a0 b0 Ra Rb| |]; subst.
      exact (proj2 (Rest w1 Ra) w' Rb).
  - apply below_app in Bp as [Bg Bp]; apply below_app in Bp as [Ba Bb].
    set (Kg := fun out : answer => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_allocating_program pred nl cert check wu cu specs allocations code st a (next_symbol out) lt Q)
      (fun sf lf => exec_allocating_program pred nl cert check wu cu specs allocations code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Gkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt u Hu; apply exec_allocating_program_keeps_log; auto. }
    destruct (@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Gkeep Run Valid)
      as [rho1 [guard [fg [Ag1 [Le1 [B1 [Bt [M1 [W1 [Eval [Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct (Nat.eq_dec (denote rho1 (output_value guard)) 0) as [Zero|Nonzero].
    + assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => exec_allocating_program pred nl cert check wu cu specs allocations code st a (next_symbol guard) lt Q)
        (fun sf lf => exec_allocating_program pred nl cert check wu cu specs allocations code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard Branch Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply program_result_if_false; [rewrite <- Zero; exact Eval|].
      apply (@mixed_result_rebase specs pred nl impl rho rho1 w n (next_symbol guard) b Q Ag1 Le1 Bb).
      apply (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Fin Mb W1 Bound
        (@below_mono n (next_symbol guard) _ Le1 Bb) Keep Rb Vb).
    + assert (preserves_log (fun sf lf => exec_allocating_program pred nl cert check wu cu specs allocations code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt v H; apply exec_allocating_program_keeps_log; auto. }
      destruct (@branch_true_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => exec_allocating_program pred nl cert check wu cu specs allocations code st a (next_symbol guard) lt Q)
        (fun sf lf => exec_allocating_program pred nl cert check wu cu specs allocations code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep Branch Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      eapply program_result_if_true; [exact Eval|exact Nonzero|].
      apply (@mixed_result_rebase specs pred nl impl rho rho1 w n (next_symbol guard) a Q Ag1 Le1 Ba).
      apply (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Fin Ma W1 Bound
        (@below_mono n (next_symbol guard) _ Le1 Ba) Keep Ra Va).
Qed.
