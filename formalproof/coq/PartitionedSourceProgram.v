From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
Import ListNotations.
Set Implicit Arguments.
(* The concrete program relation is unchanged. Calls use the tagged full-source
   pipeline, including its actual precondition VCs, post-production and writeback. *)
Section SourceProgram.
Variable fuel : nat.
Variable canonical : symcheck.
Variable table : read_predicate_table.

Record partitioned_function_spec := PartitionedFunctionSpec {
  ps_requires : read_formula; ps_ensures : read_formula;
  ps_select : source_private_selector; ps_keep : resource -> bool;
  ps_private : list nat -> world -> permission
}.
Definition partitioned_specification_table := nat -> partitioned_function_spec.
Fixpoint partitioned_program_vars (specs : partitioned_specification_table) p := match p with
  | PSkip => [] | PAssign _ l e _ => lvalue_vars l ++ cexpr_vars e
  | PCall _ fn es _ _ => flat_map cexpr_vars es ++ read_formula_vars (ps_requires (specs fn)) ++ read_formula_vars (ps_ensures (specs fn))
  | PSeq a b => partitioned_program_vars specs a ++ partitioned_program_vars specs b
  | PIf g a b => cexpr_vars g ++ partitioned_program_vars specs a ++ partitioned_program_vars specs b end.
Fixpoint exec_partitioned_program nl cert check write_update call_update specs code s p n log (Q : nat -> continuation) := match p with
  | PSkip => Q n s log
  | PAssign loc l e T => exec_assignment (recursive_read_predicates canonical table nl) check write_update code loc s l e T n log Q
  | PCall loc fn es x T => exec_partitioned_source_call fuel canonical check table nl cert (ps_keep (specs fn)) call_update code loc s fn es x T
      (ps_requires (specs fn)) (ps_ensures (specs fn)) (ps_select (specs fn)) n log Q
  | PSeq a b => exec_partitioned_program nl cert check write_update call_update specs code s a n log
      (fun n1 s1 l1 => exec_partitioned_program nl cert check write_update call_update specs code s1 b n1 l1 Q)
  | PIf g a b => ceval Executing check s g n log (fun out => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_partitioned_program nl cert check write_update call_update specs code st a (next_symbol out) lt Q)
      (fun sf lf => exec_partitioned_program nl cert check write_update call_update specs code sf b (next_symbol out) lf Q) (output_log out)) end.
Lemma partitioned_runs_agree specs impl rho rho' w p w' : program_runs impl rho w p w' ->
  agree_on (partitioned_program_vars specs p) rho rho' -> program_runs impl rho' w p w'.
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
Lemma partitioned_safe_agree p : forall specs impl rho rho' w,
  agree_on (partitioned_program_vars specs p) rho rho' -> program_safe impl rho w p -> program_safe impl rho' w p.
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
      apply Sb. eapply (@partitioned_runs_agree specs impl rho' rho); [exact Run|].
      intros z H; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as [v [E [Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact E]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro H.
      * apply (IHa specs impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply Yes,H].
      * apply (IHb specs impl rho rho' w); [intros z Hz; apply Agree; repeat rewrite in_app_iff; auto|apply No,H].
Qed.
Record partitioned_interfaces nl cert check write_update call_update (specs : partitioned_specification_table) impl demand checker : Prop := {
  source_program_checker : checker_sound (recursive_read_predicates canonical table nl) nl checker;
  source_program_canonical : symcheck_sound canonical;
  source_program_solver : symcheck_sound check;
  source_program_nl_local : nl_footprint_local nl;
  source_program_demand : nl_demand_sound nl demand;
  source_program_declarations : forall id, verify_scoped_declaration canonical table nl demand id checker=true;
  source_program_coverage : forall id args origin, length args=read_predicate_arity(table id) -> below origin(terms_vars args) ->
    source_exposure_coverage (recursive_read_predicates canonical table nl) nl owned_predicate_context args (read_predicate_body(table id)) origin;
  source_program_policy : policy_sound (recursive_read_predicates canonical table nl) cert;
  source_program_write_update : write_updater_sound (recursive_read_predicates canonical table nl) nl write_update;
  source_program_write_scope : write_updater_scoped write_update;
  source_program_call_update : call_updater_sound (recursive_read_predicates canonical table nl) nl (interpreted_call impl) call_update;
  source_program_call_scope : call_updater_scoped call_update;
  source_program_contracts : forall fn, source_declared_contract (recursive_read_predicates canonical table nl) nl impl fn (ps_private(specs fn)) (ps_requires(specs fn)) (ps_ensures(specs fn));
  source_program_private : forall fn before, source_selector_protected (recursive_read_predicates canonical table nl) nl (ps_private(specs fn)) (ps_select(specs fn)) before
}.
Theorem exec_partitioned_program_keeps_log p : forall nl cert check wu cu specs code s n log Q,
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_partitioned_program nl cert check wu cu specs code s p n log Q)).
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros nl cert check wu cu specs code s n log Q Keep v H; cbn.
  - apply Keep; exact H.
  - apply exec_assignment_keeps_log; auto.
  - apply exec_partitioned_source_call_keeps; auto.
  - apply IHa; [|exact H]. intros next st lt z Hz; apply IHb; auto.
  - apply ceval_keeps_log; [|exact H]. intros out z Hz; apply branch_keeps_log; auto;
      intros st lt u Hu; [apply IHa|apply IHb]; auto.
Qed.
Lemma partitioned_result_rebase specs nl impl rho rho1 w n n1 p Q : agrees_below n rho rho1 -> n<=n1 ->
  below n (partitioned_program_vars specs p) -> program_result (recursive_read_predicates canonical table nl) nl impl rho1 w n1 p Q -> program_result (recursive_read_predicates canonical table nl) nl impl rho w n p Q.
Proof.
  intros A L B [Safe All]; split.
  - eapply (@partitioned_safe_agree p specs impl rho1 rho w); [intros z H; apply A,B,H|exact Safe].
  - intros w' Run; apply (@program_post_weaken (recursive_read_predicates canonical table nl) nl rho rho1 n n1 w' Q A L),All.
    eapply (@partitioned_runs_agree specs impl rho rho1); [exact Run|]. intros z H; symmetry; apply A,B,H.
Qed.
Theorem exec_partitioned_program_sound p : forall nl impl cert check wu cu specs code s w rho n log Q final demand checker,
  partitioned_interfaces nl cert check wu cu specs impl demand checker ->
  models (recursive_read_predicates canonical table nl) nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (partitioned_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_partitioned_program nl cert check wu cu specs code s p n log Q = (true,final) -> log_valid (recursive_read_predicates canonical table nl) nl final ->
  program_result (recursive_read_predicates canonical table nl) nl impl rho w n p Q.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros nl impl cert check wu cu specs code s w rho n log Q final demand checker Interfaces Model Wf Bs Bp Keep Run Valid;
    pose proof Interfaces as [Checker Canonical Sound NLocal Demand Declarations Coverage Policy WU WS CU CS Contracts Privates];
    pose proof (@recursive_read_predicates_local canonical table nl NLocal) as Local; cbn in Run,Bp.
  - split; [exact I|]. intros w' Actual; inversion Actual; subst.
    exists rho,n,s,log,final; split; [intros z H; reflexivity|]. split; [lia|].
    split; [exact Model|]. split; [exact Wf|]. split; [exact Bs|]. split; [exact Run|]. split; [|exact Valid].
    eapply ProduceCPS.continuation_input_valid; eauto.
  - apply below_app in Bp as [Bl Be].
    destruct (@exec_assignment_sound (recursive_read_predicates canonical table nl) nl rho check wu code loc s w l e T n log Q final
      Sound Local WU WS Model Wf Bs Bl Be Keep Run Valid)
      as [rho' [next [out [w' [ll [lf [Ag [Le [Executed [M [Wo [B [End [Vl Vf]]]]]]]]]]]]]].
    split; [exists w'; exact Executed|]. intros actual Actual; inversion Actual; subst.
    assert (w'=actual) by (eapply assignment_deterministic; eauto); subst actual.
    exists rho',next,out,ll,lf; tauto.
  - apply below_app in Bp as [Bes Bp]; apply below_app in Bp as [Bpre Bpost].
    destruct (@exec_partitioned_source_call_sound fuel canonical check table nl demand checker
      Checker Canonical Sound NLocal Demand Declarations Coverage rho s w loc fn es x T n
      (ps_requires(specs fn)) (ps_ensures(specs fn)) cert (ps_keep(specs fn)) (ps_select(specs fn)) cu code impl
      (ps_private(specs fn)) log Q final Policy (Contracts fn) CU CS (Privates fn w)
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
    assert (forall next, preserves_log (fun st lt => exec_partitioned_program nl cert check wu cu specs code st b next lt Q)) as Kb.
    { intros next st lt v H; apply exec_partitioned_program_keeps_log; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Model Wf Bs Ba Kb Run Valid) as [SafeA AllA].
    assert (forall w1, program_runs impl rho w a w1 -> program_result (recursive_read_predicates canonical table nl) nl impl rho w1 n b Q) as Rest.
    { intros w1 Ra; destruct (AllA w1 Ra) as [rho1 [n1 [s1 [l1 [f1 [Ag1 [Le1 [M1 [W1 [B1 [RunB [Vl1 Vf1]]]]]]]]]]]].
      apply (@partitioned_result_rebase specs nl impl rho rho1 w1 n n1 b Q Ag1 Le1 Bb).
      apply (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces M1 W1 B1 (@below_mono n n1 _ Le1 Bb) Keep RunB Vf1). }
    split.
    + split; [exact SafeA|]. intros w1 Ra; exact (proj1 (Rest w1 Ra)).
    + intros w' Actual; inversion Actual as [| | |w0 w1 w2 a0 b0 Ra Rb| |]; subst.
      exact (proj2 (Rest w1 Ra) w' Rb).
  - apply below_app in Bp as [Bg Bp]; apply below_app in Bp as [Ba Bb].
    set (Kg := fun out : answer => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => exec_partitioned_program nl cert check wu cu specs code st a (next_symbol out) lt Q)
      (fun sf lf => exec_partitioned_program nl cert check wu cu specs code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Gkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt u Hu; apply exec_partitioned_program_keeps_log; auto. }
    destruct (@ceval_sound_wf g (recursive_read_predicates canonical table nl) nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Gkeep Run Valid)
      as [rho1 [guard [fg [Ag1 [Le1 [B1 [Bt [M1 [W1 [Eval [Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct (Nat.eq_dec (denote rho1 (output_value guard)) 0) as [Zero|Nonzero].
    + assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound (recursive_read_predicates canonical table nl) nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => exec_partitioned_program nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf => exec_partitioned_program nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard Branch Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply program_result_if_false; [rewrite <- Zero; exact Eval|].
      apply (@partitioned_result_rebase specs nl impl rho rho1 w n (next_symbol guard) b Q Ag1 Le1 Bb).
      apply (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Mb W1 Bound
        (@below_mono n (next_symbol guard) _ Le1 Bb) Keep Rb Vb).
    + assert (preserves_log (fun sf lf => exec_partitioned_program nl cert check wu cu specs code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt v H; apply exec_partitioned_program_keeps_log; auto. }
      destruct (@branch_true_sound (recursive_read_predicates canonical table nl) nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt => exec_partitioned_program nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf => exec_partitioned_program nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep Branch Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      eapply program_result_if_true; [exact Eval|exact Nonzero|].
      apply (@partitioned_result_rebase specs nl impl rho rho1 w n (next_symbol guard) a Q Ag1 Le1 Ba).
      apply (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interfaces Ma W1 Bound
        (@below_mono n (next_symbol guard) _ Le1 Ba) Keep Ra Va).
Qed.

End SourceProgram.
