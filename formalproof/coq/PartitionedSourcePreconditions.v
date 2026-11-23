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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceCall.

Theorem partitioned_source_template_precondition fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q final rho before :
 symcheck_sound check ->
 models(recursive_read_predicates check table nl)nl rho context before ->bounded_state n context ->
 below n(terms_vars args) ->below n(read_formula_vars pre) ->(forall next,preserves_log(Q next)) ->
 partitioned_source_template_call fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)nl rho(terms_denote rho args)before pre logical.
Proof.
 intros Sound Model Bound Args Vars Keep Run Valid.
 exact(@partitioned_source_return_pre fuel check actual_check table nl cert keep select upd code old context
 (fresh_call_event loc fn args destination T n)args pre(Sym n::args)post(S n)log Q final rho before
 Sound Model(@below_mono n(S n)_ ltac:(lia)Bound)(@below_mono n(S n)_ ltac:(lia)Args)
 (@below_mono n(S n)_ ltac:(lia)Vars)Keep Run Valid).
Qed.
Theorem partitioned_source_precondition fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n w log Q final rho :
 symcheck_sound check ->symcheck_sound actual_check ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->below n(read_formula_vars pre) ->(forall next,preserves_log(Q next)) ->
 exec_partitioned_source_call fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->forall values,arguments_evaluate rho w es values ->
 exists logical,subperm logical(wperm w) /\read_source_meaning(recursive_read_predicates check table nl)nl rho values w pre logical.
Proof.
 intros Sound ActualSound Model Wf Bound ExprVars PreVars Keep Run Valid values Actual.
 set(K:=fun argstate args next ll=>match get_local x(gamma(freeze argstate))with
 |None=>(false,ll)
 |Some destination=>partitioned_source_template_call fuel check actual_check table nl cert keep(select argstate args next)upd code s argstate
 loc fn args destination T next pre post ll Q end).
 assert(arguments_keeps_log K)as KeepK.
 { intros argstate args next ll v Member; unfold K; destruct(get_local x(gamma(freeze argstate)));
 [apply partitioned_source_template_call_keeps; assumption|exact Member]. }
 destruct(@eval_arguments_sound es(recursive_read_predicates check table nl)nl rho actual_check s w n log K final
 ActualSound Model Wf Bound ExprVars KeepK Run Valid)
 as(rho1 & argstate & args & na & logs & done & Agree & Le & ArgBound & ArgsBound & ArgModel & ArgWf & Eval & CallRun & VL & VF).
 assert(values=terms_denote rho1 args)as Eq by(eapply arguments_evaluate_deterministic; eauto); subst values.
 unfold K in CallRun; destruct(get_local x(gamma(freeze argstate)))as[destination|]eqn:Get; [|discriminate].
 destruct(@partitioned_source_template_precondition fuel check actual_check table nl cert keep(select argstate args na)upd code s argstate
 loc fn args destination T na pre post logs Q done rho1 w Sound ArgModel ArgBound ArgsBound
 (@below_mono n na _ Le PreVars)Keep CallRun VF)as[logical[Sub Meaning]].
 exists logical; split; [exact Sub|].
 apply(@read_source_agree pre(recursive_read_predicates check table nl)nl rho rho1(terms_denote rho1 args)w logical(bounded_agreement PreVars Agree)),Meaning.
Qed.

From HybridQCP Require Import PartitionedSourceProgram ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed LoopBackedge WellFormedCPS.
Fixpoint partitioned_calls_ready pred nl specs impl rho w p : Prop := match p with
  | PSkip | PAssign _ _ _ _ => True
  | PCall _ fn es _ _ => forall values, arguments_evaluate rho w es values ->
      exists pc, subperm pc (wperm w) /\ read_source_meaning pred nl rho values w (ps_requires (specs fn)) pc
  | PSeq a b => partitioned_calls_ready pred nl specs impl rho w a /\ forall w1,
      program_runs impl rho w a w1 -> partitioned_calls_ready pred nl specs impl rho w1 b
  | PIf g a b => forall v, cevaluates rho w g v ->
      (v<>0 -> partitioned_calls_ready pred nl specs impl rho w a) /\
      (v=0 -> partitioned_calls_ready pred nl specs impl rho w b) end.
Lemma partitioned_calls_ready_agree p : forall pred nl specs impl rho rho' w,
  agree_on (partitioned_program_vars specs p) rho rho' -> partitioned_calls_ready pred nl specs impl rho w p ->
  partitioned_calls_ready pred nl specs impl rho' w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred nl specs impl rho rho' w A Ready; cbn in A,Ready |- *; try exact I.
  - intros values Eval.
    assert (arguments_evaluate rho w es values) as Eval0.
    { eapply arguments_evaluate_agree; [|exact Eval]. intros z H; symmetry; apply A,in_or_app; auto. }
    destruct (Ready values Eval0) as [pc [Sub Pre]]; exists pc; split; [exact Sub|].
    apply (@read_source_agree (ps_requires (specs fn)) pred nl rho rho' values w pc); [|exact Pre].
    intros z H; apply A; repeat rewrite in_app_iff; auto.
  - destruct Ready as [Ra Rb]; split.
    + eapply IHa; [|exact Ra]. intros z H; apply A,in_or_app; auto.
    + intros w1 Run; eapply IHb; [|apply Rb].
      * intros z H; apply A,in_or_app; auto.
      * eapply (@partitioned_runs_agree specs impl rho' rho); [exact Run|]. intros z H; symmetry; apply A,in_or_app; auto.
  - intros v E; assert (cevaluates rho w g v) as E0.
    { eapply cevaluates_agree; [|exact E]. intros z H; symmetry; apply A; repeat rewrite in_app_iff; auto. }
    destruct (Ready v E0) as [Ra Rb]; split; intro V.
    + eapply IHa; [|apply Ra,V]. intros z H; apply A; repeat rewrite in_app_iff; auto.
    + eapply IHb; [|apply Rb,V]. intros z H; apply A; repeat rewrite in_app_iff; auto.
Qed.
Lemma partitioned_calls_ready_rebase pred nl specs impl rho rho' w n p :
  agrees_below n rho rho' -> below n (partitioned_program_vars specs p) ->
  partitioned_calls_ready pred nl specs impl rho' w p -> partitioned_calls_ready pred nl specs impl rho w p.
Proof. intros A B R; eapply partitioned_calls_ready_agree; [|exact R]. intros z H; apply A,B,H. Qed.
Section Ready.
Variable fuel : nat.
Variable canonical : symcheck.
Variable table : read_predicate_table.
Let pred nl := recursive_read_predicates canonical table nl.
Theorem exec_partitioned_calls_ready p : forall nl impl cert check wu cu specs code s w rho n log Q final demand checker,
  partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
  models (pred nl) nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (partitioned_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q=(true,final) -> log_valid (pred nl) nl final ->
  partitioned_calls_ready (pred nl) nl specs impl rho w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros nl impl cert check wu cu specs code s w rho n log Q final demand checker Interfaces Model Wf Bs Bp Keep Run Valid;
    pose proof Interfaces as [Checker Canonical Sound Local Demand Accepted Coverage Policy WU WS CU CS Contracts Selectors]; cbn in Run,Bp |- *; try exact I.
  - apply below_app in Bp as [Bes Bp]; apply below_app in Bp as [Bpre Bpost].
    exact (@partitioned_source_precondition fuel canonical check table nl cert (ps_keep (specs fn)) cu code loc s fn es x T (ps_requires (specs fn))
      (ps_ensures (specs fn)) (ps_select (specs fn)) n w log Q final rho Canonical Sound Model Wf Bs Bes Bpre Keep Run Valid).
  - apply below_app in Bp as [Ba Bb].
    assert (forall next, preserves_log (fun st lt=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code st b next lt Q)) as Kb.
    { intros next st lt v H; apply exec_partitioned_program_keeps_log; auto. }
    split.
    + exact (IHa nl impl cert check wu cu specs code s w rho n log _ final demand checker Interfaces Model Wf Bs Ba Kb Run Valid).
    + intros w1 Actual.
      destruct (@exec_partitioned_program_sound fuel canonical table a nl impl cert check wu cu specs code s w rho n log _ final
        demand checker Interfaces Model Wf Bs Ba Kb Run Valid) as [Safe All].
      destruct (All w1 Actual) as [rho1 [n1 [s1 [l1 [f1 [Ag [Le [M1 [W1 [B1 [Run1 [Vl Vf]]]]]]]]]]]].
      apply (@partitioned_calls_ready_rebase (pred nl) nl specs impl rho rho1 w1 n b Ag Bb).
      exact (IHb nl impl cert check wu cu specs code s1 w1 rho1 n1 l1 Q f1
        demand checker Interfaces M1 W1 B1 (@below_mono n n1 _ Le Bb) Keep Run1 Vf).
  - apply below_app in Bp as [Bg Bp]; apply below_app in Bp as [Ba Bb].
    set (Kg := fun out : answer=>BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code st a (next_symbol out) lt Q)
      (fun sf lf=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Kkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt z Hz; apply exec_partitioned_program_keeps_log; auto. }
    destruct (@ceval_sound_wf g (pred nl) nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Kkeep Run Valid)
      as [rho1 [guard [fg [Ag [Le [B1 [Bt [M1 [W1 [Eval [Branch Vg]]]]]]]]]]].
    intros v Actual; assert (v=denote rho1 (output_value guard)) as Eq by (eapply cevaluates_deterministic; eauto); subst v.
    unfold Kg in Branch; split.
    + intro Nonzero.
      assert (preserves_log (fun sf lf=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt z Hz; apply exec_partitioned_program_keeps_log; auto. }
      destruct (@branch_true_sound (pred nl) nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep Branch Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply (@partitioned_calls_ready_rebase (pred nl) nl specs impl rho rho1 w n a Ag Ba).
      exact (IHa nl impl cert check wu cu specs code _ w rho1 _ (output_log guard) Q la demand checker Interfaces Ma W1 Bound
        (@below_mono n (next_symbol guard) _ Le Ba) Keep Ra Va).
    + intro Zero.
      assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound (pred nl) nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard Branch Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply (@partitioned_calls_ready_rebase (pred nl) nl specs impl rho rho1 w n b Ag Bb).
      exact (IHb nl impl cert check wu cu specs code _ w rho1 _ lb Q _ demand checker Interfaces Mb W1 Bound
        (@below_mono n (next_symbol guard) _ Le Bb) Keep Rb Vb).
Qed.

End Ready.
