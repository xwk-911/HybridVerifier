From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds EvalWellFormed
  MemoryFrame WriteCPS WriteBounds CallBoundary ReturnCall FreshCall CallBounds CallArguments TemplateCall SourceCall ProgramExec
  HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall HybridSourceCall HybridProgram
  MixedAssertions MixedInstantiation MixedProduction MixedConsumeCPS MixedCallBoundary MixedTemplateCall MixedSourceCall MixedProgram.
Import ListNotations.
Set Implicit Arguments.

Theorem mixed_template_precondition pred nl rho cert check keep upd code before s loc fn args destination T n
    pre plan post w log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  (forall next, preserves_log(Q next)) ->
  mixed_template_call pred nl cert check keep upd code before s loc fn args destination T n pre plan post log Q=(true,final) ->
  log_valid pred nl final -> exists pc, subperm pc (wperm w) /\
    mixed_meaning pred nl rho (terms_denote rho args) w pre pc.
Proof.
  intros Sound Policy Model Wf Keep Run Valid; unfold mixed_template_call in Run.
  destruct (instantiate_mixed args pre) as [pre'|] eqn:Ip;
    [|destruct (instantiate_mixed (Sym n::args) post); discriminate].
  destruct (instantiate_mixed (Sym n::args) post) as [post'|] eqn:Iq; [|discriminate].
  set (Tail := fun residual ll=>produce_mixed check (call_post_boundary residual) post' (S n) ll
    (fun next returned lp=>template_return_cps pred check upd code before
      (fresh_call_event loc fn args destination T n) next returned lp Q)).
  assert (preserves_log Tail) as KT.
  { intros residual ll; apply produce_mixed_keeps_log; intros next returned lp; apply template_return_keeps_log,Keep. }
  destruct (@consume_mixed_sound pred nl rho cert check keep loc s w pre' plan log Tail final Sound Policy Model Wf KT Run Valid)
    as [pc [out [ll [lf [Sub [Pre Rest]]]]]].
  exists pc; split; [exact Sub|]. apply (@instantiate_mixed_correct args pre pre' pred nl rho w pc Ip); exact Pre.
Qed.
Theorem mixed_source_precondition pred nl rho cert check keep upd code loc s fn es x T pre post select n w log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  bounded_state n s -> below n (flat_map cexpr_vars es) -> below n (hformula_vars pre) ->
  (forall next, preserves_log(Q next)) ->
  exec_source_mixed_call pred nl cert check keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
  log_valid pred nl final -> forall values, arguments_evaluate rho w es values ->
    exists pc, subperm pc (wperm w) /\ mixed_meaning pred nl rho values w pre pc.
Proof.
  intros Sound Policy Model Wf Bs Bes Bpre Keep Run Valid values Actual.
  set (K := fun argstate args next ll=>match get_local x (gamma(freeze argstate)) with
    | None=>(false,ll)
    | Some dest=>mixed_template_call pred nl cert check (keep argstate args) upd code s argstate loc fn args dest T next
        pre (select argstate args next) post ll Q end).
  assert (arguments_keeps_log K) as KK.
  { intros argstate args next ll v H; unfold K; destruct (get_local x (gamma(freeze argstate)));
      [apply mixed_template_call_keeps_log; auto|exact H]. }
  destruct (@eval_arguments_sound es pred nl rho check s w n log K final Sound Model Wf Bs Bes KK Run Valid)
    as [rho1 [argstate [args [na [arglog [argfinal [A1 [Le [Bstate [Bargs [Margs [Wargs [ArgsEval [CallRun [Vl Vf]]]]]]]]]]]]]]].
  assert (values=terms_denote rho1 args) as Values by (eapply arguments_evaluate_deterministic; eauto); subst values.
  unfold K in CallRun; destruct (get_local x (gamma(freeze argstate))) as [dest|] eqn:Get; [|discriminate].
  destruct (@mixed_template_precondition pred nl rho1 cert check (keep argstate args) upd code s argstate loc fn args dest T na
    pre (select argstate args na) post w arglog Q argfinal Sound Policy Margs Wargs Keep CallRun Vf) as [pc [Sub Pre]].
  exists pc; split; [exact Sub|].
  apply (@mixed_meaning_agree pre pred nl rho rho1 (terms_denote rho1 args) w pc (bounded_agreement Bpre A1)); exact Pre.
Qed.

(* An execution property about call sites, not an assumed frame rule. The
   theorem below derives it from the actual recursive symbolic executor. *)
Fixpoint mixed_calls_ready pred nl specs impl rho w p : Prop := match p with
  | PSkip | PAssign _ _ _ _ => True
  | PCall _ fn es _ _ => forall values, arguments_evaluate rho w es values ->
      exists pc, subperm pc (wperm w) /\ mixed_meaning pred nl rho values w (mrequires (specs fn)) pc
  | PSeq a b => mixed_calls_ready pred nl specs impl rho w a /\ forall w1,
      program_runs impl rho w a w1 -> mixed_calls_ready pred nl specs impl rho w1 b
  | PIf g a b => forall v, cevaluates rho w g v ->
      (v<>0 -> mixed_calls_ready pred nl specs impl rho w a) /\
      (v=0 -> mixed_calls_ready pred nl specs impl rho w b) end.
Lemma mixed_calls_ready_agree p : forall pred nl specs impl rho rho' w,
  agree_on (mixed_program_vars specs p) rho rho' -> mixed_calls_ready pred nl specs impl rho w p ->
  mixed_calls_ready pred nl specs impl rho' w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred nl specs impl rho rho' w A Ready; cbn in A,Ready |- *; try exact I.
  - intros values Eval.
    assert (arguments_evaluate rho w es values) as Eval0.
    { eapply arguments_evaluate_agree; [|exact Eval]. intros z H; symmetry; apply A,in_or_app; auto. }
    destruct (Ready values Eval0) as [pc [Sub Pre]]; exists pc; split; [exact Sub|].
    apply (@mixed_meaning_agree (mrequires (specs fn)) pred nl rho rho' values w pc); [|exact Pre].
    intros z H; apply A; repeat rewrite in_app_iff; auto.
  - destruct Ready as [Ra Rb]; split.
    + eapply IHa; [|exact Ra]. intros z H; apply A,in_or_app; auto.
    + intros w1 Run; eapply IHb; [|apply Rb].
      * intros z H; apply A,in_or_app; auto.
      * eapply (@mixed_runs_agree specs impl rho' rho); [exact Run|]. intros z H; symmetry; apply A,in_or_app; auto.
  - intros v E; assert (cevaluates rho w g v) as E0.
    { eapply cevaluates_agree; [|exact E]. intros z H; symmetry; apply A; repeat rewrite in_app_iff; auto. }
    destruct (Ready v E0) as [Ra Rb]; split; intro V.
    + eapply IHa; [|apply Ra,V]. intros z H; apply A; repeat rewrite in_app_iff; auto.
    + eapply IHb; [|apply Rb,V]. intros z H; apply A; repeat rewrite in_app_iff; auto.
Qed.
Lemma mixed_calls_ready_rebase pred nl specs impl rho rho' w n p :
  agrees_below n rho rho' -> below n (mixed_program_vars specs p) ->
  mixed_calls_ready pred nl specs impl rho' w p -> mixed_calls_ready pred nl specs impl rho w p.
Proof. intros A B R; eapply mixed_calls_ready_agree; [|exact R]. intros z H; apply A,B,H. Qed.
Theorem exec_mixed_calls_ready p : forall pred nl impl cert check wu cu specs code s w rho n log Q final,
  mixed_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (mixed_program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_mixed_program pred nl cert check wu cu specs code s p n log Q=(true,final) -> log_valid pred nl final ->
  mixed_calls_ready pred nl specs impl rho w p.
Proof.
  induction p as [|loc l e T|loc fn es x T|a IHa b IHb|g a IHa b IHb];
    intros pred nl impl cert check wu cu specs code s w rho n log Q final Interfaces Model Wf Bs Bp Keep Run Valid;
    pose proof Interfaces as [Sound Policy Local WU WS CU CS Contracts Selectors Private]; cbn in Run,Bp |- *; try exact I.
  - apply below_app in Bp as [Bes Bp]; apply below_app in Bp as [Bpre Bpost].
    exact (@mixed_source_precondition pred nl rho cert check (mkeep (specs fn)) cu code loc s fn es x T (mrequires (specs fn))
      (mensures (specs fn)) (mselect (specs fn)) n w log Q final Sound Policy Model Wf Bs Bes Bpre Keep Run Valid).
  - apply below_app in Bp as [Ba Bb].
    assert (forall next, preserves_log (fun st lt=>exec_mixed_program pred nl cert check wu cu specs code st b next lt Q)) as Kb.
    { intros next st lt v H; apply exec_mixed_program_keeps_log; auto. }
    split.
    + exact (IHa pred nl impl cert check wu cu specs code s w rho n log _ final Interfaces Model Wf Bs Ba Kb Run Valid).
    + intros w1 Actual.
      destruct (@exec_mixed_program_sound a pred nl impl cert check wu cu specs code s w rho n log _ final
        Interfaces Model Wf Bs Ba Kb Run Valid) as [Safe All].
      destruct (All w1 Actual) as [rho1 [n1 [s1 [l1 [f1 [Ag [Le [M1 [W1 [B1 [Run1 [Vl Vf]]]]]]]]]]]].
      apply (@mixed_calls_ready_rebase pred nl specs impl rho rho1 w1 n b Ag Bb).
      exact (IHb pred nl impl cert check wu cu specs code s1 w1 rho1 n1 l1 Q f1
        Interfaces M1 W1 B1 (@below_mono n n1 _ Le Bb) Keep Run1 Vf).
  - apply below_app in Bp as [Bg Bp]; apply below_app in Bp as [Ba Bb].
    set (Kg := fun out : answer=>BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt=>exec_mixed_program pred nl cert check wu cu specs code st a (next_symbol out) lt Q)
      (fun sf lf=>exec_mixed_program pred nl cert check wu cu specs code sf b (next_symbol out) lf Q) (output_log out)) in *.
    assert (kont_keeps_log Kg) as Kkeep.
    { intros out v H; apply branch_keeps_log; auto; intros st lt z Hz; apply exec_mixed_program_keeps_log; auto. }
    destruct (@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      Sound Model Wf Bs Bg ltac:(discriminate) Kkeep Run Valid)
      as [rho1 [guard [fg [Ag [Le [B1 [Bt [M1 [W1 [Eval [Branch Vg]]]]]]]]]]].
    intros v Actual; assert (v=denote rho1 (output_value guard)) as Eq by (eapply cevaluates_deterministic; eauto); subst v.
    unfold Kg in Branch; split.
    + intro Nonzero.
      assert (preserves_log (fun sf lf=>exec_mixed_program pred nl cert check wu cu specs code sf b (next_symbol guard) lf Q)) as Fkeep.
      { intros st lt z Hz; apply exec_mixed_program_keeps_log; auto. }
      destruct (@branch_true_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt=>exec_mixed_program pred nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf=>exec_mixed_program pred nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 Nonzero Fkeep Branch Vg) as [la [Ra [Va Ma]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (truthy (output_value guard)))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply (@mixed_calls_ready_rebase pred nl specs impl rho rho1 w n a Ag Ba).
      exact (IHa pred nl impl cert check wu cu specs code _ w rho1 _ (output_log guard) Q la Interfaces Ma W1 Bound
        (@below_mono n (next_symbol guard) _ Le Ba) Keep Ra Va).
    + intro Zero.
      assert (~prop_meaning (truthy (output_value guard)) rho1) as FalseGuard by (cbn; tauto).
      destruct (@branch_false_sound pred nl rho1 (output_state guard) w check (truthy (output_value guard))
        (fun st lt=>exec_mixed_program pred nl cert check wu cu specs code st a (next_symbol guard) lt Q)
        (fun sf lf=>exec_mixed_program pred nl cert check wu cu specs code sf b (next_symbol guard) lf Q)
        (output_log guard) fg Sound M1 FalseGuard Branch Vg) as [lb [lf [Rb [Vb Mb]]]].
      assert (bounded_state (next_symbol guard) (assume (output_state guard) (sprop_not (truthy (output_value guard))))) as Bound.
      { apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt]. }
      apply (@mixed_calls_ready_rebase pred nl specs impl rho rho1 w n b Ag Bb).
      exact (IHb pred nl impl cert check wu cu specs code _ w rho1 _ lb Q _ Interfaces Mb W1 Bound
        (@below_mono n (next_symbol guard) _ Le Bb) Keep Rb Vb).
Qed.
