From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite StructuredProgram MixedAssertions MixedProgram MixedLoopRules.
Import ListNotations.
Set Implicit Arguments.

Inductive mixed_statement := MProgram(p:program) | MSequence(a b:mixed_statement)
  | MConditional(g:cexpr)(yes no:mixed_statement)
  | MLocal(loc x T:nat)(body:mixed_statement)
  | MWhile(loc:nat)(invariant:hformula)(guard:cexpr)(body:mixed_statement)
  (* select/upd are executor annotations, not extra surface C syntax. They
     may be instantiated from one global matcher/updater. No correctness of
     their choices is assumed; generated VCs justify the resulting state. *)
  | MRewrite(loc:nat)(lhs rhs:qformula)(select:plan_selector)(upd:rewrite_updater).
Fixpoint mixed_tree_vars specs p := match p with
  | MProgram p=>mixed_program_vars specs p
  | MSequence a b=>mixed_tree_vars specs a++mixed_tree_vars specs b
  | MConditional g a b=>cexpr_vars g++mixed_tree_vars specs a++mixed_tree_vars specs b
  | MLocal _ _ _ body=>mixed_tree_vars specs body
  | MWhile _ inv g body=>hformula_vars inv++cexpr_vars g++mixed_tree_vars specs body
  | MRewrite _ lhs rhs _ _=>qformula_vars lhs++qformula_vars rhs end.
Fixpoint exec_mixed_tree pred nl cert check wu cu du lu specs code (config:loop_configuration) s p n log (Q:nat->continuation) := match p with
  | MProgram p=>exec_mixed_program pred nl cert check wu cu specs code s p n log Q
  | MSequence a b=>exec_mixed_tree pred nl cert check wu cu du lu specs code config s a n log
      (fun next out ll=>exec_mixed_tree pred nl cert check wu cu du lu specs code config out b next ll Q)
  | MConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))
  | MLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_mixed_tree pred nl cert check wu cu du lu specs code config entered body next ll
        (fun last out logs=>scope_leave_cps pred check lu code out(capture_scope loc s T n)logs(Q last)))
  | MWhile loc inv g body=>let cfg:=config loc s in
      mixed_exec_loop_with pred nl cert check(loop_keep_body cfg)(loop_keep_consume cfg)(loop_modified cfg)(loop_select cfg)loc
        (fun st next ll K=>exec_mixed_tree pred nl cert check wu cu du lu specs code config st body next ll K)s inv g n log Q
  | MRewrite loc lhs rhs select upd=>exec_rewrite pred nl cert check upd code loc s lhs rhs(select s[]n)n log Q end.
Inductive mixed_tree_runs (impl:function_semantics)(rho:valuation) : world->mixed_statement->world->Prop :=
  | MR_program w p after : program_runs impl rho w p after ->mixed_tree_runs impl rho w(MProgram p)after
  | MR_sequence w middle after a b : mixed_tree_runs impl rho w a middle ->mixed_tree_runs impl rho middle b after ->
      mixed_tree_runs impl rho w(MSequence a b)after
  | MR_true w after g a b v : cevaluates rho w g v ->v<>0 ->mixed_tree_runs impl rho w a after ->
      mixed_tree_runs impl rho w(MConditional g a b)after
  | MR_false w after g a b : cevaluates rho w g 0 ->mixed_tree_runs impl rho w b after ->
      mixed_tree_runs impl rho w(MConditional g a b)after
  | MR_local w entered middle after loc x T body address : concrete_declare w x T address entered ->
      mixed_tree_runs impl rho entered body middle ->concrete_leave middle address T(wenv w)after ->
      mixed_tree_runs impl rho w(MLocal loc x T body)after
  | MR_while_false w loc inv g body : cevaluates rho w g 0 ->mixed_tree_runs impl rho w(MWhile loc inv g body)w
  | MR_while_true w middle after loc inv g body v : cevaluates rho w g v ->v<>0 ->
      mixed_tree_runs impl rho w body middle ->mixed_tree_runs impl rho middle(MWhile loc inv g body)after ->
      mixed_tree_runs impl rho w(MWhile loc inv g body)after
  | MR_rewrite w loc lhs rhs select upd : mixed_tree_runs impl rho w(MRewrite loc lhs rhs select upd)w.
Fixpoint mixed_tree_safe impl rho w p : Prop := match p with
  | MProgram p=>program_safe impl rho w p
  | MSequence a b=>mixed_tree_safe impl rho w a /\forall middle,mixed_tree_runs impl rho w a middle ->mixed_tree_safe impl rho middle b
  | MConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->mixed_tree_safe impl rho w a) /\(v=0 ->mixed_tree_safe impl rho w b)
  | MLocal loc x T body=>(exists address entered,concrete_declare w x T address entered) /\
      forall address entered,concrete_declare w x T address entered ->mixed_tree_safe impl rho entered body /\
        forall middle,mixed_tree_runs impl rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after
  | MWhile _ _ g body=>forall count reached,
      body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho g w count reached ->
      (exists v,cevaluates rho reached g v) /\forall v,cevaluates rho reached g v ->v<>0 ->mixed_tree_safe impl rho reached body
  | MRewrite _ _ _ _ _=>True end.
Definition mixed_tree_result pred nl impl rho w n p Q := mixed_tree_safe impl rho w p /\
  forall after,mixed_tree_runs impl rho w p after ->program_post pred nl rho n after Q.
Theorem mixed_tree_finite impl rho w p after : functions_preserve_finiteness impl ->mixed_tree_runs impl rho w p after ->
  finite_world w ->finite_world after.
Proof.
  intros Calls Run; induction Run; intro Fin; eauto using program_preserves_finiteness.
  inversion H0; subst; apply leave_keeps_finiteness,IHRun; inversion H; subst; apply declaration_keeps_finiteness,Fin.
Qed.
Theorem mixed_tree_environment impl rho w p after : calls_preserve_environment impl ->mixed_tree_runs impl rho w p after ->
  wenv after=wenv w.
Proof.
  intros Calls Run; induction Run; try congruence.
  - eapply body_preserves_environment; eassumption.
  - inversion H0; reflexivity.
Qed.
Lemma mixed_tree_runs_agree specs impl rho rho' w p after : mixed_tree_runs impl rho w p after ->
  agree_on(mixed_tree_vars specs p)rho rho' ->mixed_tree_runs impl rho' w p after.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor; eapply mixed_runs_agree; eauto.
  - econstructor; [apply IHRun1|apply IHRun2]; intros z Member; apply Agree,in_or_app; auto.
  - eapply MR_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply MR_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - econstructor; eauto.
  - constructor; eapply cevaluates_agree; [|exact H]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply MR_while_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun1|apply IHRun2];
      intros z Member; apply Agree; cbn in Member; repeat rewrite in_app_iff in *; tauto.
  - constructor.
Qed.
Lemma mixed_tree_safe_agree p : forall specs impl rho rho' w,
  agree_on(mixed_tree_vars specs p)rho rho' ->mixed_tree_safe impl rho w p ->mixed_tree_safe impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros specs impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply mixed_safe_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa specs impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb specs impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@mixed_tree_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa specs impl rho rho' w)|apply(IHb specs impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@mixed_tree_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
  - intros count reached Prefix.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(mixed_tree_vars specs body)rho rho')as Ab by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(body_prefix(fun r w after=>mixed_tree_runs impl r w body after)rho g w count reached)as P0.
    { eapply body_prefix_agree; [|intros z Member; symmetry; apply Ag,Member|exact Prefix].
      intros before after Run; eapply(@mixed_tree_runs_agree specs impl rho' rho); [exact Run|intros z Member; symmetry; apply Ab,Member]. }
    destruct(Safe count reached P0)as[[v Eval]Enabled]; split.
    + exists v; eapply cevaluates_agree; eassumption.
    + intros u Eval1 NZ; apply(IH specs impl rho rho' reached Ab),Enabled with(v:=u); [|exact NZ].
      eapply cevaluates_agree; [intros z Member; symmetry; apply Ag,Member|exact Eval1].
  - exact I.
Qed.
Lemma mixed_tree_result_rebase specs pred nl impl rho rho' w n next p Q :
  agrees_below n rho rho' ->n<=next ->below n(mixed_tree_vars specs p) ->
  mixed_tree_result pred nl impl rho' w next p Q ->mixed_tree_result pred nl impl rho w n p Q.
Proof.
  intros Agree Le Bound[Safe All]; split.
  - eapply(@mixed_tree_safe_agree p specs impl rho' rho); [intros z Member; apply Agree,Bound,Member|exact Safe].
  - intros after Run; apply(@program_post_weaken pred nl rho rho' n next after Q Agree Le),All.
    eapply(@mixed_tree_runs_agree specs impl rho rho'); [exact Run|exact(bounded_agreement Bound Agree)].
Qed.
Theorem exec_mixed_tree_keeps_log p : forall pred nl cert check wu cu du lu specs code config s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(exec_mixed_tree pred nl cert check wu cu du lu specs code config s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl cert check wu cu du lu specs code config s n log Q Keep v Member; cbn.
  - eapply exec_mixed_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
  - apply mixed_loop_with_keeps_log; [intros st next ll K KK vc H; apply IH; assumption|exact Keep|exact Member].
  - apply exec_rewrite_keeps_log; assumption.
Qed.

Theorem mixed_while_runs_has_prefix impl rho initial loc inv guard body after :
  mixed_tree_runs impl rho initial(MWhile loc inv guard body)after ->
  exists count,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count after /\cevaluates rho after guard 0.
Proof.
  intro Run; remember(MWhile loc inv guard body)as p eqn:Eq; induction Run; inversion Eq; subst.
  - exists 0; split; [constructor|exact H].
  - destruct(IHRun2 eq_refl)as[count[Prefix FalseGuard]]. exists(S count); split; [|exact FalseGuard].
    eapply body_prefix_prepend; eassumption.
Qed.
Lemma mixed_while_runs_prepend impl rho initial middle after loc inv guard body value :
  cevaluates rho initial guard value ->value<>0 ->mixed_tree_runs impl rho initial body middle ->
  mixed_tree_runs impl rho middle(MWhile loc inv guard body)after ->mixed_tree_runs impl rho initial(MWhile loc inv guard body)after.
Proof. intros; eapply MR_while_true; eassumption. Qed.
Lemma mixed_prefix_then_loop impl rho initial loc inv guard body count reached :
  body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached ->
  forall after,mixed_tree_runs impl rho reached(MWhile loc inv guard body)after ->
    mixed_tree_runs impl rho initial(MWhile loc inv guard body)after.
Proof.
  intro Prefix; induction Prefix; intros last Tail; [exact Tail|].
  apply IHPrefix; eapply MR_while_true; eassumption.
Qed.
Theorem mixed_prefix_exit_is_while_run impl rho initial loc inv guard body count after :
  body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count after ->cevaluates rho after guard 0 ->
  mixed_tree_runs impl rho initial(MWhile loc inv guard body)after.
Proof. intros Prefix Exit; eapply mixed_prefix_then_loop; [exact Prefix|constructor; exact Exit]. Qed.
Theorem mixed_while_runs_iff_prefix impl rho initial loc inv guard body after :
  mixed_tree_runs impl rho initial(MWhile loc inv guard body)after <->
  exists count,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count after /\cevaluates rho after guard 0.
Proof. split; [apply mixed_while_runs_has_prefix|intros[count[Prefix Exit]]; eapply mixed_prefix_exit_is_while_run; eassumption]. Qed.

