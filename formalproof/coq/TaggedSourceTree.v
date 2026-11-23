From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite StructuredProgram MixedAssertions MixedProgram MixedLoopRules.
From HybridQCP Require Import PartitionedSourceProgram TaggedSourceLoopOutcome ReadSourceAssertions.
From HybridQCP Require Import RecursiveReadPredicates ReadPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
Record tagged_loop_options := TaggedLoopOptions {
 tagged_keep_body : resource->bool;
 tagged_keep_consume : resource->bool;
 tagged_modified : resource->bool;
 tagged_private : resource->bool
}.
Definition tagged_loop_configuration :=nat->state->tagged_loop_options.
Section TaggedTree.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Inductive tagged_statement := TProgram(p:program) | TSequence(a b:tagged_statement)
  | TConditional(g:cexpr)(yes no:tagged_statement)
  | TLocal(loc x T:nat)(body:tagged_statement)
  | TWhile(loc:nat)(invariant:read_formula)(guard:cexpr)(body:tagged_statement)
  (* select/upd are executor annotations, not extra surface C syntax. They
     may be instantiated from one global matcher/updater. No correctness of
     their choices is assumed; generated VCs justify the resulting state. *)
  | TRewrite(loc:nat)(lhs rhs:qformula)(select:plan_selector)(upd:rewrite_updater).
Fixpoint tagged_tree_vars specs p := match p with
  | TProgram p=>partitioned_program_vars specs p
  | TSequence a b=>tagged_tree_vars specs a++tagged_tree_vars specs b
  | TConditional g a b=>cexpr_vars g++tagged_tree_vars specs a++tagged_tree_vars specs b
  | TLocal _ _ _ body=>tagged_tree_vars specs body
  | TWhile _ inv g body=>read_formula_vars inv++cexpr_vars g++tagged_tree_vars specs body
  | TRewrite _ lhs rhs _ _=>qformula_vars lhs++qformula_vars rhs end.
Fixpoint exec_tagged_tree nl cert check wu cu du lu specs code (config:tagged_loop_configuration) s p n log (Q:nat->continuation) := match p with
  | TProgram p=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q
  | TSequence a b=>exec_tagged_tree nl cert check wu cu du lu specs code config s a n log
      (fun next out ll=>exec_tagged_tree nl cert check wu cu du lu specs code config out b next ll Q)
  | TConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_tagged_tree nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_tagged_tree nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))
  | TLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_tagged_tree nl cert check wu cu du lu specs code config entered body next ll
        (fun last out logs=>scope_leave_cps (recursive_read_predicates canonical table nl) check lu code out(capture_scope loc s T n)logs(Q last)))
  | TWhile loc inv g body=>let cfg:=config loc s in
      exec_tagged_loop_with fuel canonical check table nl cert(tagged_keep_body cfg)(tagged_keep_consume cfg)(tagged_modified cfg)(tagged_private cfg)loc
        (fun st next ll K=>exec_tagged_tree nl cert check wu cu du lu specs code config st body next ll K)s inv g n log Q
  | TRewrite loc lhs rhs select upd=>exec_rewrite (recursive_read_predicates canonical table nl) nl cert check upd code loc s lhs rhs(select s[]n)n log Q end.
Inductive tagged_tree_runs (impl:function_semantics)(rho:valuation) : world->tagged_statement->world->Prop :=
  | TR_program w p after : program_runs impl rho w p after ->tagged_tree_runs impl rho w(TProgram p)after
  | TR_sequence w middle after a b : tagged_tree_runs impl rho w a middle ->tagged_tree_runs impl rho middle b after ->
      tagged_tree_runs impl rho w(TSequence a b)after
  | TR_true w after g a b v : cevaluates rho w g v ->v<>0 ->tagged_tree_runs impl rho w a after ->
      tagged_tree_runs impl rho w(TConditional g a b)after
  | TR_false w after g a b : cevaluates rho w g 0 ->tagged_tree_runs impl rho w b after ->
      tagged_tree_runs impl rho w(TConditional g a b)after
  | TR_local w entered middle after loc x T body address : concrete_declare w x T address entered ->
      tagged_tree_runs impl rho entered body middle ->concrete_leave middle address T(wenv w)after ->
      tagged_tree_runs impl rho w(TLocal loc x T body)after
  | TR_while_false w loc inv g body : cevaluates rho w g 0 ->tagged_tree_runs impl rho w(TWhile loc inv g body)w
  | TR_while_true w middle after loc inv g body v : cevaluates rho w g v ->v<>0 ->
      tagged_tree_runs impl rho w body middle ->tagged_tree_runs impl rho middle(TWhile loc inv g body)after ->
      tagged_tree_runs impl rho w(TWhile loc inv g body)after
  | TR_rewrite w loc lhs rhs select upd : tagged_tree_runs impl rho w(TRewrite loc lhs rhs select upd)w.
Fixpoint tagged_tree_safe impl rho w p : Prop := match p with
  | TProgram p=>program_safe impl rho w p
  | TSequence a b=>tagged_tree_safe impl rho w a /\forall middle,tagged_tree_runs impl rho w a middle ->tagged_tree_safe impl rho middle b
  | TConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->tagged_tree_safe impl rho w a) /\(v=0 ->tagged_tree_safe impl rho w b)
  | TLocal loc x T body=>(exists address entered,concrete_declare w x T address entered) /\
      forall address entered,concrete_declare w x T address entered ->tagged_tree_safe impl rho entered body /\
        forall middle,tagged_tree_runs impl rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after
  | TWhile _ _ g body=>forall count reached,
      body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho g w count reached ->
      (exists v,cevaluates rho reached g v) /\forall v,cevaluates rho reached g v ->v<>0 ->tagged_tree_safe impl rho reached body
  | TRewrite _ _ _ _ _=>True end.
Definition tagged_tree_result pred nl impl rho w n p Q := tagged_tree_safe impl rho w p /\
  forall after,tagged_tree_runs impl rho w p after ->program_post pred nl rho n after Q.
Theorem tagged_tree_finite impl rho w p after : functions_preserve_finiteness impl ->tagged_tree_runs impl rho w p after ->
  finite_world w ->finite_world after.
Proof.
  intros Calls Run; induction Run; intro Fin; eauto using program_preserves_finiteness.
  inversion H0; subst; apply leave_keeps_finiteness,IHRun; inversion H; subst; apply declaration_keeps_finiteness,Fin.
Qed.
Theorem tagged_tree_environment impl rho w p after : calls_preserve_environment impl ->tagged_tree_runs impl rho w p after ->
  wenv after=wenv w.
Proof.
  intros Calls Run; induction Run; try congruence.
  - eapply body_preserves_environment; eassumption.
  - inversion H0; reflexivity.
Qed.
Lemma tagged_tree_runs_agree specs impl rho rho' w p after : tagged_tree_runs impl rho w p after ->
  agree_on(tagged_tree_vars specs p)rho rho' ->tagged_tree_runs impl rho' w p after.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor; eapply partitioned_runs_agree; eauto.
  - econstructor; [apply IHRun1|apply IHRun2]; intros z Member; apply Agree,in_or_app; auto.
  - eapply TR_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply TR_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - econstructor; eauto.
  - constructor; eapply cevaluates_agree; [|exact H]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply TR_while_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun1|apply IHRun2];
      intros z Member; apply Agree; cbn in Member; repeat rewrite in_app_iff in *; tauto.
  - constructor.
Qed.
Lemma tagged_tree_safe_agree p : forall specs impl rho rho' w,
  agree_on(tagged_tree_vars specs p)rho rho' ->tagged_tree_safe impl rho w p ->tagged_tree_safe impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros specs impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply partitioned_safe_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa specs impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb specs impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa specs impl rho rho' w)|apply(IHb specs impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
  - intros count reached Prefix.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(tagged_tree_vars specs body)rho rho')as Ab by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(body_prefix(fun r w after=>tagged_tree_runs impl r w body after)rho g w count reached)as P0.
    { eapply body_prefix_agree; [|intros z Member; symmetry; apply Ag,Member|exact Prefix].
      intros before after Run; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|intros z Member; symmetry; apply Ab,Member]. }
    destruct(Safe count reached P0)as[[v Eval]Enabled]; split.
    + exists v; eapply cevaluates_agree; eassumption.
    + intros u Eval1 NZ; apply(IH specs impl rho rho' reached Ab),Enabled with(v:=u); [|exact NZ].
      eapply cevaluates_agree; [intros z Member; symmetry; apply Ag,Member|exact Eval1].
  - exact I.
Qed.
Lemma tagged_tree_result_rebase specs pred nl impl rho rho' w n next p Q :
  agrees_below n rho rho' ->n<=next ->below n(tagged_tree_vars specs p) ->
  tagged_tree_result pred nl impl rho' w next p Q ->tagged_tree_result pred nl impl rho w n p Q.
Proof.
  intros Agree Le Bound[Safe All]; split.
  - eapply(@tagged_tree_safe_agree p specs impl rho' rho); [intros z Member; apply Agree,Bound,Member|exact Safe].
  - intros after Run; apply(@program_post_weaken pred nl rho rho' n next after Q Agree Le),All.
    eapply(@tagged_tree_runs_agree specs impl rho rho'); [exact Run|exact(bounded_agreement Bound Agree)].
Qed.
Theorem exec_tagged_tree_keeps_log p : forall nl cert check wu cu du lu specs code config s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(exec_tagged_tree nl cert check wu cu du lu specs code config s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros nl cert check wu cu du lu specs code config s n log Q Keep v Member; cbn.
  - eapply exec_partitioned_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
  - apply exec_tagged_loop_with_keeps; [intros st next ll K KK vc H; apply IH; assumption|exact Keep|exact Member].
  - apply exec_rewrite_keeps_log; assumption.
Qed.

Theorem tagged_while_runs_has_prefix impl rho initial loc inv guard body after :
  tagged_tree_runs impl rho initial(TWhile loc inv guard body)after ->
  exists count,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after /\cevaluates rho after guard 0.
Proof.
  intro Run; remember(TWhile loc inv guard body)as p eqn:Eq; induction Run; inversion Eq; subst.
  - exists 0; split; [constructor|exact H].
  - destruct(IHRun2 eq_refl)as[count[Prefix FalseGuard]]. exists(S count); split; [|exact FalseGuard].
    eapply body_prefix_prepend; eassumption.
Qed.
Lemma tagged_while_runs_prepend impl rho initial middle after loc inv guard body value :
  cevaluates rho initial guard value ->value<>0 ->tagged_tree_runs impl rho initial body middle ->
  tagged_tree_runs impl rho middle(TWhile loc inv guard body)after ->tagged_tree_runs impl rho initial(TWhile loc inv guard body)after.
Proof. intros; eapply TR_while_true; eassumption. Qed.
Lemma tagged_prefix_then_loop impl rho initial loc inv guard body count reached :
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count reached ->
  forall after,tagged_tree_runs impl rho reached(TWhile loc inv guard body)after ->
    tagged_tree_runs impl rho initial(TWhile loc inv guard body)after.
Proof.
  intro Prefix; induction Prefix; intros last Tail; [exact Tail|].
  apply IHPrefix; eapply TR_while_true; eassumption.
Qed.
Theorem tagged_prefix_exit_is_while_run impl rho initial loc inv guard body count after :
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after ->cevaluates rho after guard 0 ->
  tagged_tree_runs impl rho initial(TWhile loc inv guard body)after.
Proof. intros Prefix Exit; eapply tagged_prefix_then_loop; [exact Prefix|constructor; exact Exit]. Qed.
Theorem tagged_while_runs_iff_prefix impl rho initial loc inv guard body after :
  tagged_tree_runs impl rho initial(TWhile loc inv guard body)after <->
  exists count,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after /\cevaluates rho after guard 0.
Proof. split; [apply tagged_while_runs_has_prefix|intros[count[Prefix Exit]]; eapply tagged_prefix_exit_is_while_run; eassumption]. Qed.


End TaggedTree.
