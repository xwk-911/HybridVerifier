From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes ResourceRewrite.
Import ListNotations.
Set Implicit Arguments.

(* The loop configuration represents the existing local projection, havoc
   selection and matching plan. It is not part of the concrete C syntax, and
   its required effect/frame properties must be proved separately. *)
Record loop_config := LoopConfig {
  loop_keep_body : resource->bool;
  loop_keep_consume : resource->bool;
  loop_modified : resource->bool;
  loop_select : plan_selector
}.
Definition loop_configuration := nat->state->loop_config.
Inductive structured_statement := SProgram(p:program) | SSequence(a b:structured_statement)
  | SConditional(g:cexpr)(yes no:structured_statement)
  | SLocal(loc x T:nat)(body:structured_statement)
  | SWhile(loc:nat)(invariant:hybrid_contract)(guard:cexpr)(body:structured_statement)
  (* select/upd are executor annotations, not extra surface C syntax. They
     may be instantiated from one global matcher/updater. No correctness of
     their choices is assumed; generated VCs justify the resulting state. *)
  | SRewrite(loc:nat)(lhs rhs:qformula)(select:plan_selector)(upd:rewrite_updater).
Fixpoint structured_vars specs p := match p with
  | SProgram p=>hybrid_program_vars specs p
  | SSequence a b=>structured_vars specs a++structured_vars specs b
  | SConditional g a b=>cexpr_vars g++structured_vars specs a++structured_vars specs b
  | SLocal _ _ _ body=>structured_vars specs body
  | SWhile _ inv g body=>hybrid_vars inv++cexpr_vars g++structured_vars specs body
  | SRewrite _ lhs rhs _ _=>qformula_vars lhs++qformula_vars rhs end.
Fixpoint exec_structured pred nl cert check wu cu du lu specs code (config:loop_configuration) s p n log (Q:nat->continuation) := match p with
  | SProgram p=>exec_hybrid_program pred nl cert check wu cu specs code s p n log Q
  | SSequence a b=>exec_structured pred nl cert check wu cu du lu specs code config s a n log
      (fun next out ll=>exec_structured pred nl cert check wu cu du lu specs code config out b next ll Q)
  | SConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))
  | SLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_structured pred nl cert check wu cu du lu specs code config entered body next ll
        (fun last out logs=>scope_leave_cps pred check lu code out(capture_scope loc s T n)logs(Q last)))
  | SWhile loc inv g body=>let cfg:=config loc s in
      exec_loop_with pred nl cert check(loop_keep_body cfg)(loop_keep_consume cfg)(loop_modified cfg)(loop_select cfg)loc
        (fun st next ll K=>exec_structured pred nl cert check wu cu du lu specs code config st body next ll K)s inv g n log Q
  | SRewrite loc lhs rhs select upd=>exec_rewrite pred nl cert check upd code loc s lhs rhs(select s[]n)n log Q end.
Inductive structured_runs (impl:function_semantics)(rho:valuation) : world->structured_statement->world->Prop :=
  | SR_program w p after : program_runs impl rho w p after ->structured_runs impl rho w(SProgram p)after
  | SR_sequence w middle after a b : structured_runs impl rho w a middle ->structured_runs impl rho middle b after ->
      structured_runs impl rho w(SSequence a b)after
  | SR_true w after g a b v : cevaluates rho w g v ->v<>0 ->structured_runs impl rho w a after ->
      structured_runs impl rho w(SConditional g a b)after
  | SR_false w after g a b : cevaluates rho w g 0 ->structured_runs impl rho w b after ->
      structured_runs impl rho w(SConditional g a b)after
  | SR_local w entered middle after loc x T body address : concrete_declare w x T address entered ->
      structured_runs impl rho entered body middle ->concrete_leave middle address T(wenv w)after ->
      structured_runs impl rho w(SLocal loc x T body)after
  | SR_while_false w loc inv g body : cevaluates rho w g 0 ->structured_runs impl rho w(SWhile loc inv g body)w
  | SR_while_true w middle after loc inv g body v : cevaluates rho w g v ->v<>0 ->
      structured_runs impl rho w body middle ->structured_runs impl rho middle(SWhile loc inv g body)after ->
      structured_runs impl rho w(SWhile loc inv g body)after
  | SR_rewrite w loc lhs rhs select upd : structured_runs impl rho w(SRewrite loc lhs rhs select upd)w.
Fixpoint structured_safe impl rho w p : Prop := match p with
  | SProgram p=>program_safe impl rho w p
  | SSequence a b=>structured_safe impl rho w a /\forall middle,structured_runs impl rho w a middle ->structured_safe impl rho middle b
  | SConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->structured_safe impl rho w a) /\(v=0 ->structured_safe impl rho w b)
  | SLocal loc x T body=>(exists address entered,concrete_declare w x T address entered) /\
      forall address entered,concrete_declare w x T address entered ->structured_safe impl rho entered body /\
        forall middle,structured_runs impl rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after
  | SWhile _ _ g body=>forall count reached,
      body_prefix(fun rho w after=>structured_runs impl rho w body after)rho g w count reached ->
      (exists v,cevaluates rho reached g v) /\forall v,cevaluates rho reached g v ->v<>0 ->structured_safe impl rho reached body
  | SRewrite _ _ _ _ _=>True end.
Definition structured_result pred nl impl rho w n p Q := structured_safe impl rho w p /\
  forall after,structured_runs impl rho w p after ->program_post pred nl rho n after Q.
Theorem structured_finite impl rho w p after : functions_preserve_finiteness impl ->structured_runs impl rho w p after ->
  finite_world w ->finite_world after.
Proof.
  intros Calls Run; induction Run; intro Fin; eauto using program_preserves_finiteness.
  inversion H0; subst; apply leave_keeps_finiteness,IHRun; inversion H; subst; apply declaration_keeps_finiteness,Fin.
Qed.
Theorem structured_environment impl rho w p after : calls_preserve_environment impl ->structured_runs impl rho w p after ->
  wenv after=wenv w.
Proof.
  intros Calls Run; induction Run; try congruence.
  - eapply body_preserves_environment; eassumption.
  - inversion H0; reflexivity.
Qed.
Lemma structured_runs_agree specs impl rho rho' w p after : structured_runs impl rho w p after ->
  agree_on(structured_vars specs p)rho rho' ->structured_runs impl rho' w p after.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor; eapply hybrid_runs_agree; eauto.
  - econstructor; [apply IHRun1|apply IHRun2]; intros z Member; apply Agree,in_or_app; auto.
  - eapply SR_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply SR_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - econstructor; eauto.
  - constructor; eapply cevaluates_agree; [|exact H]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply SR_while_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun1|apply IHRun2];
      intros z Member; apply Agree; cbn in Member; repeat rewrite in_app_iff in *; tauto.
  - constructor.
Qed.
Lemma body_prefix_agree runs rho rho' guard initial count after :
  (forall before after,runs rho before after ->runs rho' before after) ->agree_on(cexpr_vars guard)rho rho' ->
  body_prefix runs rho guard initial count after ->body_prefix runs rho' guard initial count after.
Proof.
  intros RunAgree GuardAgree Prefix; induction Prefix; [constructor|].
  eapply BP_step; [exact IHPrefix|eapply cevaluates_agree; eassumption|exact H0|apply RunAgree,H1].
Qed.
Lemma structured_safe_agree p : forall specs impl rho rho' w,
  agree_on(structured_vars specs p)rho rho' ->structured_safe impl rho w p ->structured_safe impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros specs impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply hybrid_safe_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa specs impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb specs impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@structured_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa specs impl rho rho' w)|apply(IHb specs impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@structured_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
  - intros count reached Prefix.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(structured_vars specs body)rho rho')as Ab by(intros z Member; apply Agree; repeat rewrite in_app_iff; auto).
    assert(body_prefix(fun r w after=>structured_runs impl r w body after)rho g w count reached)as P0.
    { eapply body_prefix_agree; [|intros z Member; symmetry; apply Ag,Member|exact Prefix].
      intros before after Run; eapply(@structured_runs_agree specs impl rho' rho); [exact Run|intros z Member; symmetry; apply Ab,Member]. }
    destruct(Safe count reached P0)as[[v Eval]Enabled]; split.
    + exists v; eapply cevaluates_agree; eassumption.
    + intros u Eval1 NZ; apply(IH specs impl rho rho' reached Ab),Enabled with(v:=u); [|exact NZ].
      eapply cevaluates_agree; [intros z Member; symmetry; apply Ag,Member|exact Eval1].
  - exact I.
Qed.
Lemma structured_result_rebase specs pred nl impl rho rho' w n next p Q :
  agrees_below n rho rho' ->n<=next ->below n(structured_vars specs p) ->
  structured_result pred nl impl rho' w next p Q ->structured_result pred nl impl rho w n p Q.
Proof.
  intros Agree Le Bound[Safe All]; split.
  - eapply(@structured_safe_agree p specs impl rho' rho); [intros z Member; apply Agree,Bound,Member|exact Safe].
  - intros after Run; apply(@program_post_weaken pred nl rho rho' n next after Q Agree Le),All.
    eapply(@structured_runs_agree specs impl rho rho'); [exact Run|exact(bounded_agreement Bound Agree)].
Qed.
Theorem exec_structured_keeps_log p : forall pred nl cert check wu cu du lu specs code config s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(exec_structured pred nl cert check wu cu du lu specs code config s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl cert check wu cu du lu specs code config s n log Q Keep v Member; cbn.
  - eapply exec_hybrid_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
  - apply loop_with_keeps_log; [intros st next ll K KK vc H; apply IH; assumption|exact Keep|exact Member].
  - apply exec_rewrite_keeps_log; assumption.
Qed.

Lemma body_prefix_prepend runs rho guard initial middle after count value :
  cevaluates rho initial guard value ->value<>0 ->runs rho initial middle ->body_prefix runs rho guard middle count after ->
  body_prefix runs rho guard initial(S count)after.
Proof.
  intros Guard NZ Run Prefix; induction Prefix.
  - eapply BP_step; [constructor|exact Guard|exact NZ|exact Run].
  - eapply BP_step; eassumption.
Qed.
Theorem while_runs_has_prefix impl rho initial loc inv guard body after :
  structured_runs impl rho initial(SWhile loc inv guard body)after ->
  exists count,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count after /\cevaluates rho after guard 0.
Proof.
  intro Run; remember(SWhile loc inv guard body)as p eqn:Eq; induction Run; inversion Eq; subst.
  - exists 0; split; [constructor|exact H].
  - destruct(IHRun2 eq_refl)as[count[Prefix FalseGuard]]. exists(S count); split; [|exact FalseGuard].
    eapply body_prefix_prepend; eassumption.
Qed.
Lemma while_runs_prepend impl rho initial middle after loc inv guard body value :
  cevaluates rho initial guard value ->value<>0 ->structured_runs impl rho initial body middle ->
  structured_runs impl rho middle(SWhile loc inv guard body)after ->structured_runs impl rho initial(SWhile loc inv guard body)after.
Proof. intros; eapply SR_while_true; eassumption. Qed.
Lemma prefix_then_loop impl rho initial loc inv guard body count reached :
  body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count reached ->
  forall after,structured_runs impl rho reached(SWhile loc inv guard body)after ->
    structured_runs impl rho initial(SWhile loc inv guard body)after.
Proof.
  intro Prefix; induction Prefix; intros last Tail; [exact Tail|].
  apply IHPrefix; eapply SR_while_true; eassumption.
Qed.
Theorem prefix_exit_is_while_run impl rho initial loc inv guard body count after :
  body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count after ->cevaluates rho after guard 0 ->
  structured_runs impl rho initial(SWhile loc inv guard body)after.
Proof. intros Prefix Exit; eapply prefix_then_loop; [exact Prefix|constructor; exact Exit]. Qed.
Theorem while_runs_iff_prefix impl rho initial loc inv guard body after :
  structured_runs impl rho initial(SWhile loc inv guard body)after <->
  exists count,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count after /\cevaluates rho after guard 0.
Proof. split; [apply while_runs_has_prefix|intros[count[Prefix Exit]]; eapply prefix_exit_is_while_run; eassumption]. Qed.

Fixpoint lift_lexical p := match p with
  | LProgram p=>SProgram p | LSequence a b=>SSequence(lift_lexical a)(lift_lexical b)
  | LConditional g a b=>SConditional g(lift_lexical a)(lift_lexical b)
  | LLocal loc x T body=>SLocal loc x T(lift_lexical body) end.
Lemma lifted_vars specs p : structured_vars specs(lift_lexical p)=lexical_vars specs p.
Proof. induction p; cbn; congruence. Qed.
Lemma lifted_run impl rho before p after : lexical_runs impl rho before p after ->
  structured_runs impl rho before(lift_lexical p)after.
Proof. intro Run; induction Run; cbn; [constructor|eapply SR_sequence|eapply SR_true|eapply SR_false|eapply SR_local]; eassumption. Qed.
