From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution.
Import ListNotations.
Set Implicit Arguments.

(* A lexical declaration binds its name through its continuation body.
   Thus { s; T x; rest } is Seq(s,Local(x,T,rest)); initialized declarations
   use Local(x,T,Seq(x=e,rest)). Existing calls/assignments use their source CPS. *)
Inductive lexical_statement := LProgram(p:program) | LSequence(a b:lexical_statement)
  | LConditional(g:cexpr)(yes no:lexical_statement) | LLocal(loc x T:nat)(body:lexical_statement).
Fixpoint lexical_vars specs p := match p with
  | LProgram p=>hybrid_program_vars specs p
  | LSequence a b=>lexical_vars specs a++lexical_vars specs b
  | LConditional g a b=>cexpr_vars g++lexical_vars specs a++lexical_vars specs b
  | LLocal _ _ _ body=>lexical_vars specs body end.
Fixpoint exec_lexical pred nl cert check wu cu du lu specs code s p n log (Q:nat->continuation) := match p with
  | LProgram p=>exec_hybrid_program pred nl cert check wu cu specs code s p n log Q
  | LSequence a b=>exec_lexical pred nl cert check wu cu du lu specs code s a n log
      (fun next out ll=>exec_lexical pred nl cert check wu cu du lu specs code out b next ll Q)
  | LConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st a(next_symbol out)ll Q)
      (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st b(next_symbol out)ll Q)(output_log out))
  | LLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_lexical pred nl cert check wu cu du lu specs code entered body next ll
        (fun last out logs=>scope_leave_cps pred check lu code out(capture_scope loc s T n)logs(Q last))) end.
Inductive lexical_runs (impl:function_semantics)(rho:valuation) : world->lexical_statement->world->Prop :=
  | LR_program w p after : program_runs impl rho w p after ->lexical_runs impl rho w(LProgram p)after
  | LR_sequence w middle after a b : lexical_runs impl rho w a middle ->lexical_runs impl rho middle b after ->
      lexical_runs impl rho w(LSequence a b)after
  | LR_true w after g a b v : cevaluates rho w g v ->v<>0 ->lexical_runs impl rho w a after ->
      lexical_runs impl rho w(LConditional g a b)after
  | LR_false w after g a b : cevaluates rho w g 0 ->lexical_runs impl rho w b after ->
      lexical_runs impl rho w(LConditional g a b)after
  | LR_local w entered middle after loc x T body address : concrete_declare w x T address entered ->
      lexical_runs impl rho entered body middle ->concrete_leave middle address T(wenv w)after ->
      lexical_runs impl rho w(LLocal loc x T body)after.
Fixpoint lexical_safe impl rho w p : Prop := match p with
  | LProgram p=>program_safe impl rho w p
  | LSequence a b=>lexical_safe impl rho w a /\forall middle,lexical_runs impl rho w a middle ->lexical_safe impl rho middle b
  | LConditional g a b=>exists v,cevaluates rho w g v /\(v<>0 ->lexical_safe impl rho w a) /\(v=0 ->lexical_safe impl rho w b)
  | LLocal loc x T body=>(exists address entered,concrete_declare w x T address entered) /\
      forall address entered,concrete_declare w x T address entered ->lexical_safe impl rho entered body /\
        forall middle,lexical_runs impl rho entered body middle ->exists after,concrete_leave middle address T(wenv w)after end.
Definition lexical_result pred nl impl rho w n p Q := lexical_safe impl rho w p /\
  forall after,lexical_runs impl rho w p after ->program_post pred nl rho n after Q.
Theorem lexical_finite impl rho w p after : functions_preserve_finiteness impl ->lexical_runs impl rho w p after ->
  finite_world w ->finite_world after.
Proof.
  intros Calls Run; induction Run; intro Fin; eauto using program_preserves_finiteness.
  inversion H0; subst; apply leave_keeps_finiteness,IHRun; inversion H; subst; apply declaration_keeps_finiteness,Fin.
Qed.
Lemma lexical_runs_agree specs impl rho rho' w p after : lexical_runs impl rho w p after ->
  agree_on(lexical_vars specs p)rho rho' ->lexical_runs impl rho' w p after.
Proof.
  intro Run; induction Run; intro Agree; cbn in Agree.
  - constructor; eapply hybrid_runs_agree; eauto.
  - econstructor; [apply IHRun1|apply IHRun2]; intros z Member; apply Agree,in_or_app; auto.
  - eapply LR_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - eapply LR_false; [eapply cevaluates_agree; [|exact H]|apply IHRun];
      intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
  - econstructor; eauto.
Qed.
Lemma lexical_safe_agree p : forall specs impl rho rho' w,
  agree_on(lexical_vars specs p)rho rho' ->lexical_safe impl rho w p ->lexical_safe impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH]; intros specs impl rho rho' w Agree Safe; cbn in Agree,Safe|-*.
  - eapply hybrid_safe_agree; eauto.
  - destruct Safe as[A B]; split.
    + apply(IHa specs impl rho rho' w); [intros z Member; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; apply(IHb specs impl rho rho' middle); [intros z Member; apply Agree,in_or_app; auto|].
      apply B; eapply(@lexical_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,in_or_app; auto.
  - destruct Safe as[v[Eval[Yes No]]]; exists v; split.
    + eapply cevaluates_agree; [|exact Eval]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
    + split; intro Enabled; [apply(IHa specs impl rho rho' w)|apply(IHb specs impl rho rho' w)];
        try(intros z Member; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Decl.
    destruct(All address entered Decl)as[Safe Body]; split.
    + eapply IH; eauto.
    + intros middle Run; apply Body; eapply(@lexical_runs_agree specs impl rho' rho); [exact Run|]. intros z Member; symmetry; apply Agree,Member.
Qed.
Lemma lexical_result_rebase specs pred nl impl rho rho' w n next p Q :
  agrees_below n rho rho' ->n<=next ->below n(lexical_vars specs p) ->
  lexical_result pred nl impl rho' w next p Q ->lexical_result pred nl impl rho w n p Q.
Proof.
  intros Agree Le Bound[Safe All]; split.
  - eapply(@lexical_safe_agree p specs impl rho' rho); [intros z Member; apply Agree,Bound,Member|exact Safe].
  - intros after Run; apply(@program_post_weaken pred nl rho rho' n next after Q Agree Le),All.
    eapply(@lexical_runs_agree specs impl rho rho'); [exact Run|exact(bounded_agreement Bound Agree)].
Qed.
Theorem exec_lexical_keeps_log p : forall pred nl cert check wu cu du lu specs code s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(exec_lexical pred nl cert check wu cu du lu specs code s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH]; intros pred nl cert check wu cu du lu specs code s n log Q Keep v Member; cbn.
  - eapply exec_hybrid_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
Qed.
