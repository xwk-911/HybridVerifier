From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram HybridPreconditions DeclarationCPS ScopeExitCPS
  LexicalStack FiniteExecution FreshCall ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredEffects StructuredPrefixAnalysis StructuredLoopSoundness ResourceRewrite.
Import ListNotations.
Set Implicit Arguments.

(* Recursive resource admissibility is stated separately from execution
   correctness. Its while case contains only the entry/exit resource
   certificate defined in StructuredLoopSoundness; its rewrite case requires only
   symbol scoping for the matcher/updater. No case assumes safety,
   successful execution, validity of the generated log, or correctness of Q.
   Discharging it for the source projection/elaboration remains a distinct
   obligation; this theorem must not be presented as that missing analysis. *)
Fixpoint structured_resources pred nl specs impl check config p : Prop := match p with
  | SProgram _=>True
  | SSequence a b | SConditional _ a b=>structured_resources pred nl specs impl check config a /\
      structured_resources pred nl specs impl check config b
  | SLocal _ _ _ body=>structured_resources pred nl specs impl check config body
  | SWhile loc inv guard body=>structured_resources pred nl specs impl check config body /\
      forall s w rho n,models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
      below n(structured_vars specs(SWhile loc inv guard body)) ->finite_world w ->
      loop_resource_certificate pred nl specs impl check config rho s w n loc inv guard body
  | SRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Definition structured_ready_result pred nl specs impl rho w n p Q :=
  structured_ready_safe pred nl specs impl p rho w /\forall after,structured_runs impl rho w p after ->program_post pred nl rho n after Q.
Lemma ready_result_rebase specs pred nl impl rho rho' w n next p Q :
  agrees_below n rho rho' ->n<=next ->below n(structured_vars specs p) ->
  structured_ready_result pred nl specs impl rho' w next p Q ->structured_ready_result pred nl specs impl rho w n p Q.
Proof.
  intros Agree Le Bound[Safe All]; split.
  - eapply(proj1(structured_ready_safe_agrees pred nl specs impl p)); [intros z H; apply Agree,Bound,H|exact Safe].
  - intros after Run; apply(@program_post_weaken pred nl rho rho' n next after Q Agree Le),All.
    eapply(@structured_runs_agree specs impl rho rho'); [exact Run|exact(bounded_agreement Bound Agree)].
Qed.
Lemma ready_result_if_true pred nl specs impl rho w n g a b v Q : cevaluates rho w g v ->v<>0 ->
  structured_ready_result pred nl specs impl rho w n a Q ->structured_ready_result pred nl specs impl rho w n(SConditional g a b)Q.
Proof.
  intros Eval NZ[[Safe Ready]All]; split.
  - split.
    + exists v; split; [exact Eval|]. split; [auto|intro Eq; contradiction].
    + intros u Actual; assert(u=v)as->by(eapply cevaluates_deterministic; eauto).
      split; [auto|intro Eq; contradiction].
  - intros after Run; inversion Run; subst; [apply All; assumption|].
    assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma ready_result_if_false pred nl specs impl rho w n g a b Q : cevaluates rho w g 0 ->
  structured_ready_result pred nl specs impl rho w n b Q ->structured_ready_result pred nl specs impl rho w n(SConditional g a b)Q.
Proof.
  intros Eval[[Safe Ready]All]; split.
  - split.
    + exists 0; split; [exact Eval|]. split; [intro NZ; contradiction|auto].
    + intros u Actual; assert(u=0)as->by(eapply cevaluates_deterministic; eauto).
      split; [intro NZ; contradiction|auto].
  - intros after Run; inversion Run; subst; [|apply All; assumption].
    assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.

Theorem exec_structured_composition p : forall pred nl impl cert check wu cu du lu specs code config s w rho n log Q final,
  lexical_interfaces pred nl cert check wu cu du lu specs impl ->
  structured_resources pred nl specs impl check config p ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(structured_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_structured pred nl cert check wu cu du lu specs code config s p n log Q=(true,final) ->log_valid pred nl final ->
  structured_ready_result pred nl specs impl rho w n p Q.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl impl cert check wu cu du lu specs code config s w rho n log Q final Interfaces Resources Model Wf Bound Bp Fin Keep Run Valid;
    cbn[exec_structured structured_vars]in Run,Bp; cbn[structured_resources]in Resources.
  - destruct(@exec_hybrid_program_sound p pred nl impl cert check wu cu specs code s w rho n log Q final
      (lexical_base_interfaces Interfaces)Model Wf Bound Bp Keep Run Valid)as[Safe All].
    split.
    + split; [exact Safe|]. eapply exec_hybrid_calls_ready; [exact(lexical_base_interfaces Interfaces)|exact Model|exact Wf|exact Bound|exact Bp|exact Keep|exact Run|exact Valid].
    + intros after Actual; inversion Actual; subst; apply All; assumption.
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Ba Bb].
    destruct(IHa pred nl impl cert check wu cu du lu specs code config s w rho n log
      (fun next out ll=>exec_structured pred nl cert check wu cu du lu specs code config out b next ll Q)final
      Interfaces Ra Model Wf Bound Ba Fin
      ltac:(intros next st ll v Member; apply exec_structured_keeps_log; assumption)Run Valid)as[[SafeA ReadyA]AllA].
    assert(forall middle,structured_runs impl rho w a middle ->structured_ready_result pred nl specs impl rho middle n b Q)as Rest.
    { intros middle Actual; destruct(AllA middle Actual)as[rho1[next[out[ll[lf[Agree[Le[Model1[Wf1[Bound1[Next[Vl Vf]]]]]]]]]]]].
      apply(@ready_result_rebase specs pred nl impl rho rho1 middle n next b Q Agree Le Bb).
      eapply IHb; try eassumption.
      - exact(@below_mono n next _ Le Bb).
      - eapply structured_finite; [exact(lexical_finite_calls Interfaces)|exact Actual|exact Fin]. }
    split.
    + split.
      * split; [exact SafeA|intros middle Actual; exact(proj1(proj1(Rest middle Actual)))].
      * split; [exact ReadyA|intros middle Actual; exact(proj2(proj1(Rest middle Actual)))].
    + intros after Actual; inversion Actual; subst; eapply(proj2(Rest _ H2)); eauto.
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Bg Bp]; apply below_app in Bp as[Ba Bb].
    set(Kg:=fun out:answer=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))in *.
    assert(kont_keeps_log Kg)as Gkeep.
    { intros out v Member; apply branch_keeps_log; try exact Member;
        intros st ll vc H; apply exec_structured_keeps_log; assumption. }
    destruct(@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      (program_solver(lexical_base_interfaces Interfaces))Model Wf Bound Bg ltac:(discriminate)Gkeep Run Valid)
      as[rho1[guard[fg[Agree[Le[B1[Bt[M1[W1[Eval[Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct(Nat.eq_dec(denote rho1(output_value guard))0)as[Zero|NZ].
    + assert(~prop_meaning(truthy(output_value guard))rho1)as FalseGuard by(cbn; tauto).
      destruct(@branch_false_sound pred nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(program_solver(lexical_base_interfaces Interfaces))M1 FalseGuard Branch Vg)
        as[ll[lf[Next[Vl Mb]]]].
      apply ready_result_if_false; [rewrite <-Zero; exact Eval|].
      apply(@ready_result_rebase specs pred nl impl rho rho1 w n(next_symbol guard)b Q Agree Le Bb).
      eapply IHb; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Bb).
    + assert(preserves_log(fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q))as Fkeep.
      { intros st ll v Member; apply exec_structured_keeps_log; assumption. }
      destruct(@branch_true_sound pred nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_structured pred nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(program_solver(lexical_base_interfaces Interfaces))M1 NZ Fkeep Branch Vg)
        as[ll[Next[Vl Ma]]].
      eapply ready_result_if_true; [exact Eval|exact NZ|].
      apply(@ready_result_rebase specs pred nl impl rho rho1 w n(next_symbol guard)a Q Agree Le Ba).
      eapply IHa; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Ba).
  - set(Declared:=update_declaration du code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n))in *.
    set(Cleanup:=fun last out ll=>scope_leave_cps pred check lu code out(capture_scope loc s T n)ll(Q last))in *.
    change(exec_structured pred nl cert check wu cu du lu specs code config Declared body(S n)log Cleanup=(true,final))in Run.
    assert(forall address entered,concrete_declare w x T address entered ->
      structured_ready_safe pred nl specs impl body rho entered /\forall middle,structured_runs impl rho entered body middle ->
        exists after,concrete_leave middle address T(wenv w)after /\program_post pred nl rho n after Q)as Body.
    { intros address entered Actual; inversion Actual; subst entered.
      set(rhoA:=assign_symbol rho n address).
      assert(models pred nl rhoA s w)as Before.
      { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
      assert(rhoA n=address)as Addr by(apply fresh_return_value).
      assert(symbolic_models pred rhoA(freeze(declare_symbolic s x T n))(allocated_world w x T address))as Produced.
      { eapply declaration_symbolic_sound; [exact(program_predicates(lexical_base_interfaces Interfaces))|exact Before|exact H|exact Addr]. }
      assert(models pred nl rhoA Declared(allocated_world w x T address))as Entered.
      { apply reattach_updated_nl; [exact Produced|]. eapply(lexical_declare_sound Interfaces); [exact Before| |exact Produced].
        cbn; rewrite Addr; exact Actual. }
      assert(bounded_state(S n)Declared)as Bentered.
      { apply update_declaration_bounded; [exact(lexical_declare_scoped Interfaces)|
          exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|apply declare_symbolic_bounded,Bound|intros z[<-|[]]; lia]. }
      destruct(IH pred nl impl cert check wu cu du lu specs code config Declared(allocated_world w x T address)rhoA(S n)log Cleanup final
        Interfaces Resources Entered(@declare_symbolic_wf s x T n Wf)Bentered(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bp)
        (@declaration_keeps_finiteness w x T address Fin)
        ltac:(intros last out ll v Member; apply scope_leave_keeps_log; [apply Keep|exact Member])Run Valid)as[Safe All].
      split.
      - eapply(proj1(structured_ready_safe_agrees pred nl specs impl body)); [intros z Member; apply fresh_return_agrees,Bp,Member|exact Safe].
      - intros middle BodyRun.
        assert(structured_runs impl rhoA(allocated_world w x T address)body middle)as RunA.
        { eapply(@structured_runs_agree specs impl rho rhoA); [exact BodyRun|]. intros z Member; symmetry; apply fresh_return_agrees,Bp,Member. }
        destruct(All middle RunA)as[rhoB[last[out[ll[lf[Agree[Le[Mout[Wout[Bout[Exit[Vl Vf]]]]]]]]]]]].
        pose proof(@capture_scope_matches pred nl rho s w loc T n address Model Bound)as Capture.
        pose proof(@capture_scope_bounded s loc T n Bound)as CapBound.
        pose proof(@token_matches_rebase rhoA rhoB(capture_scope loc s T n)(ScopeToken address T(wenv w))
          (bounded_agreement CapBound Agree)Capture)as[Address[Ty Saved]].
        cbn in Address,Ty,Saved.
        pose proof(@below_mono(S n)last _ Le CapBound)as MetaBound; apply below_app in MetaBound as[Ba Bg].
        destruct(@scope_leave_cps_sound pred nl rhoB check lu code out middle(capture_scope loc s T n)(wenv w)last ll(Q last)lf
          (program_solver(lexical_base_interfaces Interfaces))(program_predicates(lexical_base_interfaces Interfaces))
          (lexical_leave_sound Interfaces)(lexical_leave_scoped Interfaces)Mout Wout Bout Ba Bg Saved(Keep last)Exit Vf)
          as[after[clean[logs[Leave[Mclean[Wclean[Bclean[End Vlogs]]]]]]]].
        exists after; split; [rewrite <-Address; exact Leave|].
        exists rhoB,last,clean,logs,lf; split.
        + intros z Z; rewrite Agree by lia; apply fresh_return_agrees,Z.
        + split; [lia|]. split; [exact Mclean|]. split; [exact Wclean|]. split; [exact Bclean|]. split; [exact End|]. split; assumption. }
    split.
    + split.
      * split; [apply declaration_progress,Fin|]. intros address entered Actual; destruct(Body address entered Actual)as[[Safe Ready]All].
        split; [exact Safe|]. intros middle RunBody; destruct(All middle RunBody)as[after[Leave Post]]; eauto.
      * intros address entered Actual; exact(proj2(proj1(Body address entered Actual))).
    + intros after Actual; inversion Actual; subst.
      destruct(proj2(Body address entered H5)middle H6)as[after'[Leave Post]].
      assert(after=after')by(eapply concrete_leave_deterministic; eauto); subst; exact Post.
  - destruct Resources as[Rbody Rloop].
    eapply checked_structured_while_complete; [exact Interfaces| | |exact Model|exact Wf|exact Bound|exact Fin|exact Bp|exact Keep|exact Run|exact Valid].
    + apply Rloop; assumption.
    + intros st before valuation next logs K last M W B Vars F Kkeep Checked Accepted.
      eapply IH; eassumption.
  - destruct Resources as[Select Scoped]; apply below_app in Bp as[Bl Br].
    destruct(@exec_rewrite_sound pred nl rho cert check upd code loc s lhs rhs(select s[]n)n log Q final w
      (program_solver(lexical_base_interfaces Interfaces))(program_policy(lexical_base_interfaces Interfaces))Scoped
      Model Wf Bound Bl Br (Select s[]n Bound ltac:(intros z H; contradiction)) Keep Run Valid)as[Consumed Post].
    split; [split; exact I|]. intros after Actual; inversion Actual; subst; exact Post.
Qed.

Theorem checked_structured_composition p pred nl impl cert check wu cu du lu specs code config s w rho n log Q final checker :
  lexical_interfaces pred nl cert check wu cu du lu specs impl ->
  structured_resources pred nl specs impl check config p ->checker_sound pred nl checker ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(structured_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_structured pred nl cert check wu cu du lu specs code config s p n log Q=(true,final) ->forallb checker final=true ->
  structured_ready_result pred nl specs impl rho w n p Q /\forall after,structured_runs impl rho w p after ->finite_world after.
Proof.
  intros Interfaces Resources Checker Model Wf Bound Bp Fin Keep Run Accepted; split.
  - eapply exec_structured_composition; try eassumption; eapply accepted_log_valid; eauto.
  - intros after Actual; eapply structured_finite; [exact(lexical_finite_calls Interfaces)|exact Actual|exact Fin].
Qed.
