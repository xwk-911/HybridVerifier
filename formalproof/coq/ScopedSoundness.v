From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  FreshCall ScopedProgram.
Import ListNotations.
Set Implicit Arguments.
Record lexical_interfaces pred nl cert check wu cu du lu specs impl : Prop := {
  lexical_base_interfaces : hybrid_interfaces pred nl cert check wu cu specs impl;
  lexical_finite_calls : functions_preserve_finiteness impl;
  lexical_declare_sound : declaration_updater_sound pred nl du;
  lexical_declare_scoped : declaration_updater_scoped du;
  lexical_leave_sound : leave_updater_sound pred nl lu;
  lexical_leave_scoped : leave_updater_scoped lu
}.
Lemma lexical_result_if_true pred nl impl rho w n g a b v Q : cevaluates rho w g v ->v<>0 ->
  lexical_result pred nl impl rho w n a Q ->lexical_result pred nl impl rho w n(LConditional g a b)Q.
Proof.
  intros Eval NZ[Safe All]; split.
  - exists v; split; [exact Eval|]. split; [auto|intro Eq; contradiction].
  - intros after Run; inversion Run; subst; [apply All; assumption|].
    assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma lexical_result_if_false pred nl impl rho w n g a b Q : cevaluates rho w g 0 ->
  lexical_result pred nl impl rho w n b Q ->lexical_result pred nl impl rho w n(LConditional g a b)Q.
Proof.
  intros Eval[Safe All]; split.
  - exists 0; split; [exact Eval|]. split; [intro NZ; contradiction|auto].
  - intros after Run; inversion Run; subst; [|apply All; assumption].
    assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.

Theorem exec_lexical_sound p : forall pred nl impl cert check wu cu du lu specs code s w rho n log Q final,
  lexical_interfaces pred nl cert check wu cu du lu specs impl ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(lexical_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_lexical pred nl cert check wu cu du lu specs code s p n log Q=(true,final) ->log_valid pred nl final ->
  lexical_result pred nl impl rho w n p Q.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH];
    intros pred nl impl cert check wu cu du lu specs code s w rho n log Q final Interfaces Model Wf Bound Bp Fin Keep Run Valid;
    cbn[exec_lexical lexical_vars]in Run,Bp.
  - destruct(@exec_hybrid_program_sound p pred nl impl cert check wu cu specs code s w rho n log Q final
      (lexical_base_interfaces Interfaces)Model Wf Bound Bp Keep Run Valid)as[Safe All].
    split; [exact Safe|]. intros after Actual; inversion Actual; subst; apply All; assumption.
  - apply below_app in Bp as[Ba Bb].
    destruct(IHa pred nl impl cert check wu cu du lu specs code s w rho n log
      (fun next out ll=>exec_lexical pred nl cert check wu cu du lu specs code out b next ll Q)final
      Interfaces Model Wf Bound Ba Fin
      ltac:(intros next st ll v Member; apply exec_lexical_keeps_log; assumption)Run Valid)as[SafeA AllA].
    assert(forall middle,lexical_runs impl rho w a middle ->lexical_result pred nl impl rho middle n b Q)as Rest.
    { intros middle Actual; destruct(AllA middle Actual)as[rho1[next[out[ll[lf[Agree[Le[Model1[Wf1[Bound1[Next[Vl Vf]]]]]]]]]]]].
      apply(@lexical_result_rebase specs pred nl impl rho rho1 middle n next b Q Agree Le Bb).
      eapply IHb; try eassumption.
      - exact(@below_mono n next _ Le Bb).
      - eapply lexical_finite; [exact(lexical_finite_calls Interfaces)|exact Actual|exact Fin]. }
    split; [split; [exact SafeA|intros middle Actual; exact(proj1(Rest middle Actual))]|].
    intros after Actual; inversion Actual; subst; eapply(proj2(Rest _ H2)); eauto.
  - apply below_app in Bp as[Bg Bp]; apply below_app in Bp as[Ba Bb].
    set(Kg:=fun out:answer=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st a(next_symbol out)ll Q)
      (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st b(next_symbol out)ll Q)(output_log out))in *.
    assert(kont_keeps_log Kg)as Gkeep.
    { intros out v Member; apply branch_keeps_log; try exact Member;
        intros st ll vc H; apply exec_lexical_keeps_log; assumption. }
    destruct(@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      (program_solver(lexical_base_interfaces Interfaces))Model Wf Bound Bg ltac:(discriminate)Gkeep Run Valid)
      as[rho1[guard[fg[Agree[Le[B1[Bt[M1[W1[Eval[Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct(Nat.eq_dec(denote rho1(output_value guard))0)as[Zero|NZ].
    + assert(~prop_meaning(truthy(output_value guard))rho1)as FalseGuard by(cbn; tauto).
      destruct(@branch_false_sound pred nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st a(next_symbol guard)ll Q)
        (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st b(next_symbol guard)ll Q)
        (output_log guard)fg(program_solver(lexical_base_interfaces Interfaces))M1 FalseGuard Branch Vg)
        as[ll[lf[Next[Vl Mb]]]].
      apply lexical_result_if_false; [rewrite <-Zero; exact Eval|].
      apply(@lexical_result_rebase specs pred nl impl rho rho1 w n(next_symbol guard)b Q Agree Le Bb).
      eapply IHb; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Bb).
    + assert(preserves_log(fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st b(next_symbol guard)ll Q))as Fkeep.
      { intros st ll v Member; apply exec_lexical_keeps_log; assumption. }
      destruct(@branch_true_sound pred nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st a(next_symbol guard)ll Q)
        (fun st ll=>exec_lexical pred nl cert check wu cu du lu specs code st b(next_symbol guard)ll Q)
        (output_log guard)fg(program_solver(lexical_base_interfaces Interfaces))M1 NZ Fkeep Branch Vg)
        as[ll[Next[Vl Ma]]].
      eapply lexical_result_if_true; [exact Eval|exact NZ|].
      apply(@lexical_result_rebase specs pred nl impl rho rho1 w n(next_symbol guard)a Q Agree Le Ba).
      eapply IHa; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Ba).
  - set(Declared:=update_declaration du code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n))in *.
    set(Cleanup:=fun last out ll=>scope_leave_cps pred check lu code out(capture_scope loc s T n)ll(Q last))in *.
    change(exec_lexical pred nl cert check wu cu du lu specs code Declared body(S n)log Cleanup=(true,final))in Run.
    assert(forall address entered,concrete_declare w x T address entered ->
      lexical_safe impl rho entered body /\forall middle,lexical_runs impl rho entered body middle ->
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
      destruct(IH pred nl impl cert check wu cu du lu specs code Declared(allocated_world w x T address)rhoA(S n)log Cleanup final
        Interfaces Entered(@declare_symbolic_wf s x T n Wf)Bentered(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bp)
        (@declaration_keeps_finiteness w x T address Fin)
        ltac:(intros last out ll v Member; apply scope_leave_keeps_log; [apply Keep|exact Member])Run Valid)as[Safe All].
      split.
      - apply(@lexical_safe_agree body specs impl rhoA rho); [intros z Member; apply fresh_return_agrees,Bp,Member|exact Safe].
      - intros middle BodyRun.
        assert(lexical_runs impl rhoA(allocated_world w x T address)body middle)as RunA.
        { eapply(@lexical_runs_agree specs impl rho rhoA); [exact BodyRun|]. intros z Member; symmetry; apply fresh_return_agrees,Bp,Member. }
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
    + split; [apply declaration_progress,Fin|]. intros address entered Actual; destruct(Body address entered Actual)as[Safe All].
      split; [exact Safe|]. intros middle RunBody; destruct(All middle RunBody)as[after[Leave Post]]; eauto.
    + intros after Actual; inversion Actual; subst.
      destruct(proj2(Body address entered H5)middle H6)as[after'[Leave Post]].
      assert(after=after')by(eapply concrete_leave_deterministic; eauto); subst; exact Post.
Qed.

(* This connects the actual generated log to a reliable checker. It is an
   execution theorem, not yet the source function's pre/body/post verify. *)
Theorem checked_lexical_sound p pred nl impl cert check wu cu du lu specs code s w rho n log Q final checker :
  lexical_interfaces pred nl cert check wu cu du lu specs impl ->checker_sound pred nl checker ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(lexical_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_lexical pred nl cert check wu cu du lu specs code s p n log Q=(true,final) ->forallb checker final=true ->
  lexical_result pred nl impl rho w n p Q /\forall after,lexical_runs impl rho w p after ->finite_world after.
Proof.
  intros Interfaces Checker Model Wf Bound Bp Fin Keep Run Accepted; split.
  - eapply exec_lexical_sound; try eassumption; eapply accepted_log_valid; eauto.
  - intros after Actual; eapply lexical_finite; [exact(lexical_finite_calls Interfaces)|exact Actual|exact Fin].
Qed.
