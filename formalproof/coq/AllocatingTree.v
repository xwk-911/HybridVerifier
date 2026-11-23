From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders ProductionBounds HeapWellFormed EvalWellFormed MemoryFrame WriteCPS WriteBounds
  AssignmentCPS TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  FreshCall LoopBodyInterface RecursiveLoopPrefixes Havoc HavocExit ScopedProgram StructuredProgram ResourceRewrite MixedAssertions MixedContractKinds MixedConsumeTagged MixedProgram MixedLoopRules MixedLoopPrefixes MixedLoopLayout MixedTree MixedTreeSoundness AllocatingProgram.
Import ListNotations.
Set Implicit Arguments.
Record allocating_tree_interfaces pred nl cert check wu cu du lu specs allocations impl : Prop := {
  allocating_tree_base_interfaces : allocating_interfaces pred nl cert check wu cu specs allocations impl;
  allocating_tree_finite_calls : functions_preserve_finiteness impl;
  allocating_tree_declare_sound : declaration_updater_sound pred nl du;
  allocating_tree_declare_scoped : declaration_updater_scoped du;
  allocating_tree_leave_sound : leave_updater_sound pred nl lu;
  allocating_tree_leave_scoped : leave_updater_scoped lu
}.
Fixpoint exec_allocating_tree pred nl cert check wu cu du lu specs allocations code (config:loop_configuration) s p n log (Q:nat->continuation) := match p with
  | MProgram p=>exec_allocating_program pred nl cert check wu cu specs allocations code s p n log Q
  | MSequence a b=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config s a n log
      (fun next out ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config out b next ll Q)
  | MConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st b(next_symbol out)ll Q)(output_log out))
  | MLocal loc x T body=>declaration_cps du code loc s x T n log
      (fun next entered ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config entered body next ll
        (fun last out logs=>scope_leave_cps pred check lu code out(capture_scope loc s T n)logs(Q last)))
  | MWhile loc inv g body=>let cfg:=config loc s in
      mixed_exec_loop_with pred nl cert check(loop_keep_body cfg)(loop_keep_consume cfg)(loop_modified cfg)(loop_select cfg)loc
        (fun st next ll K=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st body next ll K)s inv g n log Q
  | MRewrite loc lhs rhs select upd=>exec_rewrite pred nl cert check upd code loc s lhs rhs(select s[]n)n log Q end.
Theorem exec_allocating_tree_keeps_log p : forall pred nl cert check wu cu du lu specs allocations code config s n log Q,
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config s p n log Q)).
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl cert check wu cu du lu specs allocations code config s n log Q Keep v Member; cbn.
  - eapply exec_allocating_program_keeps_log; eauto.
  - apply IHa; [|exact Member]. intros next st ll vc InLog; apply IHb; assumption.
  - apply ceval_keeps_log; [|exact Member]. intros out vc InLog; apply branch_keeps_log; try exact InLog;
      intros st ll vc' H; [apply IHa|apply IHb]; assumption.
  - apply declaration_keeps_log; [|exact Member]. intros next st ll vc InLog; apply IH; [|exact InLog].
    intros last out logs vc' H; apply scope_leave_keeps_log; [apply Keep|exact H].
  - apply mixed_loop_with_keeps_log; [intros st next ll K KK vc H; apply IH; assumption|exact Keep|exact Member].
  - apply exec_rewrite_keeps_log; assumption.
Qed.

Theorem checked_allocating_tree_while pred nl impl rho cert check wu cu du lu specs allocations code config loc inv guard body s w n log Q final :
  allocating_tree_interfaces pred nl cert check wu cu du lu specs allocations impl ->
  mixed_loop_resources pred nl impl check config rho s w n loc inv guard body ->
  body_sound pred nl(fun st next ll K=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st body next ll K)
    (mixed_tree_vars specs body)(fun rho w=>mixed_tree_safe impl rho w body)(fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
  below n(mixed_tree_vars specs(MWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
  exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config s(MWhile loc inv guard body)n log Q=(true,final) ->log_valid pred nl final ->
  mixed_tree_result pred nl impl rho w n(MWhile loc inv guard body)Q.
Proof.
  intros Interfaces[Select Seeds ExitScope]Body Model Wf Bound Fin Bp Keep Run Valid.
  pose proof(allocating_tree_base_interfaces Interfaces)as Base.
  cbn[mixed_tree_vars]in Bp; apply below_app in Bp as[Bi Bp]; apply below_app in Bp as[Bg Bb].
  assert(body_keeps_log(fun st next ll K=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st body next ll K))as Log.
  { intros st next ll K KK v H; apply exec_allocating_tree_keeps_log; assumption. }
  assert(body_agrees(mixed_tree_vars specs body)(fun rho w=>mixed_tree_safe impl rho w body)
    (fun rho w after=>mixed_tree_runs impl rho w body after))as Agree.
  { split.
    - intros r r' before A Safe; eapply mixed_tree_safe_agree; eassumption.
    - intros r r' before after A Actual; eapply mixed_tree_runs_agree; eassumption. }
  pose proof(@mixed_source_prefixes_with pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
    (loop_modified(config loc s))(loop_select(config loc s))
    (fun st next ll K=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st body next ll K)
    (mixed_tree_vars specs body)(fun rho w=>mixed_tree_safe impl rho w body)(fun rho w after=>mixed_tree_runs impl rho w body after)
    s w inv guard n log Q final(allocating_program_solver Base)(allocating_program_policy Base)Select Log Body Agree
    ltac:(intros before after F Actual; exact(@mixed_tree_finite impl rho before body after(allocating_tree_finite_calls Interfaces)Actual F))
    Model Wf Bound Fin Bb Bi Bg Keep Seeds Run Valid)as Prefixes.
  split.
  - intros count reached Prefix; destruct(Prefixes count reached Prefix)as[[F[G I]]Safe]; split; assumption.
  - destruct(@mixed_loop_exit_with_layout pred nl rho cert check loc(loop_keep_body(config loc s))(loop_keep_consume(config loc s))
      (loop_modified(config loc s))(loop_select(config loc s))
      (fun st next ll K=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st body next ll K)
      (fun rho w after=>mixed_tree_runs impl rho w body after)s w inv guard n log Q final
      (allocating_program_solver Base)(allocating_program_policy Base)Select Model Wf Bound Bi Bg Keep
      ltac:(intros count reached Prefix; exact(proj1(Prefixes count reached Prefix)))Run Valid)
      as[rho1[next[pc[kind[residual[A[Le[Sub[Inv[Residual[Wr[Br[Layout All]]]]]]]]]]]]].
    intros after Actual; destruct(mixed_while_runs_has_prefix Actual)as[count[Prefix Guard]].
    apply(All count after Prefix Guard).
    eapply ExitScope; try eassumption; exact(proj1(Prefixes count after Prefix)).
Qed.

Theorem exec_allocating_tree_sound p : forall pred nl impl cert check wu cu du lu specs allocations code config s w rho n log Q final,
  allocating_tree_interfaces pred nl cert check wu cu du lu specs allocations impl ->
  mixed_tree_resources pred nl specs impl check config p ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(mixed_tree_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config s p n log Q=(true,final) ->log_valid pred nl final ->
  mixed_tree_result pred nl impl rho w n p Q.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv guard body IH|loc lhs rhs select upd];
    intros pred nl impl cert check wu cu du lu specs allocations code config s w rho n log Q final Interfaces Resources Model Wf Bound Bp Fin Keep Run Valid;
    cbn[exec_allocating_tree mixed_tree_vars]in Run,Bp; cbn[mixed_tree_resources]in Resources.
  - destruct(@exec_allocating_program_sound p pred nl impl cert check wu cu specs allocations code s w rho n log Q final
      (allocating_tree_base_interfaces Interfaces)Fin Model Wf Bound Bp Keep Run Valid)as[Safe All].
    split; [exact Safe|]. intros after Actual; inversion Actual; subst; apply All; assumption.
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Ba Bb].
    destruct(IHa pred nl impl cert check wu cu du lu specs allocations code config s w rho n log
      (fun next out ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config out b next ll Q)final
      Interfaces Ra Model Wf Bound Ba Fin
      ltac:(intros next st ll v Member; apply exec_allocating_tree_keeps_log; assumption)Run Valid)as[SafeA AllA].
    assert(forall middle,mixed_tree_runs impl rho w a middle ->mixed_tree_result pred nl impl rho middle n b Q)as Rest.
    { intros middle Actual; destruct(AllA middle Actual)as[rho1[next[out[ll[lf[Agree[Le[Model1[Wf1[Bound1[Next[Vl Vf]]]]]]]]]]]].
      apply(@mixed_tree_result_rebase specs pred nl impl rho rho1 middle n next b Q Agree Le Bb).
      eapply IHb; try eassumption.
      - exact(@below_mono n next _ Le Bb).
      - eapply mixed_tree_finite; [exact(allocating_tree_finite_calls Interfaces)|exact Actual|exact Fin]. }
    split; [split; [exact SafeA|intros middle Actual; exact(proj1(Rest middle Actual))]|].
    intros after Actual; inversion Actual; subst; eapply(proj2(Rest _ H2)); eauto.
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Bg Bp]; apply below_app in Bp as[Ba Bb].
    set(Kg:=fun out:answer=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st b(next_symbol out)ll Q)(output_log out))in *.
    assert(kont_keeps_log Kg)as Gkeep.
    { intros out v Member; apply branch_keeps_log; try exact Member;
        intros st ll vc H; apply exec_allocating_tree_keeps_log; assumption. }
    destruct(@ceval_sound_wf g pred nl rho Executing check s w n log Kg final
      (allocating_program_solver(allocating_tree_base_interfaces Interfaces))Model Wf Bound Bg ltac:(discriminate)Gkeep Run Valid)
      as[rho1[guard[fg[Agree[Le[B1[Bt[M1[W1[Eval[Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct(Nat.eq_dec(denote rho1(output_value guard))0)as[Zero|NZ].
    + assert(~prop_meaning(truthy(output_value guard))rho1)as FalseGuard by(cbn; tauto).
      destruct(@branch_false_sound pred nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(allocating_program_solver(allocating_tree_base_interfaces Interfaces))M1 FalseGuard Branch Vg)
        as[ll[lf[Next[Vl Mb]]]].
      apply mixed_tree_result_if_false; [rewrite <-Zero; exact Eval|].
      apply(@mixed_tree_result_rebase specs pred nl impl rho rho1 w n(next_symbol guard)b Q Agree Le Bb).
      eapply IHb; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Bb).
    + assert(preserves_log(fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st b(next_symbol guard)ll Q))as Fkeep.
      { intros st ll v Member; apply exec_allocating_tree_keeps_log; assumption. }
      destruct(@branch_true_sound pred nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(allocating_program_solver(allocating_tree_base_interfaces Interfaces))M1 NZ Fkeep Branch Vg)
        as[ll[Next[Vl Ma]]].
      eapply mixed_tree_result_if_true; [exact Eval|exact NZ|].
      apply(@mixed_tree_result_rebase specs pred nl impl rho rho1 w n(next_symbol guard)a Q Agree Le Ba).
      eapply IHa; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Ba).
  - set(Declared:=update_declaration du code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n))in *.
    set(Cleanup:=fun last out ll=>scope_leave_cps pred check lu code out(capture_scope loc s T n)ll(Q last))in *.
    change(exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config Declared body(S n)log Cleanup=(true,final))in Run.
    assert(forall address entered,concrete_declare w x T address entered ->
      mixed_tree_safe impl rho entered body /\forall middle,mixed_tree_runs impl rho entered body middle ->
        exists after,concrete_leave middle address T(wenv w)after /\program_post pred nl rho n after Q)as Body.
    { intros address entered Actual; inversion Actual; subst entered.
      set(rhoA:=assign_symbol rho n address).
      assert(models pred nl rhoA s w)as Before.
      { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
      assert(rhoA n=address)as Addr by(apply fresh_return_value).
      assert(symbolic_models pred rhoA(freeze(declare_symbolic s x T n))(allocated_world w x T address))as Produced.
      { eapply declaration_symbolic_sound; [exact(allocating_program_predicates(allocating_tree_base_interfaces Interfaces))|exact Before|exact H|exact Addr]. }
      assert(models pred nl rhoA Declared(allocated_world w x T address))as Entered.
      { apply reattach_updated_nl; [exact Produced|]. eapply(allocating_tree_declare_sound Interfaces); [exact Before| |exact Produced].
        cbn; rewrite Addr; exact Actual. }
      assert(bounded_state(S n)Declared)as Bentered.
      { apply update_declaration_bounded; [exact(allocating_tree_declare_scoped Interfaces)|
          exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|apply declare_symbolic_bounded,Bound|intros z[<-|[]]; lia]. }
      destruct(IH pred nl impl cert check wu cu du lu specs allocations code config Declared(allocated_world w x T address)rhoA(S n)log Cleanup final
        Interfaces Resources Entered(@declare_symbolic_wf s x T n Wf)Bentered(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bp)
        (@declaration_keeps_finiteness w x T address Fin)
        ltac:(intros last out ll v Member; apply scope_leave_keeps_log; [apply Keep|exact Member])Run Valid)as[Safe All].
      split.
      - apply(@mixed_tree_safe_agree body specs impl rhoA rho); [intros z Member; apply fresh_return_agrees,Bp,Member|exact Safe].
      - intros middle BodyRun.
        assert(mixed_tree_runs impl rhoA(allocated_world w x T address)body middle)as RunA.
        { eapply(@mixed_tree_runs_agree specs impl rho rhoA); [exact BodyRun|]. intros z Member; symmetry; apply fresh_return_agrees,Bp,Member. }
        destruct(All middle RunA)as[rhoB[last[out[ll[lf[Agree[Le[Mout[Wout[Bout[Exit[Vl Vf]]]]]]]]]]]].
        pose proof(@capture_scope_matches pred nl rho s w loc T n address Model Bound)as Capture.
        pose proof(@capture_scope_bounded s loc T n Bound)as CapBound.
        pose proof(@token_matches_rebase rhoA rhoB(capture_scope loc s T n)(ScopeToken address T(wenv w))
          (bounded_agreement CapBound Agree)Capture)as[Address[Ty Saved]].
        cbn in Address,Ty,Saved.
        pose proof(@below_mono(S n)last _ Le CapBound)as MetaBound; apply below_app in MetaBound as[Ba Bg].
        destruct(@scope_leave_cps_sound pred nl rhoB check lu code out middle(capture_scope loc s T n)(wenv w)last ll(Q last)lf
          (allocating_program_solver(allocating_tree_base_interfaces Interfaces))(allocating_program_predicates(allocating_tree_base_interfaces Interfaces))
          (allocating_tree_leave_sound Interfaces)(allocating_tree_leave_scoped Interfaces)Mout Wout Bout Ba Bg Saved(Keep last)Exit Vf)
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
  - destruct Resources as[Rbody Rloop].
    eapply checked_allocating_tree_while; [exact Interfaces| | |exact Model|exact Wf|exact Bound|exact Fin|exact Bp|exact Keep|exact Run|exact Valid].
    + apply Rloop; assumption.
    + intros st before valuation next logs K last M W B Vars F Kkeep Checked Accepted.
      eapply IH; eassumption.
  - destruct Resources as[Select Scoped]; apply below_app in Bp as[Bl Br].
    destruct(@exec_rewrite_sound pred nl rho cert check upd code loc s lhs rhs(select s[]n)n log Q final w
      (allocating_program_solver(allocating_tree_base_interfaces Interfaces))(allocating_program_policy(allocating_tree_base_interfaces Interfaces))Scoped
      Model Wf Bound Bl Br (Select s[]n Bound ltac:(intros z H; contradiction)) Keep Run Valid)as[Consumed Post].
    split; [exact I|]. intros after Actual; inversion Actual; subst; exact Post.

Qed.

(* This connects the actual generated log to a reliable checker. It is an
   execution theorem, not yet the source function's pre/body/post verify. *)
Theorem checked_allocating_tree_sound p pred nl impl cert check wu cu du lu specs allocations code config s w rho n log Q final checker :
  allocating_tree_interfaces pred nl cert check wu cu du lu specs allocations impl ->mixed_tree_resources pred nl specs impl check config p ->checker_sound pred nl checker ->
  models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(mixed_tree_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_allocating_tree pred nl cert check wu cu du lu specs allocations code config s p n log Q=(true,final) ->forallb checker final=true ->
  mixed_tree_result pred nl impl rho w n p Q /\forall after,mixed_tree_runs impl rho w p after ->finite_world after.
Proof.
  intros Interfaces Resources Checker Model Wf Bound Bp Fin Keep Run Accepted; split.
  - eapply exec_allocating_tree_sound; try eassumption; eapply accepted_log_valid; eauto.
  - intros after Actual; eapply mixed_tree_finite; [exact(allocating_tree_finite_calls Interfaces)|exact Actual|exact Fin].
Qed.
