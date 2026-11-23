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
From HybridQCP Require Import LoopBackedge WellFormedCPS PartitionedSourceProgram.

From HybridQCP Require Import LoopBodyInterface DeclarationCPS RecursiveLoopPrefixes.
From HybridQCP Require Import TaggedSourceLoopGuard.
From HybridQCP Require Import FiniteExecution.
From HybridQCP Require Import TaggedSourceLoopBody.
From HybridQCP Require Import TaggedSourceLoopPrefixes LoopControl Havoc.
From HybridQCP Require Import TaggedSourceLoopEntry.
From HybridQCP Require Import HavocExit.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceLoopExit.
From HybridQCP Require Import SourceCall TaggedSourceLoopOutcome DeclarationCPS ScopeExitCPS LexicalStack FreshCall FiniteExecution ResourceRewrite PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTree TaggedSourceLoopFrameOutcome.
Import ListNotations.
Set Implicit Arguments.
Section TaggedTreeSoundness.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Record tagged_tree_interfaces nl cert check wu cu du lu specs impl demand checker :Prop := {
 tagged_tree_base_interfaces :partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker;
 tagged_tree_finite_calls :functions_preserve_finiteness impl;
 tagged_tree_declare_sound :declaration_updater_sound(recursive_read_predicates canonical table nl)nl du;
 tagged_tree_declare_scoped :declaration_updater_scoped du;
 tagged_tree_leave_sound :leave_updater_sound(recursive_read_predicates canonical table nl)nl lu;
 tagged_tree_leave_scoped :leave_updater_scoped lu
}.
(* Concrete resource obligations. The exit obligation receives exactly the
   logical/private witnesses selected by the entry certificate. No Q, checker
   success or body safety occurs in this record. *)
Record tagged_loop_resources pred nl impl check(config:tagged_loop_configuration)rho s w n loc inv guard body :Prop := {
 tagged_loop_seed_scope :forall count reached,
 body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count reached ->
 seed_realizes pred nl rho n(fst(loop_seed(tagged_keep_body(config loc s))(tagged_modified(config loc s))s n))
 (snd(loop_seed(tagged_keep_body(config loc s))(tagged_modified(config loc s))s n))reached;
 tagged_loop_exit_scope :forall rho1 next consumed residual logical private reads count after,
 consumed=read_logical_permission logical(union_perm logical private)reads ->subperm logical(wperm w) ->
 source_value_trace pred nl rho[]w inv logical reads ->read_source_meaning pred nl rho[]w inv logical ->
 heap_meaning pred rho(h(freeze(selected_private_context(tagged_private(config loc s))s)))(wmem w)private ->
 disjoint logical private ->heap_meaning pred rho1(h(freeze residual))(wmem w)private ->subperm private(wperm(transfer w consumed)) ->
 agrees_below n rho rho1 ->n<=next ->subperm consumed(wperm w) ->
 symbolic_models pred rho1(freeze residual)(transfer w consumed) ->heap_wf(freeze residual) ->bounded_state next residual ->hopt(freeze residual)=[] ->
 body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count after ->cevaluates rho after guard 0 ->
 tagged_cutpoint pred nl rho inv guard after ->
 tagged_exit_resource_scope pred nl rho rho1 check(tagged_modified(config loc s))residual inv after
}.
Fixpoint tagged_tree_resources pred nl specs impl check config p :Prop :=match p with
 |TProgram _=>True
 |TSequence a b|TConditional _ a b=>tagged_tree_resources pred nl specs impl check config a /\tagged_tree_resources pred nl specs impl check config b
 |TLocal _ _ _ body=>tagged_tree_resources pred nl specs impl check config body
 |TWhile loc inv guard body=>tagged_tree_resources pred nl specs impl check config body /\
 forall s w rho n,models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->finite_world w ->
 tagged_loop_resources pred nl impl check config rho s w n loc inv guard body
 |TRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Theorem checked_tagged_tree_while nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final demand checker :
 tagged_tree_interfaces nl cert check wu cu du lu specs impl demand checker ->
 tagged_loop_resources(recursive_read_predicates canonical table nl)nl impl check config rho s w n loc inv guard body ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 (tagged_tree_vars specs body)(fun rho w=>tagged_tree_safe impl rho w body)(fun rho w after=>tagged_tree_runs impl rho w body after) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
 exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s(TWhile loc inv guard body)n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_tree_result(recursive_read_predicates canonical table nl)nl impl rho w n(TWhile loc inv guard body)Q.
Proof.
 intros Interfaces[Seeds ExitScope]Body Model Wf Bound Fin Bp Keep Run Valid.
 pose proof(tagged_tree_base_interfaces Interfaces)as Base.
 pose proof Base as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Selectors].
 cbn[tagged_tree_vars]in Bp; apply below_app in Bp as[Bi Bp]; apply below_app in Bp as[Bg Bb].
 assert(body_keeps_log(fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K))as Log.
 { intros st next ll K KK v H; apply exec_tagged_tree_keeps_log; assumption. }
 assert(body_agrees(tagged_tree_vars specs body)(fun rho w=>tagged_tree_safe impl rho w body)(fun rho w after=>tagged_tree_runs impl rho w body after))as Agree.
 { split.
 - intros r r' before A Safe; eapply tagged_tree_safe_agree; eassumption.
 - intros r r' before after A Actual; eapply tagged_tree_runs_agree; eassumption. }
 destruct(@tagged_loop_with_frame_outcome fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho cert(tagged_keep_body(config loc s))(tagged_keep_consume(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 (tagged_tree_vars specs body)(fun rho w=>tagged_tree_safe impl rho w body)(fun rho w after=>tagged_tree_runs impl rho w body after)
 s w inv guard n log Q final Policy Log Body Agree
 ltac:(intros before after F Actual; exact(@tagged_tree_finite impl rho before body after(tagged_tree_finite_calls Interfaces)Actual F))
 Model Wf Bound Fin Bb Bi Bg Keep Seeds Run Valid)
 as[Prefixes[rho1[next[consumed[residual[logical[private[reads[Eq[SubLogical[Trace[Meaning[PrivateOriginal[Apart[PrivateResidual[Retained[A[Le[Sub[Residual[Wr[Br[Cache All]]]]]]]]]]]]]]]]]]]]]]].
 split.
 - intros count reached Prefix; destruct(Prefixes count reached Prefix)as[[F[G I]]Safe]; split; assumption.
 - intros after Actual; destruct(tagged_while_runs_has_prefix Actual)as[count[Prefix Guard]].
   apply(All count after Prefix Guard).
   eapply ExitScope; try eassumption; exact(proj1(Prefixes count after Prefix)).
Qed.
Lemma tagged_tree_result_if_true pred nl impl rho w n g a b v Q : cevaluates rho w g v ->v<>0 ->
  tagged_tree_result pred nl impl rho w n a Q ->tagged_tree_result pred nl impl rho w n(TConditional g a b)Q.
Proof.
  intros Eval NZ[Safe All]; split.
  - exists v; split; [exact Eval|]. split; [auto|intro Eq; contradiction].
  - intros after Run; inversion Run; subst; [apply All; assumption|].
    assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma tagged_tree_result_if_false pred nl impl rho w n g a b Q : cevaluates rho w g 0 ->
  tagged_tree_result pred nl impl rho w n b Q ->tagged_tree_result pred nl impl rho w n(TConditional g a b)Q.
Proof.
  intros Eval[Safe All]; split.
  - exists 0; split; [exact Eval|]. split; [intro NZ; contradiction|auto].
  - intros after Run; inversion Run; subst; [|apply All; assumption].
    assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.

Theorem exec_tagged_tree_sound p : forall nl impl cert check wu cu du lu specs code config s w rho n log Q final demand checker,
  tagged_tree_interfaces nl cert check wu cu du lu specs impl demand checker ->
  tagged_tree_resources (recursive_read_predicates canonical table nl) nl specs impl check config p ->
  models (recursive_read_predicates canonical table nl) nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(tagged_tree_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s p n log Q=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  tagged_tree_result (recursive_read_predicates canonical table nl) nl impl rho w n p Q.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv guard body IH|loc lhs rhs select upd];
    intros nl impl cert check wu cu du lu specs code config s w rho n log Q final demand checker Interfaces Resources Model Wf Bound Bp Fin Keep Run Valid;
    cbn[exec_tagged_tree tagged_tree_vars]in Run,Bp; cbn[tagged_tree_resources]in Resources.
  - destruct(@exec_partitioned_program_sound fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
      (tagged_tree_base_interfaces Interfaces)Model Wf Bound Bp Keep Run Valid)as[Safe All].
    split; [exact Safe|]. intros after Actual; inversion Actual; subst; apply All; assumption.
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Ba Bb].
    destruct(IHa nl impl cert check wu cu du lu specs code config s w rho n log
      (fun next out ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config out b next ll Q)final demand checker
      Interfaces Ra Model Wf Bound Ba Fin
      ltac:(intros next st ll v Member; apply exec_tagged_tree_keeps_log; assumption)Run Valid)as[SafeA AllA].
    assert(forall middle,tagged_tree_runs impl rho w a middle ->tagged_tree_result (recursive_read_predicates canonical table nl) nl impl rho middle n b Q)as Rest.
    { intros middle Actual; destruct(AllA middle Actual)as[rho1[next[out[ll[lf[Agree[Le[Model1[Wf1[Bound1[Next[Vl Vf]]]]]]]]]]]].
      apply(@tagged_tree_result_rebase specs (recursive_read_predicates canonical table nl) nl impl rho rho1 middle n next b Q Agree Le Bb).
      eapply IHb; try eassumption.
      - exact(@below_mono n next _ Le Bb).
      - eapply tagged_tree_finite; [exact(tagged_tree_finite_calls Interfaces)|exact Actual|exact Fin]. }
    split; [split; [exact SafeA|intros middle Actual; exact(proj1(Rest middle Actual))]|].
    intros after Actual; inversion Actual; subst; eapply(proj2(Rest _ H2)); eauto.
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Bg Bp]; apply below_app in Bp as[Ba Bb].
    set(Kg:=fun out:answer=>BranchCPS.branch check(output_state out)(truthy(output_value out))
      (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st a(next_symbol out)ll Q)
      (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st b(next_symbol out)ll Q)(output_log out))in *.
    assert(kont_keeps_log Kg)as Gkeep.
    { intros out v Member; apply branch_keeps_log; try exact Member;
        intros st ll vc H; apply exec_tagged_tree_keeps_log; assumption. }
    destruct(@ceval_sound_wf g (recursive_read_predicates canonical table nl) nl rho Executing check s w n log Kg final
      (source_program_solver(tagged_tree_base_interfaces Interfaces))Model Wf Bound Bg ltac:(discriminate)Gkeep Run Valid)
      as[rho1[guard[fg[Agree[Le[B1[Bt[M1[W1[Eval[Branch Vg]]]]]]]]]]].
    unfold Kg in Branch; destruct(Nat.eq_dec(denote rho1(output_value guard))0)as[Zero|NZ].
    + assert(~prop_meaning(truthy(output_value guard))rho1)as FalseGuard by(cbn; tauto).
      destruct(@branch_false_sound (recursive_read_predicates canonical table nl) nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(source_program_solver(tagged_tree_base_interfaces Interfaces))M1 FalseGuard Branch Vg)
        as[ll[lf[Next[Vl Mb]]]].
      apply tagged_tree_result_if_false; [rewrite <-Zero; exact Eval|].
      apply(@tagged_tree_result_rebase specs (recursive_read_predicates canonical table nl) nl impl rho rho1 w n(next_symbol guard)b Q Agree Le Bb).
      eapply IHb; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Bb).
    + assert(preserves_log(fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q))as Fkeep.
      { intros st ll v Member; apply exec_tagged_tree_keeps_log; assumption. }
      destruct(@branch_true_sound (recursive_read_predicates canonical table nl) nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(source_program_solver(tagged_tree_base_interfaces Interfaces))M1 NZ Fkeep Branch Vg)
        as[ll[Next[Vl Ma]]].
      eapply tagged_tree_result_if_true; [exact Eval|exact NZ|].
      apply(@tagged_tree_result_rebase specs (recursive_read_predicates canonical table nl) nl impl rho rho1 w n(next_symbol guard)a Q Agree Le Ba).
      eapply IHa; try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Ba).
  - set(Declared:=update_declaration du code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n))in *.
    set(Cleanup:=fun last out ll=>scope_leave_cps (recursive_read_predicates canonical table nl) check lu code out(capture_scope loc s T n)ll(Q last))in *.
    change(exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config Declared body(S n)log Cleanup=(true,final))in Run.
    assert(forall address entered,concrete_declare w x T address entered ->
      tagged_tree_safe impl rho entered body /\forall middle,tagged_tree_runs impl rho entered body middle ->
        exists after,concrete_leave middle address T(wenv w)after /\program_post (recursive_read_predicates canonical table nl) nl rho n after Q)as Body.
    { intros address entered Actual; inversion Actual; subst entered.
      set(rhoA:=assign_symbol rho n address).
      assert(models (recursive_read_predicates canonical table nl) nl rhoA s w)as Before.
      { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
      assert(rhoA n=address)as Addr by(apply fresh_return_value).
      assert(symbolic_models (recursive_read_predicates canonical table nl) rhoA(freeze(declare_symbolic s x T n))(allocated_world w x T address))as Produced.
      { eapply declaration_symbolic_sound; [exact(@recursive_read_predicates_local canonical table nl(source_program_nl_local(tagged_tree_base_interfaces Interfaces)))|exact Before|exact H|exact Addr]. }
      assert(models (recursive_read_predicates canonical table nl) nl rhoA Declared(allocated_world w x T address))as Entered.
      { apply reattach_updated_nl; [exact Produced|]. eapply(tagged_tree_declare_sound Interfaces); [exact Before| |exact Produced].
        cbn; rewrite Addr; exact Actual. }
      assert(bounded_state(S n)Declared)as Bentered.
      { apply update_declaration_bounded; [exact(tagged_tree_declare_scoped Interfaces)|
          exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bound)|apply declare_symbolic_bounded,Bound|intros z[<-|[]]; lia]. }
      destruct(IH nl impl cert check wu cu du lu specs code config Declared(allocated_world w x T address)rhoA(S n)log Cleanup final demand checker
        Interfaces Resources Entered(@declare_symbolic_wf s x T n Wf)Bentered(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bp)
        (@declaration_keeps_finiteness w x T address Fin)
        ltac:(intros last out ll v Member; apply scope_leave_keeps_log; [apply Keep|exact Member])Run Valid)as[Safe All].
      split.
      - apply(@tagged_tree_safe_agree body specs impl rhoA rho); [intros z Member; apply fresh_return_agrees,Bp,Member|exact Safe].
      - intros middle BodyRun.
        assert(tagged_tree_runs impl rhoA(allocated_world w x T address)body middle)as RunA.
        { eapply(@tagged_tree_runs_agree specs impl rho rhoA); [exact BodyRun|]. intros z Member; symmetry; apply fresh_return_agrees,Bp,Member. }
        destruct(All middle RunA)as[rhoB[last[out[ll[lf[Agree[Le[Mout[Wout[Bout[Exit[Vl Vf]]]]]]]]]]]].
        pose proof(@capture_scope_matches (recursive_read_predicates canonical table nl) nl rho s w loc T n address Model Bound)as Capture.
        pose proof(@capture_scope_bounded s loc T n Bound)as CapBound.
        pose proof(@token_matches_rebase rhoA rhoB(capture_scope loc s T n)(ScopeToken address T(wenv w))
          (bounded_agreement CapBound Agree)Capture)as[Address[Ty Saved]].
        cbn in Address,Ty,Saved.
        pose proof(@below_mono(S n)last _ Le CapBound)as MetaBound; apply below_app in MetaBound as[Ba Bg].
        destruct(@scope_leave_cps_sound (recursive_read_predicates canonical table nl) nl rhoB check lu code out middle(capture_scope loc s T n)(wenv w)last ll(Q last)lf
          (source_program_solver(tagged_tree_base_interfaces Interfaces))(@recursive_read_predicates_local canonical table nl(source_program_nl_local(tagged_tree_base_interfaces Interfaces)))
          (tagged_tree_leave_sound Interfaces)(tagged_tree_leave_scoped Interfaces)Mout Wout Bout Ba Bg Saved(Keep last)Exit Vf)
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
    eapply checked_tagged_tree_while; [exact Interfaces| | |exact Model|exact Wf|exact Bound|exact Fin|exact Bp|exact Keep|exact Run|exact Valid].
    + apply Rloop; assumption.
    + intros st before valuation next logs K last M W B Vars F Kkeep Checked Accepted.
      eapply IH; eassumption.
  - destruct Resources as[Select Scoped]; apply below_app in Bp as[Bl Br].
    destruct(@exec_rewrite_sound (recursive_read_predicates canonical table nl) nl rho cert check upd code loc s lhs rhs(select s[]n)n log Q final w
      (source_program_solver(tagged_tree_base_interfaces Interfaces))(source_program_policy(tagged_tree_base_interfaces Interfaces))Scoped
      Model Wf Bound Bl Br (Select s[]n Bound ltac:(intros z H; contradiction)) Keep Run Valid)as[Consumed Post].
    split; [exact I|]. intros after Actual; inversion Actual; subst; exact Post.

Qed.


Theorem checked_tagged_tree_sound p nl impl cert check wu cu du lu specs code config s w rho n log Q final demand declaration_checker checker :
 tagged_tree_interfaces nl cert check wu cu du lu specs impl demand declaration_checker ->
 tagged_tree_resources(recursive_read_predicates canonical table nl)nl specs impl check config p ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(tagged_tree_vars specs p) ->finite_world w ->
 (forall next,preserves_log(Q next)) ->
 exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s p n log Q=(true,final) ->forallb checker final=true ->
 tagged_tree_result(recursive_read_predicates canonical table nl)nl impl rho w n p Q /\
 forall after,tagged_tree_runs impl rho w p after ->finite_world after.
Proof.
 intros Interfaces Resources Checker Model Wf Bound Vars Fin Keep Run Accepted; split.
 - eapply exec_tagged_tree_sound; try eassumption; eapply accepted_log_valid; eauto.
 - intros after Actual; eapply tagged_tree_finite; [exact(tagged_tree_finite_calls Interfaces)|exact Actual|exact Fin].
Qed.

End TaggedTreeSoundness.
