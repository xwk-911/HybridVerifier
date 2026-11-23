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
From HybridQCP Require Import TaggedSourceTreeSoundness TaggedSourceTreeEffects PartitionedSourcePreconditions.
Lemma tagged_ready_rebase pred nl specs impl rho rho1 w n p :
 agrees_below n rho rho1 ->below n(tagged_tree_vars specs p) ->
 tagged_tree_calls_ready pred nl specs impl rho1 w p ->tagged_tree_calls_ready pred nl specs impl rho w p.
Proof. intros Agree Bound Ready; eapply tagged_tree_calls_ready_agree; [|exact Ready]. intros z H; apply Agree,Bound,H. Qed.
Lemma tagged_ready_if_true pred nl specs impl rho w g a b v :
 cevaluates rho w g v ->v<>0 ->tagged_tree_calls_ready pred nl specs impl rho w a ->
 tagged_tree_calls_ready pred nl specs impl rho w(TConditional g a b).
Proof.
 intros Eval NZ Ready u Actual; assert(u=v)by(eapply cevaluates_deterministic; eauto); subst u; split; [auto|intros Z; contradiction].
Qed.
Lemma tagged_ready_if_false pred nl specs impl rho w g a b :
 cevaluates rho w g 0 ->tagged_tree_calls_ready pred nl specs impl rho w b ->
 tagged_tree_calls_ready pred nl specs impl rho w(TConditional g a b).
Proof.
 intros Eval Ready u Actual; assert(u=0)by(eapply cevaluates_deterministic; eauto); subst u; split; [intros NZ; contradiction|auto].
Qed.
Section Ready.
Variable fuel:nat.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Theorem checked_tagged_tree_while_ready nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final demand checker :
 tagged_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_loop_resources(recursive_read_predicates canonical table nl)nl impl check config rho s w n loc inv guard body ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 (tagged_tree_vars specs body)(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body)(fun rho w after=>tagged_tree_runs impl rho w body after) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
 exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s(TWhile loc inv guard body)n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_tree_calls_ready(recursive_read_predicates canonical table nl)nl specs impl rho w(TWhile loc inv guard body).
Proof.
 intros Interfaces[Seeds ExitScope]Body Model Wf Bound Fin Bp Keep Run Valid.
 pose proof(tagged_tree_base_interfaces Interfaces)as Base.
 pose proof Base as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Selectors].
 cbn[tagged_tree_vars]in Bp; apply below_app in Bp as[Bi Bp]; apply below_app in Bp as[Bg Bb].
 assert(body_keeps_log(fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K))as Log.
 { intros st next ll K KK v H; apply exec_tagged_tree_keeps_log; assumption. }
 assert(forall next,preserves_log(fun out ll=>tagged_reconstruct_loop_exit fuel canonical check table nl(tagged_modified(config loc s))out inv guard next ll Q))as ExitKeep.
 { intros next out ll v H; apply tagged_reconstruct_loop_exit_keeps; assumption. }
 pose proof(@tagged_source_prefixes_with fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho cert(tagged_keep_body(config loc s))(tagged_keep_consume(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 (tagged_tree_vars specs body)(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body)(fun rho w after=>tagged_tree_runs impl rho w body after)
 s w inv guard n log _ final Policy Log Body(tagged_tree_ready_safe_agrees _ _ _ _ _)
 ltac:(intros before after F Actual; exact(@tagged_tree_finite impl rho before body after(tagged_tree_finite_calls Interfaces)Actual F))
 Model Wf Bound Fin Bb Bi Bg ExitKeep Seeds Run Valid)as Prefixes.
 intros count reached Prefix value Eval NZ; exact(proj2(proj2(Prefixes count reached Prefix)value Eval NZ)).
Qed.

Theorem exec_tagged_tree_calls_ready p : forall nl impl cert check wu cu du lu specs code config s w rho n log Q final demand checker,
  tagged_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
  tagged_tree_resources (recursive_read_predicates canonical table nl) nl specs impl check config p ->
  models (recursive_read_predicates canonical table nl) nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(tagged_tree_vars specs p) ->finite_world w ->
  (forall next,preserves_log(Q next)) ->
  exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s p n log Q=(true,final) ->log_valid (recursive_read_predicates canonical table nl) nl final ->
  tagged_tree_calls_ready (recursive_read_predicates canonical table nl) nl specs impl rho w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv guard body IH|loc lhs rhs select upd];
    intros nl impl cert check wu cu du lu specs code config s w rho n log Q final demand checker Interfaces Resources Model Wf Bound Bp Fin Keep Run Valid;
    cbn[exec_tagged_tree tagged_tree_vars]in Run,Bp; cbn[tagged_tree_resources]in Resources.
  - exact(@exec_partitioned_calls_ready fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
      (tagged_tree_base_interfaces Interfaces)Model Wf Bound Bp Keep Run Valid).
  - destruct Resources as[Ra Rb]; apply below_app in Bp as[Ba Bb].
    assert(forall next,preserves_log(fun out ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config out b next ll Q))as Kkeep.
    { intros next st ll v Member; apply exec_tagged_tree_keeps_log; assumption. }
    split.
    + exact(IHa nl impl cert check wu cu du lu specs code config s w rho n log _ final demand checker
      Interfaces Ra Model Wf Bound Ba Fin Kkeep Run Valid).
    + intros middle Actual.
      destruct(@exec_tagged_tree_sound fuel canonical table a nl impl cert check wu cu du lu specs code config s w rho n log _ final demand checker
        Interfaces Ra Model Wf Bound Ba Fin Kkeep Run Valid)as[Safe All].
      destruct(All middle Actual)as[rho1[next[out[ll[lf[Agree[Le[Model1[Wf1[Bound1[Next[Vl Vf]]]]]]]]]]]].
      apply(@tagged_ready_rebase (recursive_read_predicates canonical table nl) nl specs impl rho rho1 middle n b Agree Bb).
      eapply IHb; try eassumption.
      * exact(@below_mono n next _ Le Bb).
      * eapply tagged_tree_finite; [exact(tagged_tree_finite_calls Interfaces)|exact Actual|exact Fin].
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
      apply tagged_ready_if_false; [rewrite <-Zero; exact Eval|].
      apply(@tagged_ready_rebase (recursive_read_predicates canonical table nl) nl specs impl rho rho1 w n b Agree Bb).
      eapply (IHb nl impl cert check wu cu du lu specs code config _ w rho1(next_symbol guard)ll Q lf demand checker); try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Bb).
    + assert(preserves_log(fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q))as Fkeep.
      { intros st ll v Member; apply exec_tagged_tree_keeps_log; assumption. }
      destruct(@branch_true_sound (recursive_read_predicates canonical table nl) nl rho1(output_state guard)w check(truthy(output_value guard))
        (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st a(next_symbol guard)ll Q)
        (fun st ll=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st b(next_symbol guard)ll Q)
        (output_log guard)fg(source_program_solver(tagged_tree_base_interfaces Interfaces))M1 NZ Fkeep Branch Vg)
        as[ll[Next[Vl Ma]]].
      eapply tagged_ready_if_true; [exact Eval|exact NZ|].
      apply(@tagged_ready_rebase (recursive_read_predicates canonical table nl) nl specs impl rho rho1 w n a Agree Ba).
      eapply (IHa nl impl cert check wu cu du lu specs code config _ w rho1(next_symbol guard)(output_log guard)Q ll demand checker); try eassumption.
      * apply assume_bounded; [exact B1|apply truthy_bounded; exact Bt].
      * exact(@below_mono n(next_symbol guard)_ Le Ba).
  - set(Declared:=update_declaration du code s(DeclarationEvent loc x T(Sym n))(declare_symbolic s x T n))in *.
    set(Cleanup:=fun last out ll=>scope_leave_cps (recursive_read_predicates canonical table nl) check lu code out(capture_scope loc s T n)ll(Q last))in *.
    change(exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config Declared body(S n)log Cleanup=(true,final))in Run.
    intros address entered Actual; inversion Actual; subst entered.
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
      pose proof(IH nl impl cert check wu cu du lu specs code config Declared(allocated_world w x T address)rhoA(S n)log Cleanup final demand checker
        Interfaces Resources Entered(@declare_symbolic_wf s x T n Wf)Bentered(@below_mono n(S n)_(Nat.le_succ_diag_r n)Bp)
        (@declaration_keeps_finiteness w x T address Fin)
        ltac:(intros last out ll v Member; apply scope_leave_keeps_log; [apply Keep|exact Member])Run Valid)as Ready.
      eapply tagged_tree_calls_ready_agree; [|exact Ready].
      intros z Member; apply fresh_return_agrees,Bp,Member.
  - destruct Resources as[Rbody Rloop].
    eapply checked_tagged_tree_while_ready; [exact Interfaces| | |exact Model|exact Wf|exact Bound|exact Fin|exact Bp|exact Keep|exact Run|exact Valid].
    + apply Rloop; assumption.
    + intros st before valuation next logs K last M W B Vars F Kkeep Checked Accepted.
      destruct(@exec_tagged_tree_sound fuel canonical table body nl impl cert check wu cu du lu specs code config st before valuation next logs K last demand checker
        Interfaces Rbody M W B Vars F Kkeep Checked Accepted)as[Safe All].
      split; [split; [exact Safe|eapply IH; eassumption]|exact All].
  - exact I.

Qed.



Theorem tagged_tree_ready_body p nl impl cert check wu cu du lu specs code config demand checker :
 tagged_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_resources(recursive_read_predicates canonical table nl)nl specs impl check config p ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun s n log Q=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s p n log Q)
 (tagged_tree_vars specs p)(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl p)
 (fun rho w after=>tagged_tree_runs impl rho w p after).
Proof.
 intros Interfaces Resources s w rho n log Q final Model Wf Bound Vars Fin Keep Run Valid.
 destruct(@exec_tagged_tree_sound fuel canonical table p nl impl cert check wu cu du lu specs code config s w rho n log Q final demand checker
 Interfaces Resources Model Wf Bound Vars Fin Keep Run Valid)as[Safe All].
 split; [split; [exact Safe|]|exact All].
 exact(@exec_tagged_tree_calls_ready p nl impl cert check wu cu du lu specs code config s w rho n log Q final demand checker
 Interfaces Resources Model Wf Bound Vars Fin Keep Run Valid).
Qed.
End Ready.
