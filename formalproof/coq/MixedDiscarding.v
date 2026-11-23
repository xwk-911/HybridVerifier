From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame ProgramExec SourceCall
  HybridContracts Havoc HavocExit DeclarationCPS LoopPrefixes RecursiveLoopPrefixes StructuredProgram ResourceRewrite
  MixedAssertions MixedContractKinds MixedConsumeTagged MixedProgram MixedLoopRules MixedLoopPrefixes MixedLoopLayout MixedTree MixedTreeSoundness.
Import ListNotations.
Set Implicit Arguments.

(* Sufficient syntax check: every satisfiable selected alternative has NL.
   Merely containing NL somewhere (e.g. phi OR NL(...)) is not sufficient. *)
Fixpoint all_branches_mixed f : bool := match f with
  | HPhi _=>false | HNL _ _ _=>true
  | HSep a b=>all_branches_mixed a || all_branches_mixed b
  | HOr a b | HIf _ a b=>all_branches_mixed a && all_branches_mixed b
  | HExists body=>all_branches_mixed body end.
Lemma all_branches_mixed_kind f : forall pred nl rho env w kind p,
  all_branches_mixed f=true ->mixed_kind_meaning pred nl rho env w f kind p ->kind=true.
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho env w kind p All Target; cbn in All,Target.
  - discriminate.
  - exact(proj1 Target).
  - apply orb_true_iff in All; destruct Target as[ka[kb[Eq[pa[pb[D[J[A B]]]]]]]].
    subst kind; apply orb_true_iff; destruct All as[Ha|Hb]; [left; eapply IHa|right; eapply IHb]; eassumption.
  - apply andb_true_iff in All as[Ha Hb]; destruct Target as[A|B]; [eapply IHa|eapply IHb]; eassumption.
  - destruct Target as[v Body]; eapply IH; eassumption.
  - apply andb_true_iff in All as[Ha Hb]; destruct(eval_qterm rho env t)as[v|]; [destruct(Nat.eqb v 0)|];
      [eapply IHb|eapply IHa|contradiction]; eassumption.
Qed.
Lemma mixed_filter_none hs : filter(fun _:resource=>false)hs=[].
Proof. induction hs; cbn; auto. Qed.
Definition mixed_discarding_configuration select : loop_configuration := fun _ _=>
  LoopConfig(fun _=>false)(fun _=>false)(fun _=>false)select.
Lemma mixed_prefix_environment impl rho guard body w count after : calls_preserve_environment impl ->
  body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard w count after ->wenv after=wenv w.
Proof.
  intros Calls Prefix; induction Prefix; [reflexivity|].
  rewrite(@mixed_tree_environment impl rho before body after Calls H1); exact IHPrefix.
Qed.
Theorem mixed_discarding_loop_resources pred nl impl check select rho s w n loc inv guard body :
  selector_scoped select ->calls_preserve_environment impl ->all_branches_mixed inv=true ->
  models pred nl rho s w ->bounded_state n s ->
  mixed_loop_resources pred nl impl check(mixed_discarding_configuration select)rho s w n loc inv guard body.
Proof.
  intros Select Calls All Model Bound; constructor; [exact Select| |].
  - intros count reached Prefix.
    unfold seed_realizes; eapply(@loop_seed_sound(fun _=>false)(fun _=>false)pred nl rho s n reached(fun _=>False)).
    + exact Bound.
    + intros a F; contradiction.
    + rewrite mixed_filter_none; intros a F; contradiction.
    + rewrite(@mixed_prefix_environment impl rho guard body w count reached Calls Prefix); exact(proj1(proj2(proj2 Model))).
    + exact(proj1(proj2(proj2(proj2 Model)))).
  - intros rho1 next pc kind residual count after Agree Le Sub Inv Residual Wr Br Layout Prefix Guard Cut.
    assert(kind=true)as Kind by(eapply all_branches_mixed_kind; eassumption).
    destruct(mixed_discarded_layout(Layout Kind))as[Empty Opt].
    intros pc' Subc InvAfter; exists(fun _=>False); split.
    + destruct Residual as[H[O[E P]]]; split.
      * exists(fun _=>False); split; intros a F; contradiction.
      * split.
        -- unfold havoc_exit_base; cbn; rewrite Opt; constructor.
        -- split.
           ++ rewrite(@mixed_prefix_environment impl rho guard body w count after Calls Prefix); exact E.
           ++ split; [exact P|constructor].
    + split; [rewrite Empty; intros a F; contradiction|].
      split; [intros a F; contradiction|intros a Own F; contradiction].
Qed.
Fixpoint mixed_discarding_source p : Prop := match p with
  | MProgram _=>True
  | MSequence a b | MConditional _ a b=>mixed_discarding_source a /\mixed_discarding_source b
  | MLocal _ _ _ body=>mixed_discarding_source body
  | MWhile _ inv _ body=>all_branches_mixed inv=true /\mixed_discarding_source body
  | MRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Theorem mixed_discarding_resources p : forall pred nl specs impl check select,
  selector_scoped select ->calls_preserve_environment impl ->mixed_discarding_source p ->
  mixed_tree_resources pred nl specs impl check(mixed_discarding_configuration select)p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd];
    intros pred nl specs impl check select Select Calls Source; cbn in Source|-*.
  - exact I.
  - split; [apply IHa|apply IHb]; tauto.
  - split; [apply IHa|apply IHb]; tauto.
  - apply IH; assumption.
  - destruct Source as[All Rest]; split; [apply IH; assumption|].
    intros s w rho n Model Wf Bound Bp Fin; apply mixed_discarding_loop_resources; assumption.
  - exact Source.
Qed.
