From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec HybridContracts HybridProgram
  Havoc HavocExit TracedLoopExit DeclarationCPS RecursiveLoopPrefixes StructuredProgram StructuredEffects
  EffectAnalysis FootprintFrames StructuredAnalysis StructuredFootprints ResidualLayout StructuredLoopSoundness StructuredComposition ResourceRewrite.
Import ListNotations.
Set Implicit Arguments.
Lemma discard_all_resources hs : filter(fun _:resource=>false)hs=[].
Proof. induction hs; cbn; auto. Qed.

(* Complete mixed invariants which retain no private frame have a resource
   certificate for ANY body. This follows from the actual consume layout,
   not an assumption that its resulting heap happened to be empty. *)
Theorem discarding_loop_certificate pred nl specs impl check config rho s w n loc atom f guard body :
  selector_scoped(loop_select(config loc s)) ->
  loop_keep_body(config loc s)=(fun _=>false) ->loop_keep_consume(config loc s)=(fun _=>false) ->
  loop_modified(config loc s)=select_havoc check s(structured_write_hints body) ->
  loop_resource_certificate pred nl specs impl check config rho s w n loc(WithNL atom f)guard body.
Proof.
  intros Select BodyKeep ConsumeKeep Modified; constructor; [exact Select|exact Modified| |].
  - exists(fun _=>False); split; [intros a F; contradiction|]. rewrite BodyKeep,discard_all_resources; intros a F; contradiction.
  - intros rho1 next consumed residual count after Agree Le Model Wf Bound Layout Prefix Guard Cut.
    rewrite ConsumeKeep in Layout; destruct(@discarded_hybrid_layout atom f residual Layout)as[Empty OptEmpty].
    exists(fun _=>False); split; [intros a F; contradiction|]. split.
    + rewrite Empty; intros a F; contradiction.
    + split.
      * intros r Member; unfold surviving_cache,havoc_exit_base in Member; cbn in Member; rewrite OptEmpty in Member; contradiction.
      * intros pc Sub Inv a Own F; contradiction.
Qed.
Definition discarding_configuration check select(body_at:nat->structured_statement) : loop_configuration := fun loc s=>
  LoopConfig(fun _=>false)(fun _=>false)(select_havoc check s(structured_write_hints(body_at loc)))select.
Fixpoint discarding_source(body_at:nat->structured_statement)p : Prop := match p with
  | SProgram _=>True
  | SSequence a b | SConditional _ a b=>discarding_source body_at a /\discarding_source body_at b
  | SLocal _ _ _ body=>discarding_source body_at body
  | SWhile loc inv _ body=>(exists atom f,inv=WithNL atom f) /\body_at loc=body /\discarding_source body_at body
  | SRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Theorem discarding_source_resources p : forall pred nl specs impl check select body_at,
  selector_scoped select ->discarding_source body_at p ->
  structured_resources pred nl specs impl check(discarding_configuration check select body_at)p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv guard body IH|loc lhs rhs choose upd];
    intros pred nl specs impl check select body_at Select Source; cbn in Source|-*.
  - exact I.
  - split; [apply IHa|apply IHb]; tauto.
  - split; [apply IHa|apply IHb]; tauto.
  - apply IH; assumption.
  - destruct Source as[[atom[f ->]][Lookup Body]]; split; [apply IH; assumption|].
    intros s w rho n Model Wf Bound Bp Fin; apply discarding_loop_certificate; try reflexivity; [exact Select|].
    cbn; rewrite Lookup; reflexivity.
  - exact Source.
Qed.
