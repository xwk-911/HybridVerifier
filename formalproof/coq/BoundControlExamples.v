From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume Consolidate
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ResourceProduction MemoryFrame
  Expand ExpandProduce ElaborationClosure ElaborationInterface ControlExpansion ControlElaboration Rebinding BoundControl BoundExpression HybridContracts
  CallArguments SourceExamples ExpandExamples.
Import ListNotations.

(* Compile once with parameter 0, and no program heap in the compiler context.
   The same artifact is used at both boundaries. It does not cache a local p. *)
Definition template_read := CAtom(EBinary eq_value(ERead(EValue(Sym 0))0)(ERead(EValue(Sym 0))0)).
Definition template_paths := expand_control no_solver empty_expand_entry template_read 1.
Definition template_out := PathExpansion
  (Expansion(Binary eq_value(Sym 1)(Sym 1))2[Storage(Cell(Sym 0)0(Some(Sym 1)))]) [].
Example template_exact : template_paths=[template_out].
Proof. reflexivity. Qed.
Lemma template_scoped : Forall(fun p=>expansion_scoped 1(assertion_path p))template_paths.
Proof. apply control_expansion_scoped; [intros x H; contradiction|intros x [<-|[<-|[]]]; lia]. Qed.
Example rebound_exact a : rebound_control 1 template_paths [a]=
  QOr (QExists(QSep(QAtom(QData(QFree a)0(Some(QBound 0))))
    (QAtom(QRelation nonzero_values[QBinary eq_value(QBound 0)(QBound 0)])))) false_formula.
Proof. reflexivity. Qed.
Lemma rebound_at_address rho a m p :
  formula_meaning no_pred rho [] (rebound_control 1 template_paths[a])m p <->
  exists v, data_at(denote rho a)0 v m p.
Proof.
  rewrite rebound_exact; cbn; unfold sl_or,sl_exists,sep,pure; split.
  - intros [[v [pc [pe [D [J [Cell [True Empty]]]]]]]|[F _]]; [|contradiction].
    exists v; destruct Cell as [NZ [Value Own]]; split; [exact NZ|]. split; [exact Value|].
    intro b; split.
    + intro H; destruct (proj1(J b)H) as [Hc|He]; [apply Own; exact Hc|exfalso; apply(Empty b He)].
    + intro H; apply J; left; apply Own; exact H.
  - intros [v [NZ [Value Own]]]; left; exists v,p,(fun _=>False).
    split; [intros b H F; contradiction|]. split; [intro b; tauto|].
    split; [split; [exact NZ|split; [exact Value|exact Own]]|]. split; [unfold eq_value; rewrite Nat.eqb_refl; discriminate|intros b F; contradiction].
Qed.

Definition moving_memory value : memory := fun a=>if Nat.eq_dec a 1 then Some(0,Some value)
  else if Nat.eq_dec a 3 then Some(0,Some 11) else None.
Definition moving_world value := World(moving_memory value)(fun a=>a=1 \/ a=3)(fun x=>if Nat.eq_dec x 0 then Some 1 else None).
Definition moving_state value := State(Snapshot true []
  [Storage(Cell(Lit 1)0(Some(Lit value)));Storage(Cell(Lit 3)0(Some(Lit 11)))] [] [(0,Lit 1)] [])[].
Lemma moving_model value : models no_pred read_nl zero_rho(moving_state value)(moving_world value).
Proof.
  split.
  - exists(fun a=>a=1 \/ a=3); split; [intros a H; exact H|].
    exists(fun a=>a=1),(fun a=>a=3); split; [intros a A B; congruence|].
    split; [intro a; reflexivity|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + exists(fun a=>a=3),(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; tauto|]. split.
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
      * intros a F; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Example actual_pointer_write : concrete_write(moving_world 2)1 0 3(written_world(moving_world 2)1 0 3).
Proof. econstructor; [left; reflexivity|discriminate|reflexivity]. Qed.
Lemma pointer_write_memory a : wmem(written_world(moving_world 2)1 0 3)a=moving_memory 3 a.
Proof. unfold written_world,moving_world,moving_memory,write; cbn; destruct(Nat.eq_dec a 1); reflexivity. Qed.
Lemma current_template_holds : formula_meaning no_pred zero_rho [] (rebound_control 1 template_paths[Lit 3])
  (wmem(moving_world 3))(fun a=>a=3).
Proof. apply rebound_at_address; exists 11; split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. Qed.
Theorem stale_binding_is_wrong p : ~formula_meaning no_pred zero_rho [] (rebound_control 1 template_paths[Lit 2])
  (wmem(moving_world 3))p.
Proof. rewrite rebound_at_address; intros [v [NZ [Value Own]]]; discriminate. Qed.
Example argument_binding_keeps_existential_separate : rebound_control 1 template_paths[Sym 7]=
  QOr (QExists(QSep(QAtom(QData(QFree(Sym 7))0(Some(QBound 0))))
    (QAtom(QRelation nonzero_values[QBinary eq_value(QBound 0)(QBound 0)])))) false_formula.
Proof. reflexivity. Qed.

Definition local_args := [CAtom(ELocal 0 0)].
Definition binding_vc := HVC 0(freeze(moving_state 3))(read_access(Lit 1)0).
Definition binding_state := add_optimistic(State(freeze(moving_state 3))[binding_vc])(Lit 1)0(Sym 0).
Example actual_current_argument(K : arguments_kont) :
  eval_arguments no_solver(moving_state 3)local_args 0 [] K=K binding_state[Sym 0]1[binding_vc].
Proof. reflexivity. Qed.
Lemma binding_vc_valid : vc_valid no_pred read_nl binding_vc.
Proof.
  intros rho w Model.
  pose proof(@snapshot_resource_holds no_pred read_nl rho(freeze(moving_state 3))w
    (Storage(Cell(Lit 1)0(Some(Lit 3))))Model(or_introl(or_introl eq_refl))) as R.
  pose proof(@storage_holds_cell no_pred rho w(Cell(Lit 1)0(Some(Lit 3)))R) as [Own [NZ Value]].
  split; [exact Own|]. split; [exact NZ|exists 3; exact Value].
Qed.
Lemma binding_value rho w st : models no_pred read_nl rho st w ->
  In (Storage(Cell(Lit 1)0(Some(Lit 3))))(h(freeze st)) ->
  In (Storage(Cell(Lit 1)0(Some(Sym 0))))(hopt(freeze st)) -> rho 0=3.
Proof.
  intros Model H O.
  pose proof(@snapshot_resource_holds no_pred read_nl rho(freeze st)w _ Model(or_introl H)) as HR.
  pose proof(@snapshot_resource_holds no_pred read_nl rho(freeze st)w _ Model(or_intror O)) as OR.
  pose proof(@storage_holds_cell no_pred rho w _ HR) as [_ [_ HV]].
  pose proof(@storage_holds_cell no_pred rho w _ OR) as [_ [_ OV]].
  cbn in HV,OV; congruence.
Qed.
Lemma bound_target rho w st : models no_pred read_nl rho st w ->
  In (Storage(Cell(Lit 1)0(Some(Lit 3))))(h(freeze st)) ->
  In (Storage(Cell(Lit 1)0(Some(Sym 0))))(hopt(freeze st)) ->
  In (Storage(Cell(Lit 3)0(Some(Lit 11))))(h(freeze st)) ->
  holds_in(data_at(rho 0)0 11)w.
Proof.
  intros Model H O Target; rewrite(@binding_value rho w st Model H O).
  exact(@snapshot_resource_holds no_pred read_nl rho(freeze st)w _ Model(or_introl Target)).
Qed.
Definition bind_plan := PlanLeft(PlanWitness(QFree(Lit 11))(PlanSep PlanAtom PlanAtom)).
Definition bind_select (s : state)(args : list term)(n : nat) := bind_plan.
Definition bound_pure := sprop_relation nonzero_values[Binary eq_value(Lit 11)(Lit 11)].
Definition bound_cell := Storage(Cell(Sym 0)0(Some(Lit 11))).
Definition bound_chosen := FSequence(FSpine(CResource bound_cell))(FSpine(CPure bound_pure)).
Definition bound_formula := rebound_control 1 template_paths[Sym 0].
Definition bound_log := [HVC 0(freeze(consolidate binding_state))(fun rho _=>prop_meaning bound_pure rho);
  HVC 0(freeze(consolidate binding_state))(cell_goal no_pred(Cell(Sym 0)0(Some(Lit 11))));
  HVC 0(freeze binding_state)(control_goal no_pred bound_chosen);
  HVC 0(freeze binding_state)(assertion_goal no_pred bound_formula);binding_vc].
Example actual_current_consumption :
  consume_control_arguments no_pred(fun _ _=>false)no_solver(moving_state 3)1 template_paths local_args bind_select 0 [](fun _=>pass_arm)
    =(true,bound_log).
Proof. reflexivity. Qed.
Lemma bound_log_valid : log_valid no_pred read_nl bound_log.
Proof.
  constructor; [intros rho w M; discriminate|]. constructor.
  - intros rho w M; apply(@bound_target rho w(consolidate binding_state)M); cbn; auto.
  - constructor.
    + intros rho w M; destruct(@bound_target rho w binding_state M ltac:(left; reflexivity)
        ltac:(left; reflexivity)ltac:(right; left; reflexivity)) as [p [Sub Cell]].
      exists p; split; [exact Sub|]. exists p,(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; tauto|]. split; [exact Cell|]. split; [discriminate|intros a F; contradiction].
    + constructor.
      * intros rho w M; destruct(@bound_target rho w binding_state M ltac:(left; reflexivity)
          ltac:(left; reflexivity)ltac:(right; left; reflexivity)) as [p [Sub Cell]].
        exists p; split; [exact Sub|]. apply rebound_at_address; exists 11; exact Cell.
      * constructor; [exact binding_vc_valid|constructor].
Qed.
Theorem actual_local_rebinding_sound : exists rho' args next pc out ll lf,
  agrees_below 0 zero_rho rho' /\ 0<=next /\ below next(terms_vars args) /\ 1=length args /\
  arguments_evaluate zero_rho(moving_world 3)local_args(terms_denote rho' args) /\ subperm pc(wperm(moving_world 3)) /\
  control_meaning no_pred(parameter_valuation rho' args)1 template_paths(wmem(moving_world 3))pc /\
  symbolic_models no_pred rho'(freeze out)(transfer(moving_world 3)pc) /\ heap_wf(freeze out) /\
  pass_arm out ll=(true,lf) /\ log_valid no_pred read_nl ll /\ log_valid no_pred read_nl lf.
Proof.
  eapply(@consume_control_arguments_sound no_pred read_nl zero_rho(fun _ _=>false)no_solver(moving_state 3)(moving_world 3)
    1 template_paths local_args bind_select 0 [](fun _=>pass_arm)bound_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - apply moving_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact template_scoped.
  - intros next st log v H; exact H.
  - exact actual_current_consumption.
  - exact bound_log_valid.
Qed.

Example arity_error_does_not_fall_back : consume_rebound_control no_pred(fun _ _=>false)no_solver(moving_state 3)
  1 template_paths [] bind_plan [] pass_arm=(false,[]).
Proof. reflexivity. Qed.

Theorem current_parameter_expression_evaluates : exists v,
  cevaluates zero_rho(moving_world 3)(rebind_cexpr[Lit 3]template_read)v /\ v<>0.
Proof.
  eapply(@rebound_compilation_evaluates no_pred read_nl zero_rho no_solver 1 template_read[Lit 3](moving_world 3)(fun a=>a=3)).
  - exact no_solver_sound.
  - intros x [<-|[<-|[]]]; lia.
  - exact current_template_holds.
  - intros a H; right; exact H.
Qed.
Example nl_binding_uses_current_argument :
  rebind_hybrid[Lit 3](WithNL(NLAtom 0[Sym 0])(closed_control 1 template_paths))=
  WithNL(NLAtom 0[Lit 3])(rebound_control 1 template_paths[Lit 3]).
Proof. reflexivity. Qed.
Example actual_current_production :
  produce_rebound_control no_solver parameter_context 1 template_paths[Lit 3]0[](fun _=>pass_arm)=(true,[]).
Proof. reflexivity. Qed.
Theorem current_production_sound : 1=length[Lit 3] /\ exists rho' next out pout ll lf,
  agrees_below 0 zero_rho rho' /\ 0<=next /\ bounded_state next out /\ models no_pred read_nl rho' out(moving_world 3) /\
  heap_wf(freeze out) /\ heap_meaning no_pred rho'(h(freeze out))(wmem(moving_world 3))pout /\
  joins(fun _=>False)(fun a=>a=3)pout /\ pass_arm out ll=(true,lf) /\
  log_valid no_pred read_nl ll /\ log_valid no_pred read_nl lf.
Proof.
  eapply(@produce_rebound_sound no_pred read_nl zero_rho no_solver parameter_context(moving_world 3)
    1 template_paths[Lit 3]0(fun _=>False)(fun a=>a=3)[](fun _=>pass_arm)[]).
  - exact no_solver_sound.
  - apply parameter_context_models.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact template_scoped.
  - intros a H; contradiction.
  - intros a H; contradiction.
  - apply (@rebound_control_meaning no_pred zero_rho 1 template_paths[Lit 3] _ _ template_scoped); exact current_template_holds.
  - intros a H; right; exact H.
  - intros a H F; contradiction.
  - intros next out log v H; exact H.
  - exact actual_current_production.
  - constructor.
Qed.
