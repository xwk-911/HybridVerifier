From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  PredicatePrecision Consolidate StorageConsume ConsumeSplit ConditionalConsume ResourceProduction
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders MemoryFrame WriteCPS
  ReturnCall FreshCall CallBounds TemplateCall HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall
  SourceExamples HybridContractsExamples HybridCallExamples.
Import ListNotations.
Definition parameter_nl : nl_interpretation := fun id vs w=>match id,vs with
  | 0,[a] => wperm w a /\ a<>0 /\ exists old, wmem w a=Some(0,Some old)
  | 1,[v;a] => wperm w a /\ wmem w a=Some(0,Some(S v))
  | _,_ => False end.
Definition parameter_pre := HybridTemplate (Some(0,[QBound 0])) QEmp.
Definition successor (vs : list nat) := match vs with [stored;ret]=>stored=S ret | _=>False end.
Definition parameter_post := HybridTemplate (Some(1,[QBound 0;QBound 1]))
  (QExists(QSep (QAtom(QData(QBound 2) 0 (Some(QBound 0)))) (QAtom(QRelation successor [QBound 0;QBound 1])))).
Definition outside_arguments (args : list nat) w : permission := fun a=>wperm w a /\ ~In a args.
Definition choose_bit : function_semantics := fun fn values w v middle=>fn=40 /\ exists a rest,
  values=a::rest /\ (v=0 \/ v=1) /\ concrete_write w a 0 (S v) middle.
Theorem bit_hybrid_contract : hybrid_declared_contract no_pred parameter_nl choose_bit 40 outside_arguments parameter_pre parameter_post.
Proof.
  intros rho values w pc Sub Pre.
  destruct values as [|a rest]; cbn in Pre; [contradiction|].
  destruct Pre as [[Owned [Nonzero [old Value]]] Emp].
  split.
  - exists 0,(written_world w a 0 1); split; [reflexivity|]. exists a,rest; split; [reflexivity|]. split; [left; reflexivity|].
    econstructor; eauto.
  - intros v middle [Fn [a' [rest' [Args [Bit Write]]]]]; inversion Args; subst a' rest'.
    inversion Write; subst middle; exists (fun b=>b=a); split.
    + constructor.
      * apply write_away; intros b [Own Away] Eq; apply Away; left; symmetry; exact Eq.
      * intros b [Own Away]; exact Own.
      * reflexivity.
    + split.
      * split.
        -- split; [exact Owned|]. cbn; unfold write; destruct (Nat.eq_dec a a); congruence.
        -- exists (S v); exists (fun b=>b=a),(fun _=>False); split; [intros b Hb F; contradiction|].
           split; [intro b; cbn; tauto|]. split.
           ++ split; [exact Nonzero|]. split.
              ** cbn; unfold write; destruct (Nat.eq_dec a a); congruence.
              ** intro b; reflexivity.
           ++ split; [reflexivity|intros b F; contradiction].
      * split; [intros b ->; exact Owned|]. intros b Eq [Own Away]; apply Away; left; symmetry; exact Eq.
Qed.
Definition instantiated_pre := WithNL(NLAtom 0 [Lit 2]) QEmp.
Definition instantiated_post := WithNL(NLAtom 1 [Sym 0;Lit 2])
  (QExists(QSep (QAtom(QData(QFree(Lit 2)) 0 (Some(QBound 0))))
    (QAtom(QRelation successor [QBound 0;QFree(Sym 0)])))).
Example nl_and_symbolic_return_instantiated_together :
  instantiate_hybrid [Sym 0;Lit 2] parameter_post=Some instantiated_post.
Proof. reflexivity. Qed.
Definition parameter_emp_control := HVC 0 (freeze hybrid_entry) (control_goal no_pred(FSpine CEmp)).
Definition parameter_emp_formula := HVC 0 (freeze hybrid_entry) (assertion_goal no_pred QEmp).
Definition parameter_nl_vc := HVC 0 (freeze hybrid_entry) (hybrid_goal no_pred parameter_nl instantiated_pre).
Definition parameter_pre_log := [parameter_emp_control;parameter_emp_formula;parameter_nl_vc].
Definition parameter_post_snapshot := Snapshot true [NLAtom 1 [Sym 0;Lit 2]]
  [Storage(Cell(Lit 2) 0 (Some(Sym 1)));private_cell] [] [(0,Lit 1)]
  [sprop_relation successor [Sym 1;Sym 0];sprop_not(sprop_eq(Lit 1)(Lit 2))].
Definition parameter_write_vc := HVC 0 parameter_post_snapshot (cell_goal no_pred(Cell(Lit 1) 0 None)).
Definition parameter_cached_vc := HVC 0 (freeze(consolidate(State parameter_post_snapshot []))) (cell_goal no_pred(Cell(Lit 1) 0 None)).
Definition parameter_log := parameter_cached_vc::parameter_write_vc::parameter_pre_log.
Definition parameter_output := State(Snapshot true [] [Storage(Cell(Lit 1) 0 (Some(Sym 0)))] [] [(0,Lit 1)]
  [sprop_not(sprop_eq(Lit 2)(Lit 1));sprop_relation successor [Sym 1;Sym 0];sprop_not(sprop_eq(Lit 1)(Lit 2))]) parameter_log.
Example template_call_exact_state (Q : nat -> continuation) :
  hybrid_template_call no_pred parameter_nl (fun _ _=>false) no_solver keep_private empty_call_updater 0
    hybrid_entry hybrid_entry 0 40 [Lit 2] (Lit 1) 0 0 parameter_pre PlanAtom parameter_post [] Q = Q 2 parameter_output parameter_log.
Proof. reflexivity. Qed.
Lemma parameter_entry_model rho : models no_pred parameter_nl rho hybrid_entry hybrid_world.
Proof.
  destruct (hybrid_entry_model rho) as [H [O [E [P N]]]].
  split; [exact H|]. split; [exact O|]. split; [exact E|]. split; [exact P|constructor].
Qed.
Lemma parameter_log_valid : log_valid no_pred parameter_nl parameter_log.
Proof.
  constructor.
  - intros rho w Model.
    pose proof (@snapshot_resource_holds no_pred parameter_nl rho (antecedent parameter_cached_vc) w private_cell Model
      ltac:(left; right; left; reflexivity)) as [p [Sub H]].
    exists p; split; [exact Sub|]. apply initialized_implies_permission with (v:=7); exact H.
  - constructor.
    + intros rho w Model.
      pose proof (@snapshot_resource_holds no_pred parameter_nl rho parameter_post_snapshot w private_cell Model
        ltac:(left; right; left; reflexivity)) as [p [Sub H]].
      exists p; split; [exact Sub|]. apply initialized_implies_permission with (v:=7); exact H.
    + constructor.
      * intros rho w Model; exists (fun _=>False); split; intros a H; contradiction.
      * constructor.
        -- intros rho w Model; exists (fun _=>False); split; intros a H; contradiction.
        -- constructor; [|constructor]. intros rho w Model.
           pose proof (@snapshot_resource_holds no_pred parameter_nl rho (freeze hybrid_entry) w object_cell Model
             ltac:(left; right; left; reflexivity)) as H.
           pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 2) 0 (Some(Lit 9))) H) as [Own [N Value]].
           exists (fun _=>False); split; [intros a F; contradiction|]. split.
           ++ split; [exact Own|]. split; [exact N|exists 9; exact Value].
           ++ intros a F; contradiction.
Qed.
Lemma selected_parameter_cells_are_private rho :
  private_resources no_pred rho hybrid_world keep_private (outside_arguments [2] hybrid_world).
Proof.
  intros r p Keep Resource a Owned.
  pose proof (selected_cells_are_private rho r p Keep Resource a Owned) as Eq.
  change (a=1) in Eq; subst a; split; [left; reflexivity|intros [E|F]; [discriminate|contradiction]].
Qed.
Lemma bit_call_exists b : b=0 \/ b=1 -> choose_bit 40 [2] hybrid_world b (written_world hybrid_world 2 0 (S b)).
Proof.
  intro Bit; split; [reflexivity|]. exists 2,[]; split; [reflexivity|]. split; [exact Bit|].
  econstructor; [right; reflexivity|discriminate|reflexivity].
Qed.
Theorem hybrid_template_covers_both_returns b : b=0 \/ b=1 -> exists rho' next out w' ll lf,
  agrees_below 0 (fun _=>0) rho' /\ 0<next /\ concrete_write (written_world hybrid_world 2 0 (S b)) 1 0 b w' /\
  models no_pred parameter_nl rho' out w' /\ heap_wf(freeze out) /\ bounded_state next out /\
  pass_arm out ll=(true,lf) /\ log_valid no_pred parameter_nl ll /\ log_valid no_pred parameter_nl lf.
Proof.
  intro Bit.
  eapply (@hybrid_template_call_sound no_pred parameter_nl (fun _=>0) (fun _ _=>false) no_solver keep_private
    empty_call_updater 0 hybrid_entry hybrid_entry 0 40 [Lit 2] (Lit 1) 0 0 parameter_pre PlanAtom parameter_post
    choose_bit outside_arguments hybrid_world b (written_world hybrid_world 2 0 (S b)) [] (fun _=>pass_arm) parameter_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - exact bit_hybrid_contract.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - intros rho' Agree; apply selected_parameter_cells_are_private.
  - apply parameter_entry_model.
  - apply parameter_entry_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact parameter_log_valid.
  - apply bit_call_exists,Bit.
Qed.
Example return_and_existential_are_different_symbols :
  h(freeze parameter_output)=[Storage(Cell(Lit 1) 0 (Some(Sym 0)))] /\
  In (sprop_relation successor [Sym 1;Sym 0]) (pi(freeze parameter_output)).
Proof. split; [reflexivity|right; left; reflexivity]. Qed.
