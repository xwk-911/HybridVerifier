From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  ConsumeSplit ConditionalConsume Consolidate ResourceProduction QuantifiedAssertions QuantifiedControl ProductionBinders
  MemoryFrame CallBoundary WriteCPS ReturnCall FreshCall CallBounds TemplateCall HybridContracts HybridCallBoundary
  SourceExamples HybridContractsExamples HybridCallExamples CallBoundaryExamples MixedAssertions MixedMatching MixedContractKinds MixedProduction
  MixedConsumeCPS MixedConsumeBounds MixedConsumeTagged MixedCallBoundary.
Import ListNotations.

Definition nested_call_pre := HSep(HNL 0[]QEmp)(HPhi QEmp).
Definition nested_call_plan := PlanSep PlanAtom PlanAtom.
Definition nested_call_post := HExists(HSep(HNL 0[QBound 0]QEmp)
  (HPhi(QAtom(QData(QFree(Lit 2))0(Some(QBound 0)))))).
Definition alternative_pre := HOr(HPhi QEmp)nested_call_pre.
Definition formal_choice_call := mixed_contract_call no_pred contract_nl(fun _ _=>false)no_solver keep_private 80
  hybrid_entry alternative_pre(PlanLeft PlanAtom)(HPhi QEmp)0[]
  (fun _ out ll=>(Nat.eqb(length(h(freeze out)))2 && Nat.eqb(length(hopt(freeze out)))1,ll)).
Example inactive_nl_does_not_clear_the_formal_frame : fst formal_choice_call=true /\length(snd formal_choice_call)=2.
Proof. split; reflexivity. Qed.
Example active_nl_is_the_selected_contract_kind :
  normalize_mixed[]alternative_pre(PlanLeft PlanAtom)=Some(MCFormal(FSpine CEmp)) /\
  mixed_active(fun _=>0)(MCFormal(FSpine CEmp))=false /\isHybrid(freeze hybrid_entry)=true.
Proof. repeat split; reflexivity. Qed.
Lemma formal_choice_checks_valid : log_valid no_pred contract_nl(snd formal_choice_call).
Proof.
  constructor.
  - intros rho w Model; exists(fun _=>False); split; intros a H; contradiction.
  - constructor; [|constructor]. intros rho w Model; exists(fun _=>False); split; [intros a H; contradiction|]. left; intros a H; contradiction.
Qed.

Definition nested_return_attempt := mixed_return_call no_pred contract_nl(fun _ _=>false)no_solver keep_private empty_call_updater 0
  hybrid_entry hybrid_entry call_event_example nested_call_pre nested_call_plan nested_call_post 0[](fun _=>pass_arm).
Definition nested_return_log := Eval cbv in snd nested_return_attempt.
Example nested_return_actual_run : nested_return_attempt=(true,nested_return_log) /\length nested_return_log=4.
Proof. split; reflexivity. Qed.
Definition nested_post_snapshot := Snapshot true[NLAtom 0[Sym 0]]
  [Storage(Cell(Lit 2)0(Some(Sym 0)));private_cell][][(0,Lit 1)][sprop_not(sprop_eq(Lit 1)(Lit 2))].
Definition nested_pre_log := Eval cbv in snd(consume_mixed no_pred contract_nl(fun _ _=>false)no_solver keep_private 0
  hybrid_entry nested_call_pre nested_call_plan[]pass_arm).
Example quantified_post_shares_a_fresh_value_with_nl Q :
  mixed_contract_call no_pred contract_nl(fun _ _=>false)no_solver keep_private 0 hybrid_entry
    nested_call_pre nested_call_plan nested_call_post 0[]Q=
  Q 1(State nested_post_snapshot nested_pre_log)nested_pre_log.
Proof. reflexivity. Qed.
Lemma nested_pre_holds_in_every_entry_model rho w :
  snapshot_models no_pred contract_nl rho(freeze hybrid_entry)w ->
  mixed_meaning no_pred contract_nl rho[]w nested_call_pre(fun _=>False).
Proof.
  intro Model.
  pose proof(@snapshot_resource_holds no_pred contract_nl rho(freeze hybrid_entry)w object_cell Model
    ltac:(right; left; reflexivity))as R.
  pose proof(@storage_holds_cell no_pred rho w(Cell(Lit 2)0(Some(Lit 9)))R)as[Own Rest].
  exists(fun _=>False),(fun _=>False); split; [intros a F; contradiction|]. split; [intro a; cbn; tauto|].
  split; [split; [exact Own|intros a F; contradiction]|intros a F; contradiction].
Qed.
Lemma private_cell_permission rho snap w : snapshot_models no_pred contract_nl rho snap w ->
  In private_cell(h snap) ->holds_in(undef_data_at 1 0)w.
Proof.
  intros Model Member; destruct(@snapshot_resource_holds no_pred contract_nl rho snap w private_cell Model(or_introl Member))as[p[Sub H]].
  exists p; split; [exact Sub|exact(@initialized_implies_permission 1 0 7(wmem w)p H)].
Qed.
Lemma nested_pre_log_valid : log_valid no_pred contract_nl nested_pre_log.
Proof.
  constructor.
  - intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|].
    exact(nested_pre_holds_in_every_entry_model rho w Model).
  - constructor; [|constructor]. intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|].
    exact(nested_pre_holds_in_every_entry_model rho w Model).
Qed.
Lemma nested_return_log_valid : log_valid no_pred contract_nl nested_return_log.
Proof.
  constructor; [intros rho w Model; eapply private_cell_permission; [exact Model|right; left; reflexivity]|].
  constructor; [intros rho w Model; eapply private_cell_permission; [exact Model|right; left; reflexivity]|].
  exact nested_pre_log_valid.
Qed.
Lemma nested_post_contract rho pc kind : subperm pc(wperm hybrid_world) ->
  mixed_kind_meaning no_pred contract_nl rho[]hybrid_world nested_call_pre kind pc ->exists pp,
  mixed_call_effect kind hybrid_world pc private_permission changed_world /\
  mixed_meaning no_pred contract_nl rho[]changed_world nested_call_post pp /\subperm pp(wperm changed_world) /\
  mixed_return_disjoint kind hybrid_world pc private_permission pp.
Proof.
  intros Sub[ka[kb[Kind[pa[pb[D[J[[Ka NL][Kb Emp]]]]]]]]]. subst ka kb; cbn in Kind; subst kind.
  exists object_permission; split; [exact mutation_preserves_the_private_local|]. split.
  - exists 12; exists(fun _=>False),object_permission; split; [intros a F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [right; reflexivity|intros a F; contradiction].
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - split; [intros a Own; right; exact Own|]. intros a H2 H1; unfold object_permission,private_permission in *; congruence.
Qed.
Theorem nested_return_models_real_mutation : exists rho' next out w' ll lf,
  agrees_below 0(fun _=>0)rho' /\0<=next /\concrete_write changed_world 1 0 5 w' /\
  models no_pred contract_nl rho' out w' /\heap_wf(freeze out) /\bounded_state next out /\
  pass_arm out ll=(true,lf) /\log_valid no_pred contract_nl ll /\log_valid no_pred contract_nl lf.
Proof.
  eapply(@mixed_return_call_sound no_pred contract_nl(fun _=>0)(fun _ _=>false)no_solver keep_private empty_call_updater 0
    hybrid_entry hybrid_entry call_event_example nested_call_pre nested_call_plan nested_call_post 0
    private_permission mutating_function hybrid_world changed_world[](fun _=>pass_arm)nested_return_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - intros id args; apply emp_local.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - apply selected_cells_are_private.
  - apply hybrid_entry_model.
  - apply hybrid_entry_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - apply mutation_is_an_actual_call.
  - apply nested_post_contract.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact nested_return_log_valid.
Qed.

(* The old NL asserts memory[1]=7; the postcondition produces value 9 and
   then branches. The actual true arm fails the continuation. Clearing old
   NL makes the recovery VC non-vacuous, even with a nested mixed Require. *)
Definition stale_nested_pre := HSep(HNL 0[]QEmp)(HPhi QEmp).
Definition nested_branching_post := HSep
  (HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 9))))))
  (HIf(QFree(Lit 1))(HPhi QEmp)(HPhi(QAtom(QRelation(fun _=>True)[])))).
Definition nonvacuous_nested_call := mixed_contract_call no_pred old_value_nl(fun _ _=>false)no_solver(fun _=>false)0
  old_call_state stale_nested_pre(PlanSep PlanAtom PlanAtom)nested_branching_post 0[](fun _=>selective_cont).
Example nested_call_retains_the_recovery_obligation : fst nonvacuous_nested_call=true /\
  In repaired_guard_vc(snd nonvacuous_nested_call).
Proof. split; [reflexivity|left; reflexivity]. Qed.
Theorem stale_nl_cannot_validate_the_nested_call : ~log_valid no_pred old_value_nl(snd nonvacuous_nested_call).
Proof.
  intro Valid; apply repaired_guard_vc_invalid.
  apply Forall_forall with(x:=repaired_guard_vc)in Valid; [exact Valid|exact(proj2 nested_call_retains_the_recovery_obligation)].
Qed.
