From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS ConditionalEval PredicateConsume PredicatePrecision
  ResourceFilter ConsumeSplit ConsumeFrame ConditionalConsume Consolidate QuantifiedAssertions QuantifiedSupport QuantifiedControl ConsumeBounds
  ProductionBinders MixedAssertions MixedMatching MixedConsumeCPS SourceExamples MixedProductionExamples.
Import ListNotations.
Definition cell1 := Storage(Cell(Lit 1)0(Some(Lit 7))).
Definition cell2 := Storage(Cell(Lit 2)0(Some(Lit 9))).
Definition mixed_input := State(Snapshot true[NLAtom 0[Lit 1;Lit 7]][cell1;cell2][][][]) [].
Lemma mixed_input_model : models no_pred value_nl(fun _=>0)mixed_input pair_world.
Proof.
  split.
  - exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
    exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|]. split; [intro a; reflexivity|]. split.
    + split; [discriminate|split; [reflexivity|intro a; reflexivity]].
    + exists(fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; cbn; tauto|].
      split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
  - split; [constructor|]. split; [constructor|]. split; [constructor|].
    constructor; [split; [left; reflexivity|split; [discriminate|reflexivity]]|constructor].
Qed.
Definition pair_plan := PlanSep(PlanWitness(QFree(Lit 7))PlanAtom)(PlanWitness(QFree(Lit 9))PlanAtom).
Definition chosen_pair := MCSequence
  (MCNL(NLAtom 0[Lit 1;Lit 7])(FSpine(CResource cell1)))
  (MCNL(NLAtom 0[Lit 2;Lit 9])(FSpine(CResource cell2))).
Example matching_shares_each_witness_with_nl : normalize_mixed[]two_nodes pair_plan=Some chosen_pair.
Proof. reflexivity. Qed.
Lemma literal_cell_description rho snap w a v : snapshot_models no_pred value_nl rho snap w ->
  In(Storage(Cell(Lit a)0(Some(Lit v))))(h snap) ->
  value_nl 0[a;v]w /\data_at a 0 v(wmem w)(fun b=>b=a).
Proof.
  intros Model Member; destruct(@snapshot_resource_holds no_pred value_nl rho snap w(Storage(Cell(Lit a)0(Some(Lit v))))
    Model(or_introl Member))as[p[Sub[Nonzero[Value Footprint]]]].
  split; [split; [apply Sub,Footprint; reflexivity|split; assumption]|].
  split; [exact Nonzero|]. split; [exact Value|intro b; reflexivity].
Qed.
Lemma chosen_pair_goal_valid : vc_valid no_pred value_nl(HVC 70(freeze mixed_input)(mixed_plan_goal no_pred value_nl chosen_pair)).
Proof.
  intros rho w Model.
  destruct(literal_cell_description rho(freeze mixed_input)w 1 7 Model(or_introl eq_refl))as[N1 C1].
  destruct(literal_cell_description rho(freeze mixed_input)w 2 9 Model(or_intror(or_introl eq_refl)))as[N2 C2].
  exists(fun a=>a=1 \/a=2); split.
  - intros a[A|B]; subst a; [exact(proj1 N1)|exact(proj1 N2)].
  - exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|]. split; [intro a; reflexivity|]. split; split; assumption.
Qed.
Lemma original_pair_goal_valid : vc_valid no_pred value_nl(HVC 70(freeze mixed_input)(mixed_goal no_pred value_nl two_nodes)).
Proof.
  intros rho w Model; destruct(chosen_pair_goal_valid rho w Model)as[p[Sub Chosen]].
  exists p; split; [exact Sub|]. exact(@normalize_mixed_sound two_nodes no_pred value_nl rho[]pair_plan chosen_pair w p matching_shares_each_witness_with_nl Chosen).
Qed.
Definition pair_consume_attempt := consume_mixed no_pred value_nl(fun _ _=>false)no_solver(fun _=>false)70 mixed_input two_nodes pair_plan[]
  (fun out ll=>(Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0 && Nat.eqb(length(eta(freeze out)))1,ll)).
Definition pair_consume_log := Eval cbv in snd pair_consume_attempt.
Example pair_consume_runs : pair_consume_attempt=(true,pair_consume_log) /\length pair_consume_log=4.
Proof. split; reflexivity. Qed.
Lemma pair_consume_log_valid : log_valid no_pred value_nl pair_consume_log.
Proof.
  constructor.
  - intros rho w Model; exact(@snapshot_resource_holds no_pred value_nl rho _ w cell2 Model(or_introl(or_intror(or_introl eq_refl)))).
  - constructor.
    + intros rho w Model; exact(@snapshot_resource_holds no_pred value_nl rho _ w cell1 Model(or_introl(or_introl eq_refl))).
    + constructor; [exact chosen_pair_goal_valid|]. constructor; [exact original_pair_goal_valid|constructor].
Qed.
Theorem complete_hybrid_consumption_is_sound : exists pc out ll lf,
  subperm pc(wperm pair_world) /\mixed_meaning no_pred value_nl(fun _=>0)[]pair_world two_nodes pc /\
  symbolic_models no_pred(fun _=>0)(freeze out)(transfer pair_world pc) /\heap_wf(freeze out) /\
  (Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0 && Nat.eqb(length(eta(freeze out)))1,ll)=(true,lf) /\
  log_valid no_pred value_nl ll /\log_valid no_pred value_nl lf.
Proof.
  eapply(@consume_mixed_hybrid_sound no_pred value_nl(fun _=>0)(fun _ _=>false)no_solver(fun _=>false)70 mixed_input pair_world
    two_nodes pair_plan[](fun out ll=>(Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0 &&
      Nat.eqb(length(eta(freeze out)))1,ll))pair_consume_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - exact mixed_input_model.
  - split; [constructor|discriminate].
  - reflexivity.
  - intros out ll v H; exact H.
  - exact(proj1 pair_consume_runs).
  - exact pair_consume_log_valid.
Qed.

Definition nl_witness_target := HExists(HNL 0[QFree(Lit 1);QBound 0]QEmp).
Definition wrong_nl_witness := PlanWitness(QFree(Lit 9))PlanAtom.
Definition wrong_witness_attempt := consume_mixed no_pred value_nl(fun _ _=>false)no_solver(fun _=>false)71 mixed_input
  nl_witness_target wrong_nl_witness[](fun _ ll=>(true,ll)).
Example wrong_witness_still_generates_obligations : fst wrong_witness_attempt=true /\length(snd wrong_witness_attempt)=2.
Proof. split; reflexivity. Qed.
Theorem wrong_nl_witness_is_rejected : ~log_valid no_pred value_nl(snd wrong_witness_attempt).
Proof.
  intro Valid; pose proof(Forall_inv Valid)as Checked.
  destruct(Checked(fun _=>0)pair_world mixed_input_model)as[p[Sub[[Own[Nz Value]]Emp]]]; discriminate Value.
Qed.
Lemma original_exists_has_a_valid_witness : mixed_goal no_pred value_nl nl_witness_target(fun _=>0)pair_world.
Proof.
  exists(fun _=>False); split; [intros a F; contradiction|]. exists 7; split.
  - split; [left; reflexivity|split; [discriminate|reflexivity]].
  - intros a F; contradiction.
Qed.
Definition literal_a := QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 7)))) .
Definition overlap_target := HSep(HOr(value_formula 7)(HNL 0[QFree(Lit 2);QFree(Lit 9)]
  (QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit 9)))))))(HPhi literal_a).
Definition overlap_plan := PlanSep(PlanLeft PlanAtom)PlanAtom.
Definition overlap_attempt := consume_mixed no_pred value_nl(fun _ _=>false)no_solver(fun _=>false)72 mixed_input
  overlap_target overlap_plan[](fun _ ll=>(true,ll)).
Example overlapping_choice_symbolically_continues : fst overlap_attempt=true.
Proof. reflexivity. Qed.
Lemma overlap_source_is_satisfiable : mixed_goal no_pred value_nl overlap_target(fun _=>0)pair_world.
Proof.
  exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
  exists(fun a=>a=2),(fun a=>a=1); split; [intros a A B; congruence|]. split; [intro a; cbn; tauto|]. split.
  - right; split; [split; [right; reflexivity|split; [discriminate|reflexivity]]|].
    split; [discriminate|split; [reflexivity|intro a; reflexivity]].
  - split; [discriminate|split; [reflexivity|intro a; reflexivity]].
Qed.
Theorem overlapping_choice_is_rejected : ~log_valid no_pred value_nl(snd overlap_attempt).
Proof.
  intro Valid.
  (* The first two checks concern individual chunks; the third is the shared
     plan check, which prohibits consuming the same footprint twice. *)
  pose proof(Forall_inv(Forall_inv_tail(Forall_inv_tail Valid)))as Whole.
  destruct(Whole(fun _=>0)pair_world mixed_input_model)as[p[Sub[pa[pb[D[J[[NL[N1[V1 F1]]][N2[V2 F2]]]]]]]]].
  apply(D 1); [apply F1|apply F2]; reflexivity.
Qed.

(* Conditional matching keeps both branches and chooses their NL description
   with the same guard valuation used by the formal part. *)
Definition conditional_target := HSep(HPhi QEmp)(HIf(QFree(Sym 0))(value_formula 7)(HPhi QEmp)).
Example conditional_stays_after_the_left_operand :
  normalize_mixed[]conditional_target(PlanSep PlanAtom(PlanIf PlanAtom PlanAtom))=
  Some(MCSequence(MCFormal(FSpine CEmp))(MCConditional(Sym 0)
    (MCNL(NLAtom 0[Lit 1;Lit 7])(FSpine(CResource cell1)))(MCFormal(FSpine CEmp)))).
Proof. reflexivity. Qed.
Example inactive_nl_is_not_selected : mixed_path_nl(fun _=>0)
  (MCConditional(Sym 0)(MCNL(NLAtom 0[Lit 1;Lit 7])(FSpine(CResource cell1)))(MCFormal(FSpine CEmp)))=[].
Proof. reflexivity. Qed.

Definition precise_input := with_mode mixed_input false.
Example target_nl_does_not_enable_resource_fallback_early :
  fst(consume_mixed no_pred value_nl(fun _ _=>false)no_solver(fun _=>false)73 precise_input(value_formula 7)PlanAtom[]
    (fun _ ll=>(true,ll)))=false.
Proof. reflexivity. Qed.
Definition empty_nl_piece := HNL 0[QFree(Lit 1);QFree(Lit 7)]QEmp.
Definition precise_empty_nl_attempt := consume_mixed no_pred value_nl(fun _ _=>false)no_solver(fun _=>false)74
  precise_input empty_nl_piece PlanAtom[](fun out ll=>
    (isHybrid(freeze out) && Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example promotion_happens_after_successful_consumption : fst precise_empty_nl_attempt=true /\length(snd precise_empty_nl_attempt)=2.
Proof. split; reflexivity. Qed.
Lemma precise_empty_nl_checks_valid : log_valid no_pred value_nl(snd precise_empty_nl_attempt).
Proof.
  repeat(constructor; [intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|]; split;
    [exact(proj1(literal_cell_description rho _ w 1 7 Model(or_introl eq_refl)))|intros a F; contradiction]|]); constructor.
Qed.

(* consume deliberately leaves eta unchanged. Only the symbolic residual
   model is valid after permission transfer; exec's subsequent NL update must
   establish the full model again. This is not an extra consume update. *)
Theorem old_ownership_nl_is_not_a_residual_fact rho out pc :
  eta out=[NLAtom 0[Lit 1;Lit 7]] ->mixed_meaning no_pred value_nl rho[]pair_world two_nodes pc ->
  ~snapshot_models no_pred value_nl rho out(transfer pair_world pc).
Proof.
  intros Eta[pa[pb[D[J[[v[NL1[N1[V1 F1]]]]Right]]]]]Model.
  assert(pc 1)as Consumed by(apply J; left; apply F1; reflexivity).
  destruct Model as[Heap[Opt[Env[Path NL]]]]; rewrite Eta in NL.
  destruct(Forall_inv NL)as[[Owned NotConsumed]Rest]; exact(NotConsumed Consumed).
Qed.

Definition nested_empty_nl := HSep empty_nl_piece(HPhi QEmp).
Definition nested_empty_plan := PlanSep PlanAtom PlanAtom.
Definition nested_precise_attempt := consume_mixed no_pred value_nl(fun _ _=>false)no_solver(fun _=>false)75
  precise_input nested_empty_nl nested_empty_plan[](fun out ll=>
    (isHybrid(freeze out) && Nat.eqb(length(h(freeze out)))0,ll)).
Example pending_effect_does_not_change_the_formal_entry_mode :
  consume_mixed_pending no_pred(fun _ _=>false)no_solver precise_input[cell1;cell2][]
    (MCSequence(MCNL(NLAtom 0[Lit 1;Lit 7])(FSpine CEmp))(MCFormal(FSpine CEmp)))false[]
    (fun seen out=>(seen && negb(isHybrid(freeze(eval_state out))) && Nat.eqb(length(remaining_h out))2,consume_log out))=(true,[]).
Proof. reflexivity. Qed.
Example nested_precise_success : fst nested_precise_attempt=true /\length(snd nested_precise_attempt)=2.
Proof. split; reflexivity. Qed.
Lemma nested_precise_checks_valid : log_valid no_pred value_nl(snd nested_precise_attempt).
Proof.
  repeat(constructor; [intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|];
    exists(fun _=>False),(fun _=>False); split; [intros a F; contradiction|];
    split; [intro a; cbn; tauto|]; split; [split;
      [exact(proj1(literal_cell_description rho _ w 1 7 Model(or_introl eq_refl)))|intros a F; contradiction]
      |intros a F; contradiction]|]); constructor.
Qed.
Theorem nested_precise_consumption_is_sound : exists pc out ll lf,
  subperm pc(wperm pair_world) /\mixed_meaning no_pred value_nl(fun _=>0)[]pair_world nested_empty_nl pc /\
  symbolic_models no_pred(fun _=>0)(freeze out)(transfer pair_world pc) /\heap_wf(freeze out) /\
  (isHybrid(freeze out) && Nat.eqb(length(h(freeze out)))0,ll)=(true,lf) /\
  log_valid no_pred value_nl ll /\log_valid no_pred value_nl lf.
Proof.
  eapply(@consume_mixed_sound no_pred value_nl(fun _=>0)(fun _ _=>false)no_solver(fun _=>false)75
    precise_input pair_world nested_empty_nl nested_empty_plan[]
    (fun out ll=>(isHybrid(freeze out) && Nat.eqb(length(h(freeze out)))0,ll))(snd nested_precise_attempt)).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - exact mixed_input_model.
  - split; [constructor|reflexivity].
  - intros out ll v H; exact H.
  - reflexivity.
  - exact nested_precise_checks_valid.
Qed.
