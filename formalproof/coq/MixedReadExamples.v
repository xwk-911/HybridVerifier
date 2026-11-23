From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision ConsumeSplit ConditionalConsume QuantifiedControl QuantifiedAssertions QuantifiedSupport ProductionBinders Expand ControlExpansion
  MixedAssertions MixedProduction MixedMatching MixedConsumeCPS BoundReadExpressions BoundReadExpansion
  MixedReadExpansion MixedReadCPS SourceExamples MixedProductionExamples ParameterExamples.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import FreshReadGuards.

Definition seven_nl : nl_interpretation := fun _ args _=>args=[7].
Definition read_one := BRead(BValue(QFree(Lit 1)))0.
Definition read_one_formula := compile_bound_nl no_solver mixed_base[]read_one 0 0.
Definition nonzero_list vs := Forall(fun v:nat=>v<>0)vs.
Definition read_one_closed := HExists(HNL 0[QBound 0]
  (QSep(QAtom(QData(QFree(Lit 1))0(Some(QBound 0))))(QAtom(QRelation nonzero_list[])))).
Example compiled_read_shares_nl_witness : read_one_formula=
  HOr read_one_closed(HPhi(QAtom(QRelation(fun _=>False)[]))).
Proof. reflexivity. Qed.
Definition read_one_rho : valuation := fun _=>7.
Definition read_one_state := State(Snapshot true[NLAtom 0[Sym 0]]
  [Storage(Cell(Lit 1)0(Some(Sym 0)))][][][sprop_relation nonzero_list[]]) [].
Example compiled_read_production :
  produce_bound_nl no_solver mixed_base[]read_one 0 0 mixed_base 0[](fun _ _ ll=>(true,ll))=(true,[]).
Proof. reflexivity. Qed.
Definition read_one_plan := PlanLeft(PlanWitness(QFree(Sym 0))(PlanSep PlanAtom PlanAtom)).
Definition read_one_attempt := consume_bound_nl no_pred seven_nl(fun _ _=>false)no_solver(fun _=>false)91
  mixed_base[]read_one 0 0 read_one_state read_one_plan[](fun out ll=>(Nat.eqb(length(h(freeze out)))0,ll)).
Definition read_one_log := Eval cbv in snd read_one_attempt.
Example compiled_consume_transfers_cached_cell : read_one_attempt=(true,read_one_log).
Proof. reflexivity. Qed.
(* Re-expanding using the already populated runtime heap would erase the
   footprint. The fixed compilation context above retains the cell. *)
Example recompiling_consumer_would_lose_delta :
  map(fun p=>expanded_delta(path_out p))(expand_bound_control no_solver read_one_state[]read_one 0)=[[]].
Proof. reflexivity. Qed.

Definition read_one_chosen := MCNL(NLAtom 0[Sym 0])
  (FSequence(FSpine(CResource(Storage(Cell(Lit 1)0(Some(Sym 0))))))(FSpine(CPure(sprop_relation nonzero_list[])))).
Example compiled_matching_shares_witness : normalize_mixed[]read_one_formula read_one_plan=Some read_one_chosen.
Proof. reflexivity. Qed.
Lemma compiled_read_evidence rho w : snapshot_models no_pred seven_nl rho(freeze read_one_state)w ->
  exists pc,subperm pc(wperm w) /\mixed_control_meaning no_pred seven_nl rho w read_one_chosen pc.
Proof.
  intro Model.
  destruct(@snapshot_resource_holds no_pred seven_nl rho(freeze read_one_state)w(Storage(Cell(Lit 1)0(Some(Sym 0))))
    Model(or_introl(or_introl eq_refl)))as[pc[Sub Cell]].
  destruct Model as[_[_[_[_ NL]]]]; inversion NL as[|atom atoms Atom Rest]; subst.
  exists pc; split; [exact Sub|]. split; [exact Atom|].
  exists pc,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
  split; [exact Cell|]. split; [constructor|intros a F; contradiction].
Qed.
Lemma compiled_read_log_valid : log_valid no_pred seven_nl read_one_log.
Proof.
  constructor.
  - intros rho w Model; constructor.
  - constructor.
    + intros rho w Model; exact(@snapshot_resource_holds no_pred seven_nl rho(freeze read_one_state)w
        (Storage(Cell(Lit 1)0(Some(Sym 0))))Model(or_introl(or_introl eq_refl))).
    + constructor.
      * intros rho w Model; exact(compiled_read_evidence Model).
      * constructor; [|constructor].
        intros rho w Model; destruct(compiled_read_evidence Model)as[pc[Sub Target]]. exists pc; split; [exact Sub|].
        exact(@normalize_mixed_sound read_one_formula no_pred seven_nl rho[]read_one_plan read_one_chosen w pc
          compiled_matching_shares_witness Target).
Qed.
Lemma compiled_read_state_models : models no_pred seven_nl read_one_rho read_one_state w_entry.
Proof.
  split.
  - exists(fun a=>a=1); split; [intros a H; exact H|].
    exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
    split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
  - split; [constructor|]. split; [constructor|]. split.
    + constructor; [constructor|constructor].
    + constructor; [reflexivity|constructor].
Qed.
Theorem compiled_consumption_establishes_source_nl : exists value pc out ll lf,
  bound_evaluates read_one_rho[]w_entry read_one value /\seven_nl 0[value]w_entry /\
  subperm pc(wperm w_entry) /\mixed_meaning no_pred seven_nl read_one_rho[]w_entry read_one_formula pc /\
  symbolic_models no_pred read_one_rho(freeze out)(transfer w_entry pc) /\heap_wf(freeze out) /\
  (Nat.eqb(length(h(freeze out)))0,ll)=(true,lf) /\log_valid no_pred seven_nl ll /\log_valid no_pred seven_nl lf.
Proof.
  apply(@consume_bound_nl_sound no_pred seven_nl read_one_rho(fun _ _=>false)no_solver(fun _=>false)91
    mixed_base[]read_one 0 0 read_one_state w_entry(fun _=>False)read_one_plan[]
    (fun out ll=>(Nat.eqb(length(h(freeze out)))0,ll))read_one_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - exact compiled_read_state_models.
  - split; [constructor|discriminate].
  - apply mixed_base_model.
  - intros x H; contradiction.
  - exact I.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - intros pc Sub Meaning a H F; contradiction.
  - intros out ll v H; exact H.
  - exact compiled_consume_transfers_cached_cell.
  - exact compiled_read_log_valid.
Qed.
Example nl_read_value_need_not_be_nonzero rho w :
  mixed_meaning no_pred(fun _ args _=>args=[0])rho[]w
    (compile_bound_nl no_solver mixed_base[](BValue(QFree(Lit 0)))0 0)(fun _=>False).
Proof. left; split; [reflexivity|]. split; [constructor|intros a F; contradiction]. Qed.
Example incorrect_nl_read_value_rejected rho pc :
  ~mixed_meaning no_pred(fun _ args _=>args=[9])rho[]w_entry read_one_formula pc.
Proof.
  intros[[v[NL[p1[p2[D[J[[NZ[Cell Own]][Tests Empty]]]]]]]]|[False _]]; [|contradiction].
  change(Some(0,Some 7)=Some(0,Some v))in Cell; change([v]=[9])in NL; congruence.
Qed.

Example parameter_compilation_keeps_private_stores_outside_delta :
  In(PathExpansion twice_expansion(fresh_guards(h(freeze parameter_example_state))(Lit 10)))(expand_bound_control no_solver parameter_example_state[]
    (BBinary Nat.add(BRead(BLocal 0 0)0)(BRead(BLocal 0 0)0))2).
Proof. vm_compute; tauto. Qed.
Example parameter_compiled_nl_holds :
  mixed_meaning no_pred(fun _ args _=>args=[14])parameter_example_rho[]parameter_entered
    (compile_bound_nl no_solver parameter_example_state[]
      (BBinary Nat.add(BRead(BLocal 0 0)0)(BRead(BLocal 0 0)0))2 0)(fun a=>a=10).
Proof.
  apply close_read_paths_member; exists(PathExpansion twice_expansion(fresh_guards(h(freeze parameter_example_state))(Lit 10))); split.
  - exact parameter_compilation_keeps_private_stores_outside_delta.
  - exists 7; split; [reflexivity|]. exists(fun a=>a=10),(fun _=>False).
  split; [intros a H F; contradiction|]. split; [intro a; tauto|].
  split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|].
  split; [repeat constructor; discriminate|intros a F; contradiction].
Qed.
