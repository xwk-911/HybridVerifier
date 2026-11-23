From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision ConsumeSplit ConditionalConsume QuantifiedControl QuantifiedAssertions QuantifiedSupport
  ProductionBinders Expand ControlExpansion MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
  BoundReadExpressions ReadArguments MixedReadExpansion MixedReadExamples MixedArgumentExpansion
  SourceExamples MixedProductionExamples ParameterExamples.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import FreshReadGuards.

Definition two_reads := [read_one;read_one].
Definition same_sevens : nl_interpretation := fun _ args _=>args=[7;7].
Definition two_read_formula := compile_arguments_nl no_solver mixed_base[]two_reads 0 0.
Example two_parameters_share_one_read : expand_arguments no_solver mixed_base[]two_reads 0=
  [ArgumentPath[Sym 0;Sym 0]1[Storage(Cell(Lit 1)0(Some(Sym 0))) ][]].
Proof. reflexivity. Qed.
Example two_parameters_share_one_closed_witness : two_read_formula=
  HOr(HExists(HNL 0[QBound 0;QBound 0]
    (QSep(QAtom(QData(QFree(Lit 1))0(Some(QBound 0))))(QAtom(QRelation nonzero_list[])))))
    (HPhi(QAtom(QRelation(fun _=>False)[]))).
Proof. reflexivity. Qed.
Definition two_read_state := State(Snapshot true[NLAtom 0[Sym 0;Sym 0]]
  [Storage(Cell(Lit 1)0(Some(Sym 0)))][][][sprop_relation nonzero_list[]]) [].
Definition two_read_chosen := MCNL(NLAtom 0[Sym 0;Sym 0])
  (FSequence(FSpine(CResource(Storage(Cell(Lit 1)0(Some(Sym 0))))))(FSpine(CPure(sprop_relation nonzero_list[])))).
Definition two_read_plan := PlanLeft(PlanWitness(QFree(Sym 0))(PlanSep PlanAtom PlanAtom)).
Example two_read_matching : normalize_mixed[]two_read_formula two_read_plan=Some two_read_chosen.
Proof. reflexivity. Qed.
Example two_read_production : produce_arguments_nl no_solver mixed_base[]two_reads 0 0 mixed_base 0[]
  (fun _ _ ll=>(true,ll))=(true,[]).
Proof. reflexivity. Qed.
Definition two_read_attempt := consume_arguments_nl no_pred same_sevens(fun _ _=>false)no_solver(fun _=>false)92
  mixed_base[]two_reads 0 0 two_read_state two_read_plan[](fun out ll=>(Nat.eqb(length(h(freeze out)))0,ll)).
Definition two_read_log := Eval cbv in snd two_read_attempt.
Example two_read_consumption : two_read_attempt=(true,two_read_log) /\length two_read_log=4.
Proof. split; reflexivity. Qed.
Lemma two_read_evidence rho w : snapshot_models no_pred same_sevens rho(freeze two_read_state)w ->
  exists pc,subperm pc(wperm w) /\mixed_control_meaning no_pred same_sevens rho w two_read_chosen pc.
Proof.
  intro Model.
  destruct(@snapshot_resource_holds no_pred same_sevens rho(freeze two_read_state)w(Storage(Cell(Lit 1)0(Some(Sym 0))))
    Model(or_introl(or_introl eq_refl)))as[pc[Sub Cell]].
  destruct Model as[_[_[_[_ NL]]]]; inversion NL as[|atom atoms Atom Rest]; subst.
  exists pc; split; [exact Sub|]. split; [exact Atom|].
  exists pc,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
  split; [exact Cell|]. split; [constructor|intros a F; contradiction].
Qed.
Lemma two_read_log_valid : log_valid no_pred same_sevens two_read_log.
Proof.
  constructor.
  - intros rho w Model; constructor.
  - constructor.
    + intros rho w Model; exact(@snapshot_resource_holds no_pred same_sevens rho(freeze two_read_state)w
        (Storage(Cell(Lit 1)0(Some(Sym 0))))Model(or_introl(or_introl eq_refl))).
    + constructor.
      * intros rho w Model; exact(two_read_evidence Model).
      * constructor; [|constructor].
        intros rho w Model; destruct(two_read_evidence Model)as[pc[Sub Target]]. exists pc; split; [exact Sub|].
        exact(@normalize_mixed_sound two_read_formula no_pred same_sevens rho[]two_read_plan two_read_chosen w pc two_read_matching Target).
Qed.
Lemma two_read_state_models : models no_pred same_sevens read_one_rho two_read_state w_entry.
Proof.
  split.
  - exists(fun a=>a=1); split; [intros a H; exact H|].
    exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|].
    split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
  - split; [constructor|]. split; [constructor|]. split.
    + constructor; [constructor|constructor].
    + constructor; [reflexivity|constructor].
Qed.
Theorem two_read_source_sound : exists values pc out ll lf,
  arguments_evaluate read_one_rho[]w_entry two_reads values /\same_sevens 0 values w_entry /\
  subperm pc(wperm w_entry) /\mixed_meaning no_pred same_sevens read_one_rho[]w_entry two_read_formula pc /\
  symbolic_models no_pred read_one_rho(freeze out)(transfer w_entry pc) /\heap_wf(freeze out) /\
  (Nat.eqb(length(h(freeze out)))0,ll)=(true,lf) /\log_valid no_pred same_sevens ll /\log_valid no_pred same_sevens lf.
Proof.
  apply(@consume_arguments_nl_sound no_pred same_sevens read_one_rho(fun _ _=>false)no_solver(fun _=>false)92
    mixed_base[]two_reads 0 0 two_read_state w_entry(fun _=>False)two_read_plan[]
    (fun out ll=>(Nat.eqb(length(h(freeze out)))0,ll))two_read_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - exact two_read_state_models.
  - split; [constructor|discriminate].
  - apply mixed_base_model.
  - intros x H; contradiction.
  - repeat constructor.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - intros pc Sub Meaning a H F; contradiction.
  - intros out ll v H; exact H.
  - exact(proj1 two_read_consumption).
  - exact two_read_log_valid.
Qed.
Example inconsistent_shared_values_rejected rho pc :
  ~mixed_meaning no_pred(fun _ args _=>args=[7;9])rho[]w_entry two_read_formula pc.
Proof. intros[[v[Equal Rest]]|[False _]]; [change([v;v]=[7;9])in Equal; inversion Equal; congruence|contradiction]. Qed.

(* Separately compiled arguments would both demand the same cell, under a
   separating conjunction. The actual shared compiler needs that cell once. *)
Example independent_argument_resources_conflict rho pc :
  ~mixed_meaning no_pred(fun _ _ _=>True)rho[]w_entry(HSep read_one_formula read_one_formula)pc.
Proof.
  intros[p1[p2[D[J[A B]]]]].
  destruct A as[[v[NL[pa[pb[Da[Ja[[NZ[Mem Own]]Pure]]]]]]]|[F _]]; [|contradiction].
  destruct B as[[u[NL'[qa[qb[Db[Jb[[NZ'[Mem' Own']]Pure']]]]]]]|[F _]]; [|contradiction].
  apply(D 1); [apply Ja; left; apply Own; reflexivity|apply Jb; left; apply Own'; reflexivity].
Qed.
Example dependent_arguments_reuse_pointer :
  In(ArgumentPath[Sym 0;Sym 1]2[Storage(Cell(Sym 0)0(Some(Sym 1)));Storage(Cell(Lit 1)0(Some(Sym 0))) ][fresh_guard(Sym 0)(Lit 1)])
    (expand_arguments no_solver mixed_base[][read_one;BRead read_one 0]0).
Proof. vm_compute; tauto. Qed.
Example parameter_arguments_share_object :
  In(ArgumentPath[Sym 2;Sym 2]3[Storage(Cell(Lit 10)0(Some(Sym 2))) ](fresh_guards(h(freeze parameter_example_state))(Lit 10)))
    (expand_arguments no_solver parameter_example_state[][BRead(BLocal 0 0)0;BRead(BLocal 0 0)0]2).
Proof. vm_compute; tauto. Qed.
Example bound_arguments_preserve_outer_indices :
  expand_arguments no_solver mixed_base[Lit 3;Lit 1][BValue(QBound 0);BRead(BValue(QBound 1))0]0=
    [ArgumentPath[Lit 3;Sym 0]1[Storage(Cell(Lit 1)0(Some(Sym 0))) ][]].
Proof. reflexivity. Qed.
Example empty_argument_nl_is_supported rho w :
  mixed_meaning no_pred(fun _ args _=>args=[])rho[]w
    (compile_arguments_nl no_solver mixed_base[][]0 0)(fun _=>False).
Proof. left; split; [reflexivity|]. split; [constructor|intros a F; contradiction]. Qed.
Example unresolved_tail_rejects_whole_arguments :
  expand_arguments no_solver mixed_base[][read_one;BValue(QBound 0)]0=[].
Proof. reflexivity. Qed.
Example single_argument_resource_is_satisfiable rho :
  mixed_meaning no_pred(fun _ _ _=>True)rho[]w_entry read_one_formula(fun a=>a=1).
Proof.
  left; exists 7; split; [exact I|]. exists(fun a=>a=1),(fun _=>False).
  split; [intros a H F; contradiction|]. split; [intro a; tauto|].
  split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|].
  split; [constructor|intros a F; contradiction].
Qed.
Definition conditional_arguments := [BIf(BValue(QFree(Lit 0)))(BRead(BValue(QFree(Lit 0)))0)read_one;read_one].
Example alternative_argument_resources_are_separate :
  map(fun p=>length(argument_delta p))(expand_arguments no_solver mixed_base[]conditional_arguments 0)=[1;2;1].
Proof. reflexivity. Qed.
Example unchosen_null_argument_is_not_required rho :
  mixed_meaning no_pred same_sevens rho[]w_entry
    (compile_arguments_nl no_solver mixed_base[]conditional_arguments 0 0)(fun a=>a=1).
Proof.
  right; right; left; exists 7; split; [reflexivity|]. exists(fun a=>a=1),(fun _=>False).
  split; [intros a H F; contradiction|]. split; [intro a; tauto|].
  split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|].
  split; [constructor; [discriminate|constructor]|intros a F; contradiction].
Qed.
