From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ConditionalEval
  PredicateConsume ResourceProduction ProduceCPS QuantifiedAssertions QuantifiedSupport ProductionBinders ProductionBounds
  HybridContracts HybridWellFormed MixedAssertions MixedProduction SourceExamples.
Import ListNotations.
Definition mixed_base := State(Snapshot false[][][][][]) [].
Definition value_nl : nl_interpretation := fun _ args w=>match args with
  | [a;v]=>wperm w a /\a<>0 /\wmem w a=Some(0,Some v) | _=>False end.
Definition pair_memory : memory := fun a=>if Nat.eq_dec a 1 then Some(0,Some 7)
  else if Nat.eq_dec a 2 then Some(0,Some 9)else None.
Definition pair_world := World pair_memory(fun a=>a=1 \/a=2)(fun _=>None).
Lemma mixed_base_model pred nl rho w : models pred nl rho mixed_base w.
Proof. split; [exists(fun _=>False); split; intros a F; contradiction|]. split; [constructor|]. split; [constructor|]. split; constructor. Qed.
Definition node_formula a := HExists(HNL 0[QFree(Lit a);QBound 0](QAtom(QData(QFree(Lit a))0(Some(QBound 0))))).
Definition two_nodes := HSep(node_formula 1)(node_formula 2).
Definition node_production a v := ProdNL(NLAtom 0[Lit a;v])(ProdResource(Storage(Cell(Lit a)0(Some v)))).
Example distinct_names_shared_by_nl_and_heap : prepare_mixed[]two_nodes 0=
  Some(ProdSep(node_production 1(Sym 0))(node_production 2(Sym 1)),2).
Proof. reflexivity. Qed.
Definition pair_exit := State(Snapshot true[NLAtom 0[Lit 2;Sym 1];NLAtom 0[Lit 1;Sym 0]]
  [Storage(Cell(Lit 2)0(Some(Sym 1)));Storage(Cell(Lit 1)0(Some(Sym 0)))][][][]) [].
Example pair_production_exact Q : produce_mixed no_solver mixed_base two_nodes 0[]Q=Q 2 pair_exit[].
Proof. reflexivity. Qed.
Lemma two_nodes_hold : mixed_meaning no_pred value_nl(fun _=>0)[]pair_world two_nodes(fun a=>a=1 \/a=2).
Proof.
  exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|].
  split; [intro a; reflexivity|]. split.
  - exists 7; split; [split; [left; reflexivity|split; [discriminate|reflexivity]]|].
    split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - exists 9; split; [split; [right; reflexivity|split; [discriminate|reflexivity]]|].
    split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Theorem pair_production_is_sound : exists rho' next out pout ll lf,
  agrees_below 0(fun _=>0)rho' /\0<=next /\bounded_state next out /\
  models no_pred value_nl rho' out pair_world /\heap_wf(freeze out) /\
  heap_meaning no_pred rho'(h(freeze out))(wmem pair_world)pout /\joins(fun _=>False)(fun a=>a=1 \/a=2)pout /\
  (true,ll)=(true,lf) /\log_valid no_pred value_nl ll /\log_valid no_pred value_nl lf.
Proof.
  eapply(@produce_mixed_sound no_pred value_nl(fun _=>0)no_solver mixed_base pair_world two_nodes 0(fun _=>False)
    (fun a=>a=1 \/a=2)[](fun _ _ ll=>(true,ll))[]).
  - exact no_solver_sound.
  - apply mixed_base_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exact two_nodes_hold.
  - intros a H; exact H.
  - intros a H F; contradiction.
  - intros next out ll v H; exact H.
  - reflexivity.
  - constructor.
Qed.
Example second_wellformed_pass_uses_new_binders :
  well_formed_mixed no_solver mixed_base two_nodes 0[](fun next out ll=>(Nat.eqb next 4,ll))=(true,[]).
Proof. reflexivity. Qed.
Example nested_binding_is_not_captured : prepare_mixed[]
  (HExists(HExists(HNL 0[QBound 1;QBound 0](QAtom(QData(QBound 1)0(Some(QBound 0)))))))0=
  Some(ProdNL(NLAtom 0[Sym 0;Sym 1])(ProdResource(Storage(Cell(Sym 0)0(Some(Sym 1))))),2).
Proof. reflexivity. Qed.

(* NL sees the whole world, not only the footprint selected for this conjunct.
   Both NL atoms may describe address 1 although the formal chunks separate. *)
Definition shared_nl := HSep
  (HNL 0[QFree(Lit 1);QFree(Lit 7)](QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 7))))))
  (HNL 0[QFree(Lit 1);QFree(Lit 7)](QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit 9)))))).
Lemma nl_does_not_add_an_extra_separating_footprint :
  mixed_meaning no_pred value_nl(fun _=>0)[]pair_world shared_nl(fun a=>a=1 \/a=2).
Proof.
  exists(fun a=>a=1),(fun a=>a=2); split; [intros a A B; congruence|]. split; [intro a; reflexivity|]. split.
  - split; [split; [left; reflexivity|split; [discriminate|reflexivity]]|].
    split; [discriminate|split; [reflexivity|intro a; reflexivity]].
  - split; [split; [left; reflexivity|split; [discriminate|reflexivity]]|].
    split; [discriminate|split; [reflexivity|intro a; reflexivity]].
Qed.

Definition value_formula v := HNL 0[QFree(Lit 1);QFree(Lit v)](QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit v))))).
Definition either_value := HOr(value_formula 7)(value_formula 9).
Definition fixed_value_goal v : valuation->world->Prop := fun _ w=>wmem w 1=Some(0,Some v).
Definition check_seven : nat->continuation := fun _ s ll=>let '(out,logs):=addcheck s 60(fixed_value_goal 7)ll in(true,logs).
Definition either_attempt := produce_mixed no_solver mixed_base either_value 0[]check_seven.
Definition either_log := Eval cbv in snd either_attempt.
Lemma both_disjuncts_generate_their_checks : either_attempt=(true,either_log) /\length either_log=2.
Proof. split; reflexivity. Qed.
Definition nine_world := World(fun a=>if Nat.eq_dec a 1 then Some(0,Some 9)else None)(fun a=>a=1)(fun _=>None).
Lemma nine_branch_model : snapshot_models no_pred value_nl(fun _=>0)(antecedent(hd(HVC 0(freeze mixed_base)(fixed_value_goal 7))either_log))nine_world.
Proof.
  split.
  - exists(fun a=>a=1); split; [intros a H; exact H|].
    exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; cbn; tauto|].
    split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
  - split; [constructor|]. split; [constructor|]. split; [constructor|].
    constructor; [split; [reflexivity|split; [discriminate|reflexivity]]|constructor].
Qed.
Theorem passing_one_disjunct_does_not_discard_the_other_vc : ~log_valid no_pred value_nl either_log.
Proof.
  intro Valid; pose proof(Forall_inv Valid)as Bad; specialize(Bad(fun _=>0)nine_world nine_branch_model); discriminate Bad.
Qed.
Definition selected_value := HIf(QFree(Lit 1))(value_formula 7)(value_formula 9).
Definition inspect_selected : nat->continuation := fun _ s ll=>
  match eta(freeze s)with [NLAtom _ [Lit 1;Lit _]] =>(true,ll)|_=>(false,ll)end.
Example conditional_nl_is_not_merged_across_branches :
  produce_mixed no_solver mixed_base selected_value 0[]inspect_selected=(true,[]).
Proof. reflexivity. Qed.
