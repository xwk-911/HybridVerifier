From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ConditionalEval PredicateConsume PredicatePrecision
  ConsumeSplit ConsumeFrame ConditionalConsume QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds
  MemoryFrame ProgramExec HybridContracts ResourceRewrite SourceExamples.
Import ListNotations.
Definition rewrite_empty := State(Snapshot false[][][][][]) [].
Definition rewrite_world := World(fun _=>None)(fun _=>False)(fun _=>None).
Lemma rewrite_empty_model pred nl rho : models pred nl rho rewrite_empty rewrite_world.
Proof. split; [exists(fun _=>False); split; intros a F; contradiction|]. split; [constructor|]. split; [constructor|]. split; constructor. Qed.
Definition contradiction_rhs := QSep(QAtom(QRelation(fun _=>False)[]))(QIf(QFree(Lit 1))QEmp QEmp).
Definition impossible_pi := [sprop_relation(fun _=>False)[]].
Definition emp_checks := Eval cbv in snd(consume_hybrid no_pred read_nl(fun _ _=>false)no_solver(fun _=>false)
  rewrite_empty(Formal QEmp)PlanAtom[](fun _ ll=>(true,ll))).
Lemma emp_checks_valid : log_valid no_pred read_nl emp_checks.
Proof. repeat(constructor; [intros rho w Model; exists(fun _=>False); split; intros a F; contradiction|]); constructor. Qed.

(* Both pruning queries are valid even for a sound solver. The counterexample
   is conditional only on the solver recognizing this elementary contradiction;
   it does not posit an unsound query result or a global solver axiom. *)
Lemma impossible_pi_entails_anything P rho : Forall(fun p=>prop_meaning p rho)impossible_pi ->prop_meaning P rho.
Proof. intro Path; exact(False_rect _ (Forall_inv Path)). Qed.
Theorem old_rewrite_can_skip_its_only_state_check check Q :
  check impossible_pi(sprop_not(truthy(Lit 1)))=true ->check impossible_pi(truthy(Lit 1))=true ->
  old_exec_rewrite no_pred read_nl(fun _ _=>false)check empty_rewrite_updater 0 10 rewrite_empty QEmp contradiction_rhs PlanAtom 0[]Q=
    (true,emp_checks).
Proof.
  intros TruePruned FalsePruned.
  cbv - [sprop_relation sprop_not truthy]in TruePruned,FalsePruned|-*.
  rewrite TruePruned,FalsePruned; reflexivity.
Qed.
Theorem old_rewrite_passes_despite_a_failing_continuation check :
  symcheck_sound check ->check impossible_pi(sprop_not(truthy(Lit 1)))=true ->check impossible_pi(truthy(Lit 1))=true ->
  old_exec_rewrite no_pred read_nl(fun _ _=>false)check empty_rewrite_updater 0 10 rewrite_empty QEmp contradiction_rhs PlanAtom 0[]
    (fun _ _ ll=>(false,ll))=(true,emp_checks) /\log_valid no_pred read_nl emp_checks.
Proof. intros Sound PruneT PruneF; split; [apply old_rewrite_can_skip_its_only_state_check; assumption|exact emp_checks_valid]. Qed.

Definition rebuild_check := HVC 10(freeze rewrite_empty)(rewrite_rebuild_goal no_pred read_nl
  (State(freeze rewrite_empty)emp_checks)contradiction_rhs).
Lemma impossible_rebuild_check : ~vc_valid no_pred read_nl rebuild_check.
Proof.
  intro Valid; destruct(Valid(fun _=>0)rewrite_world(rewrite_empty_model no_pred read_nl(fun _=>0)))as[po[pc[Model[Heap[Subo[Target Rest]]]]]].
  destruct Target as[p1[p2[D[J[[F Emp]Other]]]]]; exact F.
Qed.
Theorem repaired_rewrite_keeps_the_missing_check check Q :
  check impossible_pi(sprop_not(truthy(Lit 1)))=true ->check impossible_pi(truthy(Lit 1))=true ->
  exec_rewrite no_pred read_nl(fun _ _=>false)check empty_rewrite_updater 0 10 rewrite_empty QEmp contradiction_rhs PlanAtom 0[]Q=
    (true,rebuild_check::emp_checks).
Proof.
  intros PruneT PruneF; cbv - [sprop_relation sprop_not truthy]in PruneT,PruneF|-*.
  rewrite PruneT,PruneF; reflexivity.
Qed.
Theorem repaired_rewrite_rejects_that_execution check Q :
  check impossible_pi(sprop_not(truthy(Lit 1)))=true ->check impossible_pi(truthy(Lit 1))=true ->
  ~log_valid no_pred read_nl(snd(exec_rewrite no_pred read_nl(fun _ _=>false)check empty_rewrite_updater 0 10
    rewrite_empty QEmp contradiction_rhs PlanAtom 0[]Q)).
Proof. intros Pt Pf; rewrite(repaired_rewrite_keeps_the_missing_check check Q Pt Pf); intro Valid; apply impossible_rebuild_check; exact(Forall_inv Valid). Qed.

(* A new existential symbol must be closed in the final target VC. Checking
   that VC at the arbitrary incoming valuation would reject this valid rewrite. *)
Definition witness_rhs := QExists(QAtom(QRelation(fun vs=>vs=[7])[QBound 0])).
Definition witness_attempt := exec_rewrite no_pred read_nl(fun _ _=>false)no_solver empty_rewrite_updater
  0 10 rewrite_empty QEmp witness_rhs PlanAtom 0[](fun next _ ll=>(Nat.eqb next 1,ll)).
Definition witness_log := Eval cbv in snd witness_attempt.
Example witness_rewrite_runs : witness_attempt=(true,witness_log).
Proof. reflexivity. Qed.
Lemma empty_snapshot_every_world pred nl rho w : models pred nl rho rewrite_empty w.
Proof. split; [exists(fun _=>False); split; intros a F; contradiction|]. split; [constructor|]. split; [constructor|]. split; constructor. Qed.
Lemma witness_log_valid : log_valid no_pred read_nl witness_log.
Proof.
  constructor.
  - intros rho w Model; exists(assign_symbol rho 0 7); split; [intros x L; lia|].
    split; [exists(fun _=>False); split; intros a F; contradiction|].
    split; [constructor|]. split; [constructor|]. split; [|constructor].
    constructor; [reflexivity|constructor].
  - constructor.
    + intros rho w Model; exists(fun _=>False),(fun _=>False).
      split; [exact(empty_snapshot_every_world no_pred read_nl rho w)|]. split; [intros a F; contradiction|].
      split; [intros a F; contradiction|]. split; [exists 7; split; [reflexivity|intros a F; contradiction]|].
      split; intros a F; contradiction.
    + exact emp_checks_valid.
Qed.
Theorem existential_rewrite_is_sound : program_post no_pred read_nl(fun _=>0)0 rewrite_world
  (fun next _ ll=>(Nat.eqb next 1,ll)).
Proof.
  destruct(@exec_rewrite_sound no_pred read_nl(fun _=>0)(fun _ _=>false)no_solver empty_rewrite_updater
    0 10 rewrite_empty QEmp witness_rhs PlanAtom 0[](fun next _ ll=>(Nat.eqb next 1,ll))witness_log rewrite_world)
    as[Consumed Post]; try exact Post.
  - exact no_solver_sound.
  - intros id args H; discriminate.
  - exact empty_rewrite_updater_scoped.
  - apply rewrite_empty_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next s ll v H; exact H.
  - exact witness_rewrite_runs.
  - exact witness_log_valid.
Qed.

(* The new pre-produce check does not replace the original final-state check:
   an updater that invents false NL still leaves an invalid VC in the log. *)
Definition false_rewrite_updater : rewrite_updater := fun _ _ _ _ _ _=>[NLAtom 0 []].
Definition false_update_attempt := exec_rewrite no_pred read_nl(fun _ _=>false)no_solver false_rewrite_updater
  0 10 rewrite_empty QEmp QEmp PlanAtom 0[](fun _ _ ll=>(true,ll)).
Lemma false_update_returns_a_check : fst false_update_attempt=true.
Proof. reflexivity. Qed.
Theorem false_update_is_rejected : ~log_valid no_pred read_nl(snd false_update_attempt).
Proof.
  intro Valid; pose proof(Forall_inv Valid)as Final.
  destruct(Final(fun _=>0)rewrite_world(rewrite_empty_model no_pred read_nl(fun _=>0)))as[rho'[Agree Model]].
  destruct Model as[Heap[Opt[Env[Path NL]]]]; exact(Forall_inv NL).
Qed.

(* Acquiring a resource already in the ordinary residual heap is forbidden.
   The check demands separation from that heap, not from the optimistic cache. *)
Definition one_cell := Storage(Cell(Lit 1)0(Some(Lit 7))).
Definition one_residual := State(Snapshot false[][one_cell][][][]) [].
Definition same_cell_rhs := QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 7)))).
Theorem rebuild_cannot_duplicate_an_ordinary_cell pred nl rho w :
  ~rewrite_rebuild_goal pred nl one_residual same_cell_rhs rho w.
Proof.
  intros[po[pc[Model[Heap[Subo[Target[Subc D]]]]]]].
  destruct Heap as[p1[p2[Disjoint[Join[Cell Emp]]]]].
  destruct Cell as[Nonzero[Contents Footprint]].
  destruct Target as[Nz[Val TargetFootprint]].
  apply(D 1).
  - apply(proj2(TargetFootprint 1)); reflexivity.
  - apply(proj2(Join 1)); left; apply(proj2(Footprint 1)); reflexivity.
Qed.
