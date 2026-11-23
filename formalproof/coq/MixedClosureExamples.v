From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS PredicateConsume PredicatePrecision
  ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedSupport ProductionBinders
  MixedAssertions MixedProduction MixedMatching MixedConsumeCPS MixedClosure MixedElaboration
  SourceExamples MixedProductionExamples.
Import ListNotations.
Set Implicit Arguments.

Definition distinct_nl : nl_interpretation := fun _ args _=>match args with[a;b]=>a<>b | _=>False end.
(* Sym 0 is a fresh read value shared by a resource and an NL argument.
   The pre-existing existential witness is deliberately different. *)
Definition shared_fresh_formula := HSep(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Sym 0))))))
  (HExists(HNL 0[QBound 0;QFree(Sym 0)]QEmp)).
Definition shared_closed_formula := HExists(HSep(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QBound 0)))))
  (HExists(HNL 0[QBound 0;QBound 1]QEmp))).
Example shared_closure_computes : close_mixed 0 1 shared_fresh_formula=shared_closed_formula.
Proof. reflexivity. Qed.
Definition shared_valuation : valuation := fun x=>if Nat.eq_dec x 0 then 7 else 3.
Lemma shared_fresh_scoped : below(0+1)(hformula_vars shared_fresh_formula).
Proof. cbn; intros z[H|[H|H]]; [subst; lia|subst; lia|contradiction]. Qed.
Lemma shared_open_meaning : mixed_meaning no_pred distinct_nl shared_valuation[]w_entry shared_fresh_formula(fun a=>a=1).
Proof.
  exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - exists 3; split; [discriminate|intros a F; contradiction].
Qed.
Lemma shared_closed_meaning : mixed_meaning no_pred distinct_nl(fun _=>0)[]w_entry shared_closed_formula(fun a=>a=1).
Proof.
  change(mixed_meaning no_pred distinct_nl(fun _=>0)[]w_entry(close_mixed 0 1 shared_fresh_formula)(fun a=>a=1)).
  apply(close_mixed_meaning no_pred distinct_nl(fun _=>0)0 1[]w_entry shared_fresh_formula(fun a=>a=1)shared_fresh_scoped).
  exists shared_valuation; split; [intros x Lt; lia|exact shared_open_meaning].
Qed.

Definition captured_formula := HExists(HSep(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QBound 0)))))
  (HExists(HNL 0[QBound 0;QBound 0]QEmp))).
Theorem forgetting_binder_depth_changes_meaning rho w p : ~mixed_meaning no_pred distinct_nl rho[]w captured_formula p.
Proof. intros[v[pa[pb[D[J[Cell[z[Different Empty]]]]]]]]; exact(Different eq_refl). Qed.
Example original_outer_binding_is_shifted :
  close_mixed 0 1(HNL 0[QBound 0;QFree(Sym 0)]QEmp)=HExists(HNL 0[QBound 1;QBound 0]QEmp).
Proof. reflexivity. Qed.
Example internal_formal_binder_is_preserved :
  close_mixed 0 1(HPhi(QExists(QAtom(QRelation(fun _=>True)[QBound 0;QFree(Sym 0)]))))=
    HExists(HPhi(QExists(QAtom(QRelation(fun _=>True)[QBound 0;QBound 1])))).
Proof. reflexivity. Qed.

Definition shared_exit := State(Snapshot true[NLAtom 0[Sym 1;Sym 0]]
  [Storage(Cell(Lit 1)0(Some(Sym 0)))][][][]) [].
Example shared_production_exact Q : produce_closed_mixed no_solver mixed_base 0 1 shared_fresh_formula 0[]Q=Q 2 shared_exit[].
Proof. reflexivity. Qed.
Lemma shared_exit_model : models no_pred distinct_nl shared_valuation shared_exit w_entry.
Proof.
  split.
  - exists(fun a=>a=1); split; [intros a H; exact H|].
    exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. constructor; [discriminate|constructor].
Qed.
Definition shared_plan := PlanWitness(QFree(Sym 0))(PlanSep PlanAtom(PlanWitness(QFree(Sym 1))PlanAtom)).
Definition shared_chosen := MCSequence(MCFormal(FSpine(CResource(Storage(Cell(Lit 1)0(Some(Sym 0)))))))
  (MCNL(NLAtom 0[Sym 1;Sym 0])(FSpine CEmp)).
Example shared_match_reuses_one_fresh_witness : normalize_mixed[]shared_closed_formula shared_plan=Some shared_chosen.
Proof. reflexivity. Qed.
Lemma shared_chosen_vc : vc_valid no_pred distinct_nl(HVC 90(freeze shared_exit)(mixed_plan_goal no_pred distinct_nl shared_chosen)).
Proof.
  intros rho w Model.
  destruct(@snapshot_resource_holds no_pred distinct_nl rho(freeze shared_exit)w(Storage(Cell(Lit 1)0(Some(Sym 0))))
    Model(or_introl(or_introl eq_refl)))as[p[Sub Cell]].
  destruct Model as[_[_[_[_ NL]]]]; inversion NL as[|atom atoms Atom Rest]; subst.
  exists p; split; [exact Sub|]. exists p,(fun _=>False); split; [intros a H F; contradiction|].
  split; [intro a; tauto|]. split; [exact Cell|]. split; [exact Atom|intros a F; contradiction].
Qed.
Lemma shared_original_vc : vc_valid no_pred distinct_nl(HVC 90(freeze shared_exit)(mixed_goal no_pred distinct_nl shared_closed_formula)).
Proof.
  intros rho w Model; destruct(@shared_chosen_vc rho w Model)as[p[Sub Target]]. exists p; split; [exact Sub|].
  exact(@normalize_mixed_sound shared_closed_formula no_pred distinct_nl rho[]shared_plan shared_chosen w p shared_match_reuses_one_fresh_witness Target).
Qed.
Definition shared_consume_attempt := consume_closed_mixed no_pred distinct_nl(fun _ _=>false)no_solver(fun _=>false)90
  shared_exit 0 1 shared_fresh_formula shared_plan[](fun out ll=>(Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Definition shared_consume_log := Eval cbv in snd shared_consume_attempt.
Example shared_consume_computes : shared_consume_attempt=(true,shared_consume_log) /\length shared_consume_log=3.
Proof. split; reflexivity. Qed.
Lemma shared_consume_log_valid : log_valid no_pred distinct_nl shared_consume_log.
Proof.
  constructor.
  - intros rho w Model; exact(@snapshot_resource_holds no_pred distinct_nl rho _ w(Storage(Cell(Lit 1)0(Some(Sym 0))))
      Model(or_introl(or_introl eq_refl))).
  - constructor; [exact shared_chosen_vc|]. constructor; [exact shared_original_vc|constructor].
Qed.
Theorem shared_consumption_is_sound : exists pc out ll lf,
  subperm pc(wperm w_entry) /\expanded_mixed_meaning no_pred distinct_nl shared_valuation 0[]w_entry shared_fresh_formula pc /\
  symbolic_models no_pred shared_valuation(freeze out)(transfer w_entry pc) /\heap_wf(freeze out) /\
  (Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0,ll)=(true,lf) /\
  log_valid no_pred distinct_nl ll /\log_valid no_pred distinct_nl lf.
Proof.
  apply(@consume_closed_mixed_sound no_pred distinct_nl shared_valuation(fun _ _=>false)no_solver(fun _=>false)90 shared_exit w_entry
    0 1 shared_fresh_formula shared_plan[](fun out ll=>(Nat.eqb(length(h(freeze out)))0 && Nat.eqb(length(hopt(freeze out)))0,ll))shared_consume_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - exact shared_exit_model.
  - split; [constructor|discriminate].
  - exact shared_fresh_scoped.
  - intros out ll v Member; exact Member.
  - exact(proj1 shared_consume_computes).
  - exact shared_consume_log_valid.
Qed.

(* A capture bug can also ACCEPT a false target, not merely reject a true one.
   Actual cell value = 7; old witness = 3; correct NL requires 3 = 7.
   Capturing the fresh reference under the old binder instead asks 3 = 3. *)
Definition equal_nl : nl_interpretation := fun _ args _=>match args with[a;b]=>a=b | _=>False end.
Definition witness_three := QAtom(QRelation(fun args=>args=[3])[QBound 0]).
Definition equal_open_formula := HSep(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Sym 0))))))
  (HExists(HNL 0[QBound 0;QFree(Sym 0)]witness_three)).
Definition equal_captured_formula := HExists(HSep(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QBound 0)))))
  (HExists(HNL 0[QBound 0;QBound 0]witness_three))).
Lemma captured_false_target_becomes_true rho :
  mixed_meaning no_pred equal_nl rho[]w_entry equal_captured_formula(fun a=>a=1).
Proof.
  exists 7; exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
  split; [intro a; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - exists 3; split; [reflexivity|]. split; [reflexivity|intros a F; contradiction].
Qed.
Theorem correct_closure_rejects_that_target rho p :
  ~mixed_meaning no_pred equal_nl rho[]w_entry(close_mixed 0 1 equal_open_formula)p.
Proof.
  intros[v[pa[pb[D[J[[Nonzero[Memory Own]][z[Equal[Three Empty]]]]]]]]].
  change(Some(0,Some 7)=Some(0,Some v))in Memory.
  change(z=v)in Equal; change([z]=[3])in Three; congruence.
Qed.
Theorem capture_would_change_soundness rho :
  mixed_meaning no_pred equal_nl rho[]w_entry equal_captured_formula(fun a=>a=1) /\
  ~mixed_meaning no_pred equal_nl rho[]w_entry(close_mixed 0 1 equal_open_formula)(fun a=>a=1).
Proof. split; [apply captured_false_target_becomes_true|apply correct_closure_rejects_that_target]. Qed.
Example shared_wellformed_uses_disjoint_symbol_ranges :
  well_formed_closed_mixed no_solver mixed_base 0 1 shared_fresh_formula 0[]
    (fun next _ log=>(Nat.eqb next 4,log))=(true,[]).
Proof. reflexivity. Qed.
