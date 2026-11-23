From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions MixedAssertions MixedMatching MixedConsumeCPS MemoryFrame PredicateFormulaLocality
 SourceExamples RefiningLoadExamples RecursiveReadPredicates NLFootprintSupport SupportedRecursiveConsume.
Import ListNotations.
Definition supported_cell t :=HSep(HNL 0[t]QEmp)(HPhi(QAtom(QData t 0(Some(QFree(Lit 7)))))).
Lemma supported_cell_certificate pred rho env w p t :mixed_meaning pred read_nl rho env w(supported_cell t)p ->
 mixed_supported pred read_nl read_nl_demand rho env w(supported_cell t)p.
Proof.
 unfold supported_cell,mixed_supported; cbn[mixed_meaning]; unfold sep.
 intros[pa[pb[D[J[A Data]]]]].
 cbn in A,Data|-*; destruct(eval_qterm rho env t)as[a|]eqn:E; [|contradiction].
 destruct A as[NL Empty]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; [|exact Data].
 split; [split; [exact NL|]|exact Empty]. constructor; [|constructor].
 apply J; right; destruct Data as[N[C Own]]; apply Own; reflexivity.
Qed.
Definition supported_exists :=HExists(supported_cell(QBound 0)).
Theorem supported_exists_certificate pred rho env w p :mixed_meaning pred read_nl rho env w supported_exists p ->
 mixed_supported pred read_nl read_nl_demand rho env w supported_exists p.
Proof. intros[v Body]; exists v; apply supported_cell_certificate,Body. Qed.
Theorem supported_cell_goal_valid pred s t :vc_valid pred read_nl(HVC 0(freeze s)(mixed_support_goal pred read_nl read_nl_demand(supported_cell t))).
Proof. intros rho w Model p Sub Body; apply supported_cell_certificate,Body. Qed.
Definition unsupported_read :=HNL 0[QFree(Lit 1)]QEmp.
Lemma unsupported_read_model pred :mixed_meaning pred read_nl predicate_zero_valuation[]initialized_unknown_world unsupported_read(fun _=>False).
Proof. split; [split; [reflexivity|split; [discriminate|exists 7; reflexivity]]|intros a F; contradiction]. Qed.
Theorem missing_read_ownership_rejected pred :~vc_valid pred read_nl
 (HVC 0(freeze owned_predicate_context)(mixed_support_goal pred read_nl read_nl_demand unsupported_read)).
Proof.
 intro Valid; specialize(Valid predicate_zero_valuation initialized_unknown_world(owned_predicate_context_model _ _ _ _)
 (fun _=>False)ltac:(intros a F; contradiction)(unsupported_read_model pred)).
 destruct Valid as[[NL Support]Empty]; inversion Support; contradiction.
Qed.
Definition support_input :=State(Snapshot true[NLAtom 0[Lit 1]][Storage(Cell(Lit 1)0(Some(Lit 7)))][][][])[] .
Definition support_attempt :=consume_supported_mixed no_pred read_nl read_nl_demand(fun _ _=>false)no_solver(fun _=>false)0
 support_input(supported_cell(QFree(Lit 1)))(PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log)).
Definition support_log :=Eval cbv in snd support_attempt.
Example support_run_success :support_attempt=(true,support_log).
Proof. reflexivity. Qed.
Example support_log_length :length support_log=4.
Proof. reflexivity. Qed.

Lemma support_original_goal :vc_valid no_pred read_nl(HVC 0(freeze support_input)
 (mixed_goal no_pred read_nl(supported_cell(QFree(Lit 1))))).
Proof.
 intros rho w Model.
 destruct(@snapshot_resource_holds no_pred read_nl rho(freeze support_input)w(Storage(Cell(Lit 1)0(Some(Lit 7))))Model
 ltac:(left; left; reflexivity))as[p[Sub Data]].
 exists p; split; [exact Sub|]. exists(fun _=>False),p; split; [intros a F; contradiction|].
 split; [intro a; tauto|]. split; [|exact Data]. split; [|intros a F; contradiction].
 destruct Data as[N[C Own]]; split; [apply Sub,Own; reflexivity|]. split; [exact N|exists 7; exact C].
Qed.
Theorem support_log_valid :log_valid no_pred read_nl support_log.
Proof.
 constructor.
 - intros rho w Model; exact(@snapshot_resource_holds no_pred read_nl rho(freeze support_input)w(Storage(Cell(Lit 1)0(Some(Lit 7))))Model
   ltac:(left; left; reflexivity)).
 - constructor; [exact support_original_goal|]. constructor; [exact support_original_goal|].
   constructor; [exact(supported_cell_goal_valid no_pred support_input(QFree(Lit 1)))|constructor].
Qed.
Lemma support_input_model :models no_pred read_nl predicate_zero_valuation support_input initialized_unknown_world.
Proof.
 split.
 - exists(fun a=>a=1); split; [intros a H; exact H|]. exists(fun a=>a=1),(fun _=>False).
   split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
   + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [constructor|]. split; [constructor|]. split; [constructor|]. constructor; [|constructor].
   split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
Qed.
Theorem supported_consumption_transfers_read_cell :exists pc out ll lf,
 pc 1 /\mixed_meaning no_pred read_nl predicate_zero_valuation[](World m_entry pc(fun _=>None))(supported_cell(QFree(Lit 1)))pc /\
 symbolic_models no_pred predicate_zero_valuation(freeze out)(transfer initialized_unknown_world pc) /\
 (fun _ log=>(true,log))out ll=(true,lf) /\log_valid no_pred read_nl lf.
Proof.
 destruct(@consume_supported_mixed_sound no_pred read_nl read_nl_demand predicate_zero_valuation(fun _ _=>false)no_solver(fun _=>false)0
 support_input initialized_unknown_world(supported_cell(QFree(Lit 1)))(PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log))support_log
 no_solver_sound(conservative_policy_sound _ )support_input_model ltac:(split; [constructor|reflexivity])
 ltac:(intros s log vc Member; exact Member)support_run_success support_log_valid)
 as(pc & out & ll & lf & Sub & Body & Model & Wf & Next & Vl & Vf).
 assert(predicates_local no_pred)as Local by(intros id args; apply emp_local).
 pose proof(@mixed_supported_restrict no_pred read_nl read_nl_demand predicate_zero_valuation[]initialized_unknown_world
 (supported_cell(QFree(Lit 1)))pc Local read_nl_demand_sound Sub Body)as Restricted.
 exists pc,out,ll,lf; split; [|split; [exact Restricted|split; [exact Model|split; [exact Next|exact Vf]]]].
 destruct Body as[pa[pb[D[J[[[NL Support]Empty]Data]]]]]; inversion Support; assumption.
Qed.
Definition unsupported_attempt :=consume_supported_mixed no_pred read_nl read_nl_demand(fun _ _=>false)no_solver(fun _=>false)0
 support_input unsupported_read PlanAtom[](fun _ log=>(true,log)).
Definition unsupported_log :=Eval cbv in snd unsupported_attempt.
Example unsupported_symbolic_run :unsupported_attempt=(true,unsupported_log).
Proof. reflexivity. Qed.
Theorem unsupported_log_invalid :~log_valid no_pred read_nl unsupported_log.
Proof.
 intro Valid.
 destruct(@consume_supported_mixed_sound no_pred read_nl read_nl_demand predicate_zero_valuation(fun _ _=>false)no_solver(fun _=>false)0
 support_input initialized_unknown_world unsupported_read PlanAtom[](fun _ log=>(true,log))unsupported_log
 no_solver_sound(conservative_policy_sound _)support_input_model ltac:(split; [constructor|reflexivity])
 ltac:(intros s log vc Member; exact Member)unsupported_symbolic_run Valid)
 as(pc & out & ll & lf & Sub & Body & Rest).
 destruct Body as[[NL Support]Empty]; inversion Support; subst; apply(Empty 1); assumption.
Qed.
