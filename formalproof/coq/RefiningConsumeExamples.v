From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedReadExpansion MixedConsumeCPS ReadArguments SourceArgumentCompilation
 RefiningLoad RefiningExpressions RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta RefiningPathConsume
 RefiningLoadExamples RefiningArgumentExamples RefiningContextExamples SourceExamples.
Import ListNotations.

Definition pair_runtime := with_eta(with_mode(refined_context shared_bound_path)true)[NLAtom 0[Sym 0;Sym 0]].
Definition retain_pair_consume := consume_refining_path no_pred same_pair_nl(fun _ _=>false)no_solver 0
 unknown_read_state 0 shared_bound_path pair_runtime PlanAtom[](fun _ log=>(true,log)).
Definition retain_pair_log := Eval cbv in snd retain_pair_consume.
Example retain_pair_run : retain_pair_consume=(true,retain_pair_log).
Proof. reflexivity. Qed.
Lemma pair_runtime_nl rho w : models no_pred same_pair_nl rho pair_runtime w ->same_pair_nl 0[rho 0;rho 0]w.
Proof. intros[_[_[_[_ NL]]]]; inversion NL; assumption. Qed.
Lemma retain_pair_read_certificate : vc_valid no_pred same_pair_nl
 (refining_path_vc no_pred same_pair_nl 0 pair_runtime 0 shared_bound_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split.
 - apply pair_runtime_nl,Model.
 - split; [exact Heap|constructor; [cbn; discriminate|constructor]].
Qed.
Lemma retain_pair_transfer_certificate : vc_valid no_pred same_pair_nl
 (HVC 0(freeze pair_runtime)(mixed_goal no_pred same_pair_nl(open_refining_transfer unknown_read_state 0 shared_bound_path))).
Proof.
 intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|].
 apply open_refining_transfer_meaning; split; [apply pair_runtime_nl,Model|].
 split; [intros a F; contradiction|constructor; [cbn; discriminate|constructor]].
Qed.
Lemma retain_pair_log_valid : log_valid no_pred same_pair_nl retain_pair_log.
Proof.
 constructor; [intros rho w Model; constructor; [discriminate|constructor]|].
 constructor; [exact retain_pair_transfer_certificate|].
 constructor; [exact retain_pair_transfer_certificate|].
 constructor; [exact retain_pair_read_certificate|constructor].
Qed.
Example retained_pair_cell_is_still_in_output :
 consume_refining_path no_pred same_pair_nl(fun _ _=>false)no_solver 0 unknown_read_state 0 shared_bound_path
 pair_runtime PlanAtom[](fun out log=>(Nat.eqb(length(h(freeze out)))1,log))=(true,retain_pair_log).
Proof. reflexivity. Qed.
Definition seven_valuation : valuation := fun _=>7.
Lemma pair_runtime_model : models no_pred same_pair_nl seven_valuation pair_runtime initialized_unknown_world.
Proof.
 split.
 - exists(fun a=>a=1); split; [intros a H; exact H|].
   exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split; [|intros a F; contradiction].
   split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - split; [constructor|]. split; [constructor|]. split; [constructor|]. constructor; [reflexivity|constructor].
Qed.
Local Opaque consume_refining_path retain_pair_log.
Theorem retain_pair_preserves_concrete_permission : exists pc out,
 symbolic_models no_pred seven_valuation(freeze out)(transfer initialized_unknown_world pc) /\
 wperm(transfer initialized_unknown_world pc)1.
Proof.
 destruct(@consume_refining_path_sound no_pred same_pair_nl seven_valuation(fun _ _=>false)no_solver 0
 unknown_read_state[Lit 1]shared_bound_arguments 0 0 shared_bound_path pair_runtime initialized_unknown_world PlanAtom[]
 (fun _ log=>(true,log))retain_pair_log no_solver_sound ltac:(intros id args F; discriminate)pair_runtime_model
 ltac:(split; [constructor|discriminate]) (pair_context_model _) shared_bound_path_present
 ltac:(intros s log vc Member; exact Member)retain_pair_run retain_pair_log_valid)
 as[pc[retained[out[ll[lf[Eval[NL[Sub[Delta[Base[Old[Apart[Retained[After Rest]]]]]]]]]]]]]].
 exists pc,out; split; [exact After|]. split; [reflexivity|].
 exact(Delta 1).
Qed.

Theorem unresolved_pair_certificate_invalid : ~vc_valid no_pred same_pair_nl
 (refining_path_vc no_pred same_pair_nl 0 unknown_read_state 0 shared_bound_path).
Proof.
 intro Valid; destruct(Valid zero_valuation initialized_unknown_world(pair_context_model _))as[owned[Sub Full]].
 apply open_refining_context_meaning in Full as[NL Rest]; discriminate NL.
Qed.
Definition fresh_pair_path := RefiningArgumentPath[Sym 0;Sym 0]1(refined_context shared_bound_path)[].
Example fresh_pair_path_present :
 In fresh_pair_path(expand_refining_arguments no_solver fresh_context[Lit 1]shared_bound_arguments 0).
Proof. cbn; auto 10. Qed.
Local Transparent consume_refining_path.
Definition fresh_pair_consume := consume_refining_path no_pred same_pair_nl(fun _ _=>false)no_solver 0
 fresh_context 0 fresh_pair_path pair_runtime(PlanSep PlanAtom PlanAtom)[](fun _ log=>(true,log)).
Definition fresh_pair_log := Eval cbv in snd fresh_pair_consume.
Example fresh_pair_run : fresh_pair_consume=(true,fresh_pair_log).
Proof. reflexivity. Qed.
Lemma fresh_pair_read_certificate : vc_valid no_pred same_pair_nl
 (refining_path_vc no_pred same_pair_nl 0 pair_runtime 0 fresh_pair_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split.
 - apply pair_runtime_nl,Model.
 - split; [exact Heap|constructor].
Qed.
Lemma fresh_pair_log_valid : log_valid no_pred same_pair_nl fresh_pair_log.
Proof.
 constructor; [intros rho w Model; constructor|]. constructor.
 - intros rho w[[owned[Sub[pr[pt[D[J[Cell Rest]]]]]]]Other].
   exists pr; split; [intros a Own; apply Sub,J; left; exact Own|exact Cell].
 - constructor; [exact fresh_pair_read_certificate|].
   constructor; [exact fresh_pair_read_certificate|].
   constructor; [exact fresh_pair_read_certificate|constructor].
Qed.
Example fresh_pair_cell_removed_from_output :
 consume_refining_path no_pred same_pair_nl(fun _ _=>false)no_solver 0 fresh_context 0 fresh_pair_path
 pair_runtime(PlanSep PlanAtom PlanAtom)[](fun out log=>(Nat.eqb(length(h(freeze out)))0,log))=(true,fresh_pair_log).
Proof. reflexivity. Qed.
Local Opaque consume_refining_path fresh_pair_log.
Theorem fresh_pair_transfers_concrete_permission : exists pc out,
 symbolic_models no_pred seven_valuation(freeze out)(transfer initialized_unknown_world pc) /\
 ~wperm(transfer initialized_unknown_world pc)1.
Proof.
 destruct(@consume_refining_path_sound no_pred same_pair_nl seven_valuation(fun _ _=>false)no_solver 0
 fresh_context[Lit 1]shared_bound_arguments 0 0 fresh_pair_path pair_runtime initialized_unknown_world(PlanSep PlanAtom PlanAtom)[]
 (fun _ log=>(true,log))fresh_pair_log no_solver_sound ltac:(intros id args F; discriminate)pair_runtime_model
 ltac:(split; [constructor|discriminate]) (clear_ordinary_context_model(pair_context_model _))fresh_pair_path_present
 ltac:(intros s log vc Member; exact Member)fresh_pair_run fresh_pair_log_valid)
 as[pc[retained[out[ll[lf[Eval[NL[Sub[Delta[Base[Old[Apart[Retained[After Rest]]]]]]]]]]]]]].
 exists pc,out; split; [exact After|]. intros[Own Not]. apply Not.
 destruct Delta as[pr[pt[D[J[[NZ[Read Foot]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
