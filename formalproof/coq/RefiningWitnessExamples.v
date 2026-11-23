From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedMatching
 ReadArguments ArgumentCoverage SourceArgumentCompilation RefiningLoad RefiningArguments RefiningContextNL RefiningPathConsume
 RefiningWitnesses RefiningWitnessConsume RefiningLoadExamples RefiningArgumentExamples RefiningContextExamples
 RefiningConsumeExamples SourceExamples.
Import ListNotations.
Definition literal_pair_path := witness_path 0[Lit 7]shared_bound_path.
Definition literal_runtime := with_heaps pair_runtime[Storage(Cell(Lit 1)0(Some(Lit 7)))][] .
Example selected_shared_path : nth_error(expand_refining_arguments no_solver unknown_read_state[Lit 1]shared_bound_arguments 0)2=Some shared_bound_path.
Proof. reflexivity. Qed.
Example witness_replaces_both_shared_values : refined_arguments literal_pair_path=[Lit 7;Lit 7].
Proof. reflexivity. Qed.
Definition literal_choice_consume := consume_refining_choice no_pred same_pair_nl(fun _ _=>false)no_solver 0
 unknown_read_state[Lit 1]shared_bound_arguments 0 0 2[Lit 7]literal_runtime PlanAtom[](fun _ log=>(true,log)).
Definition literal_choice_log := Eval cbv in snd literal_choice_consume.
Example literal_choice_run : literal_choice_consume=(true,literal_choice_log).
Proof. reflexivity. Qed.
Lemma literal_read_certificate : vc_valid no_pred same_pair_nl
 (refining_path_vc no_pred same_pair_nl 0 literal_runtime 0 literal_pair_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]].
 exists owned; split; [exact Sub|]. apply open_refining_context_meaning; split; [reflexivity|].
 split; [exact Heap|constructor; [cbn; discriminate|constructor]].
Qed.
Lemma literal_transfer_certificate : vc_valid no_pred same_pair_nl
 (HVC 0(freeze literal_runtime)(mixed_goal no_pred same_pair_nl(open_refining_transfer unknown_read_state 0 literal_pair_path))).
Proof.
 intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|].
 apply open_refining_transfer_meaning; split; [reflexivity|].
 split; [intros a F; contradiction|constructor; [cbn; discriminate|constructor]].
Qed.
Lemma literal_choice_log_valid : log_valid no_pred same_pair_nl literal_choice_log.
Proof.
 constructor; [intros rho w Model; constructor; [discriminate|constructor]|].
 constructor; [exact literal_transfer_certificate|].
 constructor; [exact literal_transfer_certificate|].
 constructor; [exact literal_read_certificate|constructor].
Qed.
Lemma literal_runtime_model : models no_pred same_pair_nl seven_valuation literal_runtime initialized_unknown_world.
Proof. exact pair_runtime_model. Qed.
Example missing_witness_rejected :
 consume_refining_choice no_pred same_pair_nl(fun _ _=>false)no_solver 0 unknown_read_state[Lit 1]shared_bound_arguments
 0 0 2[]literal_runtime PlanAtom[](fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Example extra_witness_rejected :
 consume_refining_choice no_pred same_pair_nl(fun _ _=>false)no_solver 0 unknown_read_state[Lit 1]shared_bound_arguments
 0 0 2[Lit 7;Lit 8]literal_runtime PlanAtom[](fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Example nonexistent_path_rejected :
 consume_refining_choice no_pred same_pair_nl(fun _ _=>false)no_solver 0 unknown_read_state[Lit 1]shared_bound_arguments
 0 0 99[Lit 7]literal_runtime PlanAtom[](fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Theorem incorrect_witness_certificate_invalid : ~vc_valid no_pred same_pair_nl
 (refining_path_vc no_pred same_pair_nl 0 literal_runtime 0(witness_path 0[Lit 8]shared_bound_path)).
Proof.
 intro Valid; destruct(Valid seven_valuation initialized_unknown_world literal_runtime_model)as[owned[Sub Full]].
 apply open_refining_context_meaning in Full as[NL Rest]; discriminate NL.
Qed.
Local Opaque consume_refining_choice literal_choice_log.
Theorem literal_witness_consumption_sound : exists owned pc out,
 mixed_meaning no_pred same_pair_nl seven_valuation[]initialized_unknown_world
 (compile_refining_context no_solver unknown_read_state[Lit 1]shared_bound_arguments 0 0)owned /\
 source_argument_nl same_pair_nl seven_valuation[Lit 1]initialized_unknown_world shared_bound_arguments 0 /\
 symbolic_models no_pred seven_valuation(freeze out)(transfer initialized_unknown_world pc) /\
 wperm(transfer initialized_unknown_world pc)1.
Proof.
 destruct(@consume_refining_choice_sound no_pred same_pair_nl seven_valuation(fun _ _=>false)no_solver 0
 unknown_read_state[Lit 1]shared_bound_arguments 0 0 2[Lit 7]literal_runtime initialized_unknown_world PlanAtom[]
 (fun _ log=>(true,log))literal_choice_log no_solver_sound ltac:(intros id args F; discriminate)
 literal_runtime_model ltac:(split; [constructor|discriminate])(pair_context_model _)unknown_read_bounded
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)shared_bound_arguments_scoped
 ltac:(intros s log vc Member; exact Member)literal_choice_run literal_choice_log_valid)
 as[owned[pc[retained[out[ll[lf[Closed[SubFull[Source[Sub[Old[Apart[Retained[After Rest]]]]]]]]]]]]]].
 exists owned,pc,out; split; [exact Closed|]. split; [exact Source|]. split; [exact After|].
 apply Retained; destruct Old as[pr[pt[D[J[[NZ[Memory Foot]]Tail]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
