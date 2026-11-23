From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedProduction MixedMatching MixedConsumeCPS GroundChecker ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningWitnesses
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 SeededReadCaseExpansion SeededReadConsume SeededReadCompilation SeededWitnessConsume SeededReadProduction
 RefiningLoadExamples RefiningExplicitExamples NormalizedMixedExamples GroupedPrivateExamples ReadCaseExamples ReadSeedExamples SourceExamples.
Import ListNotations.
Definition seed_witnesses :=[Lit 1;Lit 7;Lit 7;Lit 7;Lit 7].
Definition seed_literal_path :=witness_path 0 seed_witnesses source_seed_path.
Example seed_shared_witnesses_exact :
 witness_seed_parameters all_positions_true_case 0 seed_witnesses=seed_witnesses /\
 refined_arguments seed_literal_path=[Lit 1;Lit 7;Lit 7;Lit 7;Lit 7] /\
 h(freeze(refined_context seed_literal_path))=[Storage(Cell(Lit 1)0(Some(Lit 7)));private_two].
Proof. repeat split; reflexivity. Qed.
Definition seed_plan :=PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom PlanAtom)).
Definition seed_consume :=consume_seeded_choice no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context all_positions_true_case 0 0 seed_witnesses grouped_explicit_runtime seed_plan[](fun _ log=>(true,log)).
Definition seed_log :=Eval cbv in snd seed_consume.
Example seed_consume_success :seed_consume=(true,seed_log).
Proof. reflexivity. Qed.
Example seed_consume_private_output :consume_seeded_choice no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context all_positions_true_case 0 0 seed_witnesses grouped_explicit_runtime seed_plan[]
 (fun out log=>(match h(freeze out)with [Storage(Cell(Lit 2)1(Some(Lit 9)))]=>true|_=>false end,log))=(true,seed_log).
Proof. reflexivity. Qed.
Example seed_wrong_arity_rejected :consume_seeded_choice no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context all_positions_true_case 0 0[Lit 1;Lit 7]grouped_explicit_runtime seed_plan[](fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Lemma seed_full_certificate :vc_valid no_pred paired_nl
 (witnessed_seed_vc no_pred paired_nl 0 grouped_explicit_runtime all_positions_true_case 0 source_seed_path seed_witnesses).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply open_seeded_path_meaning; split; [exact Heap|].
 split; [repeat split; try reflexivity; discriminate|]. split; [reflexivity|repeat constructor; discriminate].
Qed.
Lemma seed_transfer_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze grouped_explicit_runtime)(mixed_goal no_pred paired_nl
 (witnessed_seed_transfer explicit_private_context all_positions_true_case 0 source_seed_path seed_witnesses))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Cell Tail]]]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply witnessed_seed_transfer_meaning; split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - repeat constructor; reflexivity.
Qed.
Lemma seed_log_valid :log_valid no_pred paired_nl seed_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; exact I|].
 constructor; [exact seed_transfer_certificate|].
 constructor; [exact seed_transfer_certificate|].
 constructor; [exact seed_full_certificate|constructor].
Qed.
Local Opaque consume_seeded_choice seed_log.
Theorem seed_actual_source_and_retention :exists owned logical_owned pc out,
 mixed_meaning no_pred paired_nl zero_valuation[]explicit_world
 (compile_seeded_case ground_checker explicit_private_context all_positions_true_case 0)owned /\
 read_case_meaning no_pred paired_nl zero_valuation[]explicit_world all_positions_true_case logical_owned /\subperm logical_owned pc /\
 symbolic_models no_pred zero_valuation(freeze out)(transfer explicit_world pc) /\wperm(transfer explicit_world pc)2.
Proof.
 destruct(@consume_seeded_choice_sound no_pred paired_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context all_positions_true_case 0 0 seed_witnesses grouped_explicit_runtime explicit_world seed_plan[](fun _ log=>(true,log))seed_log
 ground_checker_sound(conservative_policy_sound _)(grouped_explicit_runtime_model _)
 ltac:(split; [constructor|discriminate])(grouped_explicit_context_model _)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)ltac:(repeat constructor)ltac:(split; exact I)
 ltac:(intros s log vc Member; exact Member)seed_consume_success seed_log_valid)
 as[owned[logical_owned[pc[retained[out[ll[lf[Closed[SubFull[Source[Included[Sub[Private[Apart[Keep[After Rest]]]]]]]]]]]]]]]].
 exists owned,logical_owned,pc,out; split; [exact Closed|]. split; [exact Source|]. split; [exact Included|]. split; [exact After|].
 apply Keep; destruct Private as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
Definition seed_wrong_values :=[Lit 1;Lit 7;Lit 8;Lit 7;Lit 7].
Theorem seed_inconsistent_witness_certificate_invalid :~vc_valid no_pred paired_nl
 (witnessed_seed_vc no_pred paired_nl 0 grouped_explicit_runtime all_positions_true_case 0 source_seed_path seed_wrong_values).
Proof.
 intro Valid; destruct(Valid zero_valuation explicit_world(grouped_explicit_runtime_model _))as[owned[Sub Formula]].
 apply open_seeded_path_meaning in Formula as[Heap[Conditions[Match Tests]]]; discriminate Match.
Qed.
Definition seed_produce :=produce_seeded_case ground_checker explicit_private_context all_positions_true_case 0[](fun _ _ log=>(true,log)).
Example seed_produce_success :seed_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem seed_produce_model :exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models no_pred paired_nl rho' out explicit_world.
Proof.
 destruct(@produce_seeded_case_sound no_pred paired_nl zero_valuation ground_checker explicit_private_context explicit_world all_positions_true_case 0
 (fun a=>a=1)(fun a=>a=2)[](fun _ _ log=>(true,log))[] ground_checker_sound(grouped_explicit_context_model _)
 ltac:(split; [constructor|reflexivity])ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(repeat constructor)ltac:(constructor; [exact I|constructor])ltac:(split; exact I)source_seed_case_locals(source_seed_case_model _)
 (explicit_private_heap _)ltac:(intros a H; right; exact H)ltac:(intros a H; left; exact H)ltac:(intros a H K; congruence)
 ltac:(intros next s log vc Member; exact Member)seed_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
