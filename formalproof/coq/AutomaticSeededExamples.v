From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedProduction MixedMatching MixedConsumeCPS GroundChecker BoundReadExpressions ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningWitnesses
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 SeededReadCaseExpansion SeededReadConsume SeededReadCompilation SeededWitnessConsume SeededReadProduction
 AutomaticSeededSource AutomaticSeededProduction AutomaticSeededConsume
 RefiningLoadExamples RefiningExplicitExamples NormalizedMixedExamples GroupedPrivateExamples ReadCaseExamples ReadSeedExamples SeededWitnessExamples SourceExamples.
Import ListNotations.
Definition automatic_seed_source :=ReadExists(ReadSep
 (ReadAtom(ReadPure(fun values=>values=[9]))[BValue(QBound 0)])all_positions_source).
Definition automatic_seed_cases :=Eval cbv in match automatic_read_source_cases[]automatic_seed_source 1 with
 |Some(cases,_)=>cases|None=>[]end.
Definition automatic_seed_case :=Eval cbv in nth 0 automatic_seed_cases(ReadSourceCase(ReadLeaf ReadEmp[])[]).
Definition automatic_seed_path :=Eval cbv in snd(nth 0
 (expand_seeded_read_case ground_checker explicit_private_context automatic_seed_case 2)
 ([],RefiningArgumentPath[]0 explicit_private_context[])).
Definition automatic_seed_witnesses :=[Lit 9;Lit 9;Lit 1;Lit 7;Lit 7;Lit 7;Lit 7].
Example automatic_seed_binding_ranges :automatic_read_source_cases[]automatic_seed_source 1=Some(automatic_seed_cases,2) /\
 length automatic_seed_cases=2 /\read_seed_next automatic_seed_case 2=8 /\refined_next automatic_seed_path=8 /\
 witness_term 1 automatic_seed_witnesses(Sym 0)=Sym 0 /\
 source_seed_parameters automatic_seed_case 2 1 automatic_seed_witnesses=[Lit 9;Lit 1;Lit 7;Lit 7;Lit 7;Lit 7].
Proof. repeat split; reflexivity. Qed.
Definition automatic_seed_consume :=consume_seeded_source no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context[]automatic_seed_source 1 0 0 automatic_seed_witnesses grouped_explicit_runtime seed_plan[](fun _ log=>(true,log)).
Definition automatic_seed_log :=Eval cbv in snd automatic_seed_consume.
Example automatic_seed_success :automatic_seed_consume=(true,automatic_seed_log).
Proof. reflexivity. Qed.
Example automatic_seed_private_output :consume_seeded_source no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context[]automatic_seed_source 1 0 0 automatic_seed_witnesses grouped_explicit_runtime seed_plan[]
 (fun out log=>(match h(freeze out)with [Storage(Cell(Lit 2)1(Some(Lit 9)))]=>true|_=>false end,log))=(true,automatic_seed_log).
Proof. reflexivity. Qed.
Lemma automatic_seed_full_certificate :vc_valid no_pred paired_nl
 (source_seed_vc no_pred paired_nl 0 grouped_explicit_runtime automatic_seed_case 2 1 automatic_seed_path automatic_seed_witnesses).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply open_seeded_path_meaning; split; [exact Heap|].
 split; [repeat split; try reflexivity; discriminate|]. split; [reflexivity|repeat constructor; discriminate].
Qed.
Lemma automatic_seed_transfer_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze grouped_explicit_runtime)(mixed_goal no_pred paired_nl
 (source_seed_transfer explicit_private_context automatic_seed_case 2 1 automatic_seed_path automatic_seed_witnesses))).
Proof. exact seed_transfer_certificate. Qed.
Lemma automatic_seed_log_valid :log_valid no_pred paired_nl automatic_seed_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; exact I|].
 constructor; [exact automatic_seed_transfer_certificate|].
 constructor; [exact automatic_seed_transfer_certificate|].
 constructor; [exact automatic_seed_full_certificate|constructor].
Qed.
Lemma automatic_seed_selected_storage :forall cases seed c,
 automatic_read_source_cases[]automatic_seed_source 1=Some(cases,seed) ->nth_error cases 0=Some c ->read_spine_storage(read_case_spine c).
Proof. intros cases seed c Generated Choice; inversion Generated; subst; inversion Choice; subst; repeat split; exact I. Qed.
Local Opaque consume_seeded_source automatic_seed_log.
Theorem automatic_seed_original_source_and_private :exists owned logical_owned pc out,
 mixed_meaning no_pred paired_nl zero_valuation[]explicit_world
 (compile_seeded_source ground_checker explicit_private_context[]automatic_seed_source 1)owned /\
 read_source_meaning no_pred paired_nl zero_valuation[]explicit_world automatic_seed_source logical_owned /\subperm logical_owned pc /\
 symbolic_models no_pred zero_valuation(freeze out)(transfer explicit_world pc) /\wperm(transfer explicit_world pc)2.
Proof.
 destruct(@consume_seeded_source_sound no_pred paired_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context[]automatic_seed_source 1 0 0 automatic_seed_witnesses grouped_explicit_runtime explicit_world seed_plan[](fun _ log=>(true,log))automatic_seed_log
 ground_checker_sound(conservative_policy_sound _)(grouped_explicit_runtime_model _)
 ltac:(split; [constructor|discriminate])(grouped_explicit_context_model _)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 automatic_seed_selected_storage ltac:(intros s log vc Member; exact Member)automatic_seed_success automatic_seed_log_valid)
 as[owned[logical_owned[pc[retained[out[ll[lf[Closed[SubFull[Source[Included[Sub[Private[Apart[Keep[After Rest]]]]]]]]]]]]]]]].
 exists owned,logical_owned,pc,out; split; [exact Closed|]. split; [exact Source|]. split; [exact Included|]. split; [exact After|].
 apply Keep; destruct Private as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
Definition automatic_seed_wrong :=[Lit 8;Lit 9;Lit 1;Lit 7;Lit 7;Lit 7;Lit 7].
Theorem automatic_seed_outer_witness_invalid :~vc_valid no_pred paired_nl
 (source_seed_vc no_pred paired_nl 0 grouped_explicit_runtime automatic_seed_case 2 1 automatic_seed_path automatic_seed_wrong).
Proof.
 intro Valid; destruct(Valid zero_valuation explicit_world(grouped_explicit_runtime_model _))as[owned[Sub Formula]].
 apply open_seeded_path_meaning in Formula as[Heap[Constraints[Match Tests]]]; discriminate Match.
Qed.
Lemma automatic_seed_read rho env :bound_evaluates rho env explicit_world all_positions_read 7.
Proof. eapply BE_read with(p:=1); [constructor; reflexivity|left; reflexivity|discriminate|reflexivity]. Qed.
Lemma automatic_seed_original_model rho :read_source_meaning no_pred paired_nl rho[]explicit_world automatic_seed_source(fun a=>a=1).
Proof.
 exists 9,(fun _=>False),(fun a=>a=1); split; [intros a F H; contradiction|]. split; [intro a; tauto|]. split.
 - exists[9]; split; [constructor; [constructor; reflexivity|constructor]|split; [reflexivity|intros a F; contradiction]].
 - exists[7]; split; [constructor; [apply automatic_seed_read|constructor]|]. split; [reflexivity|].
   exists 7; split; [apply automatic_seed_read|]. exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split.
   + exists[1;7]; split; [constructor; [constructor; reflexivity|constructor; [apply automatic_seed_read|constructor]]|].
     split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + exists[7]; split; [constructor; [apply automatic_seed_read|constructor]|split; [reflexivity|intros a F; contradiction]].
Qed.
Lemma automatic_seed_coverage :seeded_source_coverage explicit_private_context[]automatic_seed_source 1.
Proof. repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I. Qed.
Definition automatic_seed_produce :=produce_seeded_source ground_checker explicit_private_context[]automatic_seed_source 1[](fun _ _ log=>(true,log)).
Example automatic_seed_produce_success :automatic_seed_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem automatic_seed_produce_model :exists rho' next out,
 agrees_below 1 zero_valuation rho' /\bounded_state next out /\models no_pred paired_nl rho' out explicit_world.
Proof.
 destruct(@produce_seeded_source_sound no_pred paired_nl zero_valuation ground_checker explicit_private_context explicit_world[]automatic_seed_source 1
 (fun a=>a=1)(fun a=>a=2)[](fun _ _ log=>(true,log))[] ground_checker_sound(grouped_explicit_context_model _)
 ltac:(split; [constructor|reflexivity])ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(repeat constructor; cbn; lia)
 ltac:(constructor; [exact I|constructor])automatic_seed_coverage(automatic_seed_original_model _)
 (explicit_private_heap _)ltac:(intros a H; right; exact H)ltac:(intros a H; left; exact H)ltac:(intros a H K; congruence)
 ltac:(intros next s log vc Member; exact Member)automatic_seed_produce_success ltac:(constructor))
 as[rho'[next[out[pout[owned[ll[lf[A[Le[B[Model Rest]]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
