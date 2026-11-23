From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval PredicateConsume ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 BoundReadExpressions ReadArguments ArgumentCoverage GroundChecker AliasLoad RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters SeededReadCaseExpansion
 RefiningLoadExamples RefiningExplicitExamples NormalizedMixedExamples GroupedPrivateExamples ReadCaseExamples SourceExamples.
Import ListNotations.
Definition source_seed_resources :=Eval cbv in match prepare_read_seed all_positions_true_case 0 with Some rs=>rs|None=>[]end.
Example source_seed_resources_exact :prepare_read_seed all_positions_true_case 0=Some[Storage(Cell(Sym 0)0(Some(Sym 1)))] /\read_seed_next all_positions_true_case 0=5.
Proof. split; reflexivity. Qed.
Definition source_seed_path :=Eval cbv in snd(nth 0(expand_seeded_read_case ground_checker explicit_private_context all_positions_true_case 0)
 ([],RefiningArgumentPath[]0 explicit_private_context[])).
Example source_seed_path_selected :nth_error(expand_seeded_read_case ground_checker explicit_private_context all_positions_true_case 0)0=Some(source_seed_resources,source_seed_path).
Proof. reflexivity. Qed.
Definition source_seed_rho :valuation :=fun x=>if Nat.eq_dec x 0 then 1 else 7.
Example seeded_reads_add_no_duplicate_owner :
 refined_arguments source_seed_path=[Lit 1;Sym 1;Sym 1;Sym 1;Sym 1] /\refined_next source_seed_path=5 /\
 h(freeze(refined_context source_seed_path))=[Storage(Cell(Sym 0)0(Some(Sym 1)));private_two] /\
 refinement_delta(source_seed_resources++h(freeze explicit_private_context))(h(freeze(refined_context source_seed_path)))=[].
Proof. repeat split; reflexivity. Qed.
Lemma source_seed_full_heap :heap_meaning no_pred source_seed_rho(h(freeze(refined_context source_seed_path)))(wmem explicit_world)(fun a=>a=1 \/a=2).
Proof.
 exists(fun a=>a=1),(fun a=>a=2); split; [intros a H K; congruence|]. split; [intro a; reflexivity|].
 split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|apply explicit_private_heap].
Qed.
Lemma source_seed_path_model :models no_pred paired_nl source_seed_rho(refined_context source_seed_path)explicit_world.
Proof.
 split; [exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|exact source_seed_full_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma source_seed_path_checks :seeded_case_checks paired_nl source_seed_rho explicit_world all_positions_true_case 0 source_seed_path.
Proof.
 split; [repeat split; try reflexivity; discriminate|]. split; [reflexivity|repeat constructor; discriminate].
Qed.
Lemma source_seed_read_actual rho :bound_evaluates rho[]explicit_world all_positions_read 7.
Proof. eapply BE_read with(p:=1); [constructor; reflexivity|left; reflexivity|discriminate|reflexivity]. Qed.
Lemma source_seed_case_model rho :read_case_meaning no_pred paired_nl rho[]explicit_world all_positions_true_case(fun a=>a=1).
Proof.
 apply read_case_arguments_meaning; exists[1;7;7;7;7]; split.
 - constructor; [constructor; reflexivity|]. repeat constructor; apply source_seed_read_actual.
 - split.
   + exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
     * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
     * split; [reflexivity|intros a F; contradiction].
   + repeat split; try reflexivity; discriminate.
Qed.
Lemma source_seed_case_locals :argument_locals_covered[][ ](read_case_arguments all_positions_true_case).
Proof. repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I. Qed.
Theorem source_case_resources_available_before_reads :exists rho' rs path,
 agrees_below 0 zero_valuation rho' /\In(rs,path)(expand_seeded_read_case ground_checker explicit_private_context all_positions_true_case 0) /\
 models no_pred paired_nl rho'(refined_context path)explicit_world /\seeded_case_checks paired_nl rho' explicit_world all_positions_true_case 0 path /\
 heap_meaning no_pred rho' rs(wmem explicit_world)(fun a=>a=1).
Proof.
 eapply(@seeded_read_case_coverage no_pred paired_nl zero_valuation ground_checker explicit_private_context explicit_world all_positions_true_case 0(fun a=>a=1)(fun a=>a=2));
 [exact ground_checker_sound|apply grouped_explicit_context_model|intros x F; cbn in F; contradiction|intros x F; cbn in F; contradiction|
 repeat constructor|constructor; [exact I|constructor]|split; exact I|exact source_seed_case_locals|apply source_seed_case_model|apply explicit_private_heap|
 intros a H; right; exact H|intros a H; left; exact H|intros a H K; congruence].
Qed.
Theorem source_seeded_transfer_keeps_private :exists logical_owned transferred retained,
 read_case_meaning no_pred paired_nl zero_valuation[]explicit_world all_positions_true_case logical_owned /\
 subperm logical_owned transferred /\transferred 1 /\retained 2 /\wperm(transfer explicit_world transferred)2.
Proof.
 destruct(@seeded_read_case_partition no_pred paired_nl zero_valuation source_seed_rho ground_checker explicit_private_context explicit_world all_positions_true_case 0
 source_seed_resources source_seed_path(fun a=>a=1 \/a=2)ground_checker_sound
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)ltac:(repeat constructor)ltac:(intros x H; lia)
 ltac:(eapply nth_error_In; exact source_seed_path_selected)source_seed_path_model source_seed_path_checks source_seed_full_heap ltac:(intros a H; exact H))
 as[logical_owned[transferred[retained[Source[Included[Delta[Old[Apart[Join[Sub Keep]]]]]]]]]].
 exists logical_owned,transferred,retained; split; [exact Source|]. split; [exact Included|]. split.
 - destruct Delta as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
 - assert(retained 2)as Own by(destruct Old as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity).
   split; [exact Own|apply Keep,Own].
Qed.

(* A heap-consistent seed is insufficient: the source value reads that heap
   and adds one, so its actual result cannot equal the seeded stored value. *)
Definition inconsistent_seed_case :=ReadSourceCase
 (ReadLeaf(ReadData 0)[BValue(QFree(Lit 1));BUnary S all_positions_read])[].
Definition inconsistent_seed_path :=Eval cbv in snd(nth 0
 (expand_seeded_read_case ground_checker explicit_private_context inconsistent_seed_case 0)
 ([],RefiningArgumentPath[]0 explicit_private_context[])).
Example inconsistent_seed_selected :nth_error
 (expand_seeded_read_case ground_checker explicit_private_context inconsistent_seed_case 0)0=
 Some(source_seed_resources,inconsistent_seed_path).
Proof. reflexivity. Qed.
Example inconsistent_seed_heap_model :models no_pred paired_nl source_seed_rho(refined_context inconsistent_seed_path)explicit_world.
Proof. exact source_seed_path_model. Qed.
Example inconsistent_seed_aliases_hold :refined_arguments_hold source_seed_rho inconsistent_seed_path.
Proof. repeat constructor; discriminate. Qed.
Example inconsistent_seed_rejected :~seeded_case_checks paired_nl source_seed_rho explicit_world inconsistent_seed_case 0 inconsistent_seed_path.
Proof. intros[_[Match _]]; discriminate Match. Qed.
