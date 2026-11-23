From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction BoundReadExpressions ReadArguments ArgumentCoverage GroundChecker
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL
 ReadSourceAssertions ReadSourcePreparation ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadCaseExpansion
 RefiningLoadExamples SourceExamples NormalizedMixedExamples.
Import ListNotations.
Definition all_positions_read :=BRead(BValue(QFree(Lit 1)))0.
Definition all_positions_source :=ReadNL 0[all_positions_read]
 (ReadIf all_positions_read
  (ReadSep(ReadAtom(ReadData 0)[BValue(QFree(Lit 1));all_positions_read])
          (ReadAtom(ReadPure(fun vs=>vs=[7]))[all_positions_read]))
  (ReadAtom ReadEmp[])).
Definition all_positions_cases :=Eval cbv in match automatic_read_source_cases[]all_positions_source 0 with Some(cases,_)=>cases|None=>[]end.
Example all_positions_cases_generated :automatic_read_source_cases[]all_positions_source 0=Some(all_positions_cases,0).
Proof. reflexivity. Qed.
Example all_positions_two_alternatives :length all_positions_cases=2 /\map(fun c=>length(read_case_arguments c))all_positions_cases=[5;2].
Proof. split; reflexivity. Qed.
Lemma all_positions_scoped :read_formula_scoped 0 all_positions_source.
Proof. repeat constructor. Qed.
Lemma all_positions_bounded :below 0(read_formula_vars all_positions_source).
Proof. intros x F; cbn in F; contradiction. Qed.
Lemma all_positions_locals :read_source_locals_covered unknown_read_state[]all_positions_source 0.
Proof.
 unfold read_source_locals_covered; rewrite all_positions_cases_generated.
 repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I.
Qed.
Lemma all_positions_eval rho :bound_evaluates rho[]initialized_unknown_world all_positions_read 7.
Proof. eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity]. Qed.
Lemma all_positions_source_model rho :read_source_meaning no_pred paired_nl rho[]initialized_unknown_world all_positions_source(fun a=>a=1).
Proof.
 exists[7]; split; [constructor; [apply all_positions_eval|constructor]|]. split; [reflexivity|].
 exists 7; split; [apply all_positions_eval|]. exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split.
 - exists[1;7]; split; [constructor; [constructor; reflexivity|constructor; [apply all_positions_eval|constructor]]|].
   split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - exists[7]; split; [constructor; [apply all_positions_eval|constructor]|split; [reflexivity|intros a F; contradiction]].
Qed.
Lemma all_positions_context_model rho :models no_pred paired_nl rho unknown_read_state initialized_unknown_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; exact H|apply unknown_read_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem all_positions_actual_coverage :exists rho' c path,agrees_below 0 zero_valuation rho' /\
 In(c,path)(expand_read_source ground_checker unknown_read_state[]all_positions_source 0) /\
 models no_pred paired_nl rho'(refined_context path)initialized_unknown_world /\
 read_case_path_result no_pred paired_nl rho' initialized_unknown_world c path(fun a=>a=1).
Proof.
 eapply automatic_read_source_coverage; [exact ground_checker_sound|apply all_positions_context_model|exact unknown_read_bounded|
 intros x F; contradiction|exact all_positions_bounded|exact all_positions_scoped|constructor; [exact I|constructor]|
 exact all_positions_locals|apply all_positions_source_model].
Qed.
Definition all_positions_true_case :=Eval cbv in nth 0 all_positions_cases(ReadSourceCase(ReadLeaf ReadEmp[])[]).
Definition all_positions_false_case :=Eval cbv in nth 1 all_positions_cases(ReadSourceCase(ReadLeaf ReadEmp[])[]).
Definition all_positions_shared_path :=Eval cbv in nth 4(expand_read_case ground_checker unknown_read_state all_positions_true_case 0)(RefiningArgumentPath[]0 unknown_read_state[]).
Example all_positions_selected_path :nth_error(expand_read_case ground_checker unknown_read_state all_positions_true_case 0)4=Some all_positions_shared_path.
Proof. reflexivity. Qed.
Example all_positions_share_one_witness_and_owner :
 refined_arguments all_positions_shared_path=[Lit 1;Sym 0;Sym 0;Sym 0;Sym 0] /\
 refined_next all_positions_shared_path=1 /\length(h(freeze(refined_context all_positions_shared_path)))=1 /\
 refinement_delta(h(freeze unknown_read_state))(h(freeze(refined_context all_positions_shared_path)))=[].
Proof. repeat split; reflexivity. Qed.
Definition all_positions_rho :valuation :=fun _=>7.
Lemma all_positions_path_model :models no_pred paired_nl all_positions_rho(refined_context all_positions_shared_path)initialized_unknown_world.
Proof.
 split.
 - exists(fun a=>a=1); split; [intros a H; exact H|].
   exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
   + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma all_positions_path_result :read_case_path_result no_pred paired_nl all_positions_rho initialized_unknown_world
 all_positions_true_case all_positions_shared_path(fun a=>a=1).
Proof.
 split.
 - split.
   + exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
     * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
     * split; [reflexivity|intros a F; contradiction].
   + repeat split; try reflexivity; discriminate.
 - repeat constructor; discriminate.
Qed.
Lemma all_positions_path_in_automatic :In(all_positions_true_case,all_positions_shared_path)
 (expand_read_source ground_checker unknown_read_state[]all_positions_source 0).
Proof.
 unfold expand_read_source; rewrite all_positions_cases_generated; apply in_flat_map; exists all_positions_true_case; split.
 - left; reflexivity.
 - apply in_map; eapply nth_error_In; exact all_positions_selected_path.
Qed.
Theorem automatic_shared_path_reflects_source :read_source_meaning no_pred paired_nl zero_valuation[]initialized_unknown_world all_positions_source(fun a=>a=1).
Proof.
 exact(@automatic_read_source_reflection no_pred paired_nl zero_valuation all_positions_rho ground_checker unknown_read_state initialized_unknown_world[]
 all_positions_source 0 all_positions_true_case all_positions_shared_path(fun a=>a=1)ground_checker_sound unknown_read_bounded
 ltac:(intros x F; contradiction)all_positions_bounded ltac:(intros x H; lia)all_positions_path_in_automatic all_positions_path_model all_positions_path_result).
Qed.
Lemma all_positions_read_value rho value :bound_evaluates rho[]initialized_unknown_world all_positions_read value ->value=7.
Proof.
 intro Eval; pose proof(all_positions_eval rho)as Seven.
 apply(@resolved_bound_evaluation all_positions_read[](CRead(CAtom(EValue(Lit 1)))0)rho initialized_unknown_world value eq_refl)in Eval.
 apply(@resolved_bound_evaluation all_positions_read[](CRead(CAtom(EValue(Lit 1)))0)rho initialized_unknown_world 7 eq_refl)in Seven.
 eapply cevaluates_deterministic; eassumption.
Qed.
Theorem false_read_guard_case_has_no_model rho p :~read_case_meaning no_pred paired_nl rho[]initialized_unknown_world all_positions_false_case p.
Proof.
 intros[Spine Conditions]; inversion Conditions as[|a rest NL Rest]; subst; inversion Rest as[|g tail Guard Tail]; subst.
 destruct Guard as[v[Eval Zero]]; pose proof(@all_positions_read_value rho v Eval)as Value; cbn in Zero; congruence.
Qed.
From HybridQCP Require Import ReadSourcePreparationExamples.
Definition nested_auto_cases :=Eval cbv in match automatic_read_source_cases[]nested_read_source 1 with Some(cases,_)=>cases|None=>[]end.
Example nested_auto_generated :automatic_read_source_cases[]nested_read_source 1=Some(nested_auto_cases,3).
Proof. reflexivity. Qed.
Lemma nested_auto_locals :read_source_locals_covered unknown_read_state[]nested_read_source 1.
Proof.
 unfold read_source_locals_covered; rewrite nested_auto_generated.
 repeat constructor; intros resolved Eq; cbn in Eq; inversion Eq; subst; exact I.
Qed.
Lemma nested_auto_context_model :models no_pred nested_nl nested_rho unknown_read_state initialized_unknown_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; exact H|apply unknown_read_heap]|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem nested_automatic_reads_preserve_reserved_symbols :exists rho' c path,
 rho' 0=1 /\3<=refined_next path /\
 In(c,path)(expand_read_source ground_checker unknown_read_state[]nested_read_source 1) /\
 models no_pred nested_nl rho'(refined_context path)initialized_unknown_world /\
 read_case_path_result no_pred nested_nl rho' initialized_unknown_world c path(fun a=>a=1).
Proof.
 destruct(@automatic_read_source_coverage no_pred nested_nl nested_rho ground_checker unknown_read_state initialized_unknown_world[]nested_read_source 1(fun a=>a=1)
 ground_checker_sound nested_auto_context_model ltac:(intros x H; cbn in H; contradiction)
 ltac:(intros x F; contradiction)nested_source_bound nested_source_scoped ltac:(constructor; [exact I|constructor])nested_auto_locals nested_source_model)
 as[rho'[c[path[Agree[Member[Out Result]]]]]].
 assert(3<=refined_next path)as Next.
 { pose proof Member as M; unfold expand_read_source in M; rewrite nested_auto_generated in M.
   apply in_flat_map in M as[chosen[Case M]]; apply in_map_iff in M as[p[Eq Path]]; inversion Eq; subst.
   destruct(@automatic_read_cases_bounded[]nested_read_source 1 nested_auto_cases 3 ltac:(intros x F; contradiction)nested_source_bound nested_auto_generated)
   as[Le[Bounds Scopes]]; apply Forall_forall with(x:=c)in Bounds; [|exact Case].
   exact(proj1(@read_case_expansion_bounded ground_checker unknown_read_state c 3 path ltac:(intros x H; cbn in H; contradiction)Bounds Path)). }
 exists rho',c,path; split; [rewrite (Agree 0 ltac:(lia)); reflexivity|]. split; [exact Next|auto].
Qed.
