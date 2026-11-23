From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction ProductionBinders QuantifiedAssertions QuantifiedSupport Expand ControlExpansion AliasLoad
 BoundReadExpressions ReadArguments ArgumentCoverage SourceArgumentCompilation MixedAssertions MixedProduction MixedMatching MixedConsumeCPS GroundChecker
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningWitnesses
 GroupedReadArguments GroupedReadCompilation GroupedPrivateConsume GroupedExplicitResources
 RefiningLoadExamples RefiningArgumentExamples RefiningExplicitExamples NormalizedMixedExamples GroupedReadExamples SourceExamples.
Import ListNotations.
Definition private_groups :=[SourceNLGroup 0[repeated_bound_read];SourceNLGroup 1[repeated_bound_read;BRead(BValue(QFree(Lit 2)))1]].
Definition private_group_nl :nl_interpretation :=fun id values _=>if Nat.eq_dec id 0 then values=[7]else values=[7;9].
Definition private_group_runtime :=State(Snapshot true[NLAtom 0[Lit 7];NLAtom 1[Lit 7;Lit 9]]
 [private_two;Storage(Cell(Lit 1)0(Some(Lit 7)))][][][])[] .
Definition private_group_paths :=Eval cbv in expand_refining_arguments ground_checker unknown_read_state[Lit 1](flatten_groups private_groups)0.
Definition private_group_raw :=Eval cbv in nth 2 private_group_paths(RefiningArgumentPath[]0 unknown_read_state[]).
Definition private_group_literal :=witness_path 0[Lit 7;Lit 9]private_group_raw.
Example private_group_choice :nth_error(expand_refining_arguments ground_checker unknown_read_state[Lit 1](flatten_groups private_groups)0)2=Some private_group_raw.
Proof. reflexivity. Qed.
Example private_group_partition :
 refinement_delta(h(freeze unknown_read_state))(h(freeze(refined_context private_group_literal)))=[private_two] /\
 refinement_base(h(freeze unknown_read_state))(h(freeze(refined_context private_group_literal)))=[Storage(Cell(Lit 1)0(Some(Lit 7)))] /\
 refined_arguments private_group_literal=[Lit 7;Lit 7;Lit 9].
Proof. repeat split; reflexivity. Qed.
Definition private_group_plan :=PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom PlanAtom))).
Definition private_group_consume :=consume_grouped_choice no_pred private_group_nl conservative_policy ground_checker 0
 unknown_read_state[Lit 1]private_groups 0 2[Lit 7;Lit 9]private_group_runtime private_group_plan[](fun _ log=>(true,log)).
Definition private_group_log :=Eval cbv in snd private_group_consume.
Example private_group_success :private_group_consume=(true,private_group_log).
Proof. reflexivity. Qed.
Lemma private_group_read_certificate :vc_valid no_pred private_group_nl
 (grouped_path_vc no_pred private_group_nl 0 private_group_runtime private_groups private_group_literal).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply open_grouped_path_meaning; split; [repeat split; reflexivity|].
 split; [exact Heap|repeat constructor; discriminate].
Qed.
Lemma private_group_transfer_certificate :vc_valid no_pred private_group_nl
 (HVC 0(freeze private_group_runtime)(mixed_goal no_pred private_group_nl(open_grouped_transfer unknown_read_state private_groups private_group_literal))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Cell Tail]]]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply open_grouped_transfer_meaning; split; [repeat split; reflexivity|]. split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - repeat constructor; discriminate.
Qed.
Lemma private_group_log_valid :log_valid no_pred private_group_nl private_group_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; repeat constructor; discriminate|].
 constructor; [exact private_group_transfer_certificate|].
 constructor; [exact private_group_transfer_certificate|].
 constructor; [exact private_group_read_certificate|constructor].
Qed.
Lemma private_group_context_model rho :models no_pred private_group_nl rho unknown_read_state explicit_world.
Proof.
 split.
 - exists(fun a=>a=1); split; [intros a H; left; exact H|].
   exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split.
   + split; [discriminate|]. split; [exists(Some 7); reflexivity|intro a; reflexivity].
   + intros a F; contradiction.
 - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma private_group_runtime_model rho :models no_pred private_group_nl rho private_group_runtime explicit_world.
Proof.
 split.
 - exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
   exists(fun a=>a=2),(fun a=>a=1); split; [intros a A B; congruence|].
   split; [intro a; tauto|]. split.
   + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
   + exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
     split; [intro a; tauto|]. split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
 - split; [constructor|]. split; [constructor|]. split; [constructor|]. repeat constructor; reflexivity.
Qed.
Lemma private_groups_scoped :arguments_scoped 1(flatten_groups private_groups).
Proof. repeat constructor; cbn; lia. Qed.
Example private_group_preserves_actual_heap :consume_grouped_choice no_pred private_group_nl conservative_policy ground_checker 0
 unknown_read_state[Lit 1]private_groups 0 2[Lit 7;Lit 9]private_group_runtime private_group_plan[]
 (fun out log=>(match h(freeze out)with [Storage(Cell(Lit 1)0(Some(Lit 7)))]=>true|_=>false end,log))=(true,private_group_log).
Proof. reflexivity. Qed.
Example private_group_wrong_arity :consume_grouped_choice no_pred private_group_nl conservative_policy ground_checker 0
 unknown_read_state[Lit 1]private_groups 0 2[Lit 7]private_group_runtime private_group_plan[](fun _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Local Opaque consume_grouped_choice private_group_log.
Theorem private_group_source_transfer_and_retention :exists pc out,
 source_groups private_group_nl zero_valuation[Lit 1]explicit_world private_groups /\
 symbolic_models no_pred zero_valuation(freeze out)(transfer explicit_world pc) /\
 wperm(transfer explicit_world pc)1 /\~wperm(transfer explicit_world pc)2.
Proof.
 destruct(@consume_grouped_choice_sound no_pred private_group_nl zero_valuation conservative_policy ground_checker 0
 unknown_read_state[Lit 1]private_groups 0 2[Lit 7;Lit 9]private_group_runtime explicit_world private_group_plan[](fun _ log=>(true,log))private_group_log
 ground_checker_sound(conservative_policy_sound _)(private_group_runtime_model _)
 ltac:(split; [constructor|discriminate])(private_group_context_model _)unknown_read_bounded
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)private_groups_scoped
 ltac:(intros s log vc Member; exact Member)private_group_success private_group_log_valid)
 as[owned[pc[retained[out[ll[lf[Closed[SubFull[Source[Sub[Selected[Old[Apart[Keep[After Rest]]]]]]]]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|]. split.
 - apply Keep; destruct Old as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
 - intros[Before Absent]; apply Absent; destruct Selected as[p[Choice[Arity Delta]]].
   rewrite private_group_choice in Choice; inversion Choice; subst p.
   destruct Delta as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
Definition grouped_explicit_runtime :=State(Snapshot true[NLAtom 0[Lit 7];NLAtom 1[Lit 7]]
 [Storage(Cell(Lit 1)0(Some(Lit 7)));private_two][][][])[] .
Definition grouped_explicit_consume :=consume_grouped_resources no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context explicit_one[Lit 1]repeated_groups 0 2[Lit 7]grouped_explicit_runtime private_group_plan[](fun _ log=>(true,log)).
Definition grouped_explicit_log :=Eval cbv in snd grouped_explicit_consume.
Example grouped_explicit_success :grouped_explicit_consume=(true,grouped_explicit_log).
Proof. reflexivity. Qed.
Lemma grouped_explicit_read_certificate :vc_valid no_pred paired_nl
 (grouped_path_vc no_pred paired_nl 0 grouped_explicit_runtime repeated_groups explicit_literal_path).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply open_grouped_path_meaning; split; [repeat split; reflexivity|]. split; [exact Heap|repeat constructor; discriminate].
Qed.
Lemma grouped_explicit_transfer_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze grouped_explicit_runtime)(mixed_goal no_pred paired_nl(open_grouped_transfer explicit_private_context repeated_groups explicit_literal_path))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub[pe[po[D[J[Cell Tail]]]]]]].
 exists pe; split; [intros a H; apply Sub,J; left; exact H|].
 apply open_grouped_transfer_meaning; split; [repeat split; reflexivity|]. split.
 - exists pe,(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|split; [exact Cell|intros a F; contradiction]].
 - repeat constructor; discriminate.
Qed.
Lemma grouped_explicit_log_valid :log_valid no_pred paired_nl grouped_explicit_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; repeat constructor; discriminate|].
 constructor; [exact grouped_explicit_transfer_certificate|].
 constructor; [exact grouped_explicit_transfer_certificate|].
 constructor; [exact grouped_explicit_read_certificate|constructor].
Qed.
Lemma grouped_explicit_runtime_model rho :models no_pred paired_nl rho grouped_explicit_runtime explicit_world.
Proof.
 split; [exact(proj1(explicit_runtime_model rho))|].
 split; [constructor|]. split; [constructor|]. split; [constructor|]. repeat constructor; reflexivity.
Qed.
Lemma grouped_explicit_context_model rho :models no_pred paired_nl rho explicit_private_context explicit_world.
Proof.
 split; [exact(proj1(explicit_private_model rho))|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Example grouped_explicit_keeps_only_private :consume_grouped_resources no_pred paired_nl conservative_policy ground_checker 0
 explicit_private_context explicit_one[Lit 1]repeated_groups 0 2[Lit 7]grouped_explicit_runtime private_group_plan[]
 (fun out log=>(match h(freeze out)with [Storage(Cell(Lit 2)1(Some(Lit 9)))]=>true|_=>false end,log))=(true,grouped_explicit_log).
Proof. reflexivity. Qed.
Local Opaque consume_grouped_resources grouped_explicit_log.
Theorem grouped_explicit_source_transfer_and_retention :exists pc out,
 source_groups paired_nl zero_valuation[Lit 1]explicit_world repeated_groups /\
 symbolic_models no_pred zero_valuation(freeze out)(transfer explicit_world pc) /\
 wperm(transfer explicit_world pc)2 /\~wperm(transfer explicit_world pc)1.
Proof.
 destruct(@consume_grouped_resources_sound no_pred paired_nl zero_valuation conservative_policy ground_checker 0
 explicit_private_context explicit_one[Lit 1]repeated_groups 0 2[Lit 7]grouped_explicit_runtime explicit_world private_group_plan[](fun _ log=>(true,log))grouped_explicit_log
 ground_checker_sound(conservative_policy_sound _)(grouped_explicit_runtime_model _)
 ltac:(split; [constructor|discriminate])(grouped_explicit_context_model _)ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(constructor; [exact I|constructor])
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)shared_bound_arguments_scoped
 ltac:(intros s log vc Member; exact Member)grouped_explicit_success grouped_explicit_log_valid)
 as[owned[pc[retained[pe[out[ll[lf[Closed[Frame[Source[Sub[Explicit[Sube[Old[Keep[After Rest]]]]]]]]]]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|]. split.
 - apply Keep; destruct Old as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
 - intros[Before Absent]; apply Absent,Sube; destruct Explicit as[pr[pt[D[J[[NZ[Mem Foot]]Empty]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
Definition wrong_private_group_path :=witness_path 0[Lit 7;Lit 10]private_group_raw.
Theorem wrong_private_group_certificate_invalid :~vc_valid no_pred private_group_nl
 (grouped_path_vc no_pred private_group_nl 0 private_group_runtime private_groups wrong_private_group_path).
Proof.
 intro Valid; destruct(Valid zero_valuation explicit_world(private_group_runtime_model _))as[owned[Sub Full]].
 apply open_grouped_path_meaning in Full as[NL[Heap Tests]].
 destruct Heap as[pa[pb[D[J[[NZ[Mem Foot]]Tail]]]]]; discriminate Mem.
Qed.
