From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedProduction MixedMatching MixedConsumeCPS MixedTemplateScope GroundChecker
 ResourceCaseAlgebra MixedResourceCases AutomaticMixedViews MixedViewCompilation NormalizedMixedCPS
 RefiningLoadExamples RefiningContextExamples SourceExamples.
Import ListNotations.
Definition paired_nl :nl_interpretation :=fun _ values _=>values=[7].
Definition paired_source :=HExists(HSep
 (HNL 0[QBound 0](QAtom(QData(QFree(Lit 1))0(Some(QBound 0)))))
 (HNL 1[QBound 0](QAtom(QRelation(fun values=>values=[7])[QBound 0])))).
Definition paired_views :=Eval cbv in match automatic_mixed_views[]paired_source 0 with Some views=>views|None=>[]end.
Example paired_views_generated :automatic_mixed_views[]paired_source 0=Some paired_views.
Proof. reflexivity. Qed.
Example paired_view_has_one_resource_two_conditions :
 map(fun v=>(mixed_view_count v,length(case_resources(formal_case(mixed_view_case v))),
 map(fun a=>(nl_id a,nl_args a))(case_nls(mixed_view_case v))))paired_views=
 [(1,1,[(0,[Sym 0]);(1,[Sym 0])])].
Proof. reflexivity. Qed.
Lemma paired_source_scoped :mixed_scoped 0 paired_source.
Proof. repeat constructor; cbn; lia. Qed.
Lemma paired_source_meaning rho :mixed_meaning no_pred paired_nl rho[]initialized_unknown_world paired_source(fun a=>a=1).
Proof.
 exists 7,(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
 split; [intro a; tauto|]. split.
 - split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - split; [reflexivity|]. split; [reflexivity|intros a F; contradiction].
Qed.
Definition paired_empty :=State(Snapshot false[][][][][])[] .
Definition paired_runtime :=State(Snapshot true[NLAtom 0[Lit 7];NLAtom 1[Lit 7]][Storage(Cell(Lit 1)0(Some(Lit 7)))][][][])[] .
Lemma paired_empty_model rho :models no_pred paired_nl rho paired_empty initialized_unknown_world.
Proof.
 split; [exists(fun _=>False); split; intros a F; contradiction|].
 split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma paired_runtime_model rho :models no_pred paired_nl rho paired_runtime initialized_unknown_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; exact H|]|].
 - exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
   split; [intro a; tauto|]. split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|intros a F; contradiction].
 - split; [constructor|]. split; [constructor|]. split; [constructor|]. repeat constructor; reflexivity.
Qed.
Definition paired_produce :=produce_normalized_mixed ground_checker paired_empty[]paired_source 0[](fun _ _ log=>(true,log)).
Example paired_produce_success :paired_produce=(true,[]).
Proof. reflexivity. Qed.
Theorem paired_produce_has_model :exists rho' next out,
 agrees_below 0 zero_valuation rho' /\bounded_state next out /\models no_pred paired_nl rho' out initialized_unknown_world.
Proof.
 destruct(@produce_normalized_mixed_sound no_pred paired_nl zero_valuation ground_checker paired_empty initialized_unknown_world[]paired_source 0
 (fun _=>False)(fun a=>a=1)[](fun _ _ log=>(true,log))[] ground_checker_sound(paired_empty_model _)
 ltac:(split; [constructor|reflexivity])ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)(paired_source_meaning _)
 ltac:(intros a H; exact H)ltac:(intros a H F; contradiction)ltac:(intros next s log vc Member; exact Member)
 paired_produce_success ltac:(constructor))as[rho'[next[out[pout[ll[lf[A[Le[B[Model Rest]]]]]]]]]].
 exists rho',next,out; auto.
Qed.
Definition paired_plan :=PlanLeft(PlanWitness(QFree(Lit 7))
 (PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom(PlanSep PlanAtom PlanAtom))))).
Definition paired_consume :=consume_normalized_mixed no_pred paired_nl conservative_policy ground_checker(fun _=>true)0
 paired_runtime[]paired_source 0 paired_plan[](fun _ log=>(true,log)).
Definition paired_log :=Eval cbv in snd paired_consume.
Example paired_consume_success :paired_consume=(true,paired_log).
Proof. reflexivity. Qed.
Definition paired_literal_case :=MixedResourceCase
 (ResourceCase[Storage(Cell(Lit 1)0(Some(Lit 7)))](fun values=>True /\values=[7])[Lit 7])
 [NLAtom 0[Lit 7];NLAtom 1[Lit 7]].
Lemma paired_source_from_heap rho w owned :heap_meaning no_pred rho(h(freeze paired_runtime))(wmem w)owned ->
 mixed_meaning no_pred paired_nl rho[]w paired_source owned.
Proof.
 intros[pr[pt[D[J[Cell Empty]]]]]; exists 7,pr,pt; split; [exact D|]. split; [exact J|].
 split; [split; [reflexivity|exact Cell]|split; [reflexivity|split; [reflexivity|exact Empty]]].
Qed.
Lemma paired_chosen_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze paired_runtime)(mixed_goal no_pred paired_nl(quote_mixed_case paired_literal_case))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply quote_mixed_case_meaning; split.
 - split; [split; [exact I|reflexivity]|exact Heap].
 - repeat constructor; reflexivity.
Qed.
Lemma paired_closed_certificate :vc_valid no_pred paired_nl
 (HVC 0(freeze paired_runtime)(mixed_goal no_pred paired_nl(compile_mixed_views 0 paired_views))).
Proof.
 intros rho w Model; destruct(proj1 Model)as[owned[Sub Heap]]; exists owned; split; [exact Sub|].
 apply(@automatic_mixed_compilation_meaning no_pred paired_nl rho[]paired_source 0 paired_views w owned
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)paired_views_generated).
 exists owned; split; [intro a; reflexivity|apply paired_source_from_heap,Heap].
Qed.
Lemma paired_log_valid :log_valid no_pred paired_nl paired_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; split; [exact I|reflexivity]|].
 constructor; [exact paired_chosen_certificate|].
 constructor; [exact paired_closed_certificate|constructor].
Qed.
Example paired_consume_removes_single_owner :consume_normalized_mixed no_pred paired_nl conservative_policy ground_checker(fun _=>true)0
 paired_runtime[]paired_source 0 paired_plan[]
 (fun out log=>(match h(freeze out)with []=>true|_=>false end,log))=(true,paired_log).
Proof. reflexivity. Qed.
Local Opaque consume_normalized_mixed paired_log.
Theorem paired_consume_transfers_source_resource :exists pc out,
 mixed_meaning no_pred paired_nl zero_valuation[]initialized_unknown_world paired_source pc /\
 symbolic_models no_pred zero_valuation(freeze out)(transfer initialized_unknown_world pc) /\
 ~wperm(transfer initialized_unknown_world pc)1.
Proof.
 destruct(@consume_normalized_mixed_sound no_pred paired_nl zero_valuation conservative_policy ground_checker(fun _=>true)0
 paired_runtime initialized_unknown_world[]paired_source 0 paired_plan[](fun _ log=>(true,log))paired_log
 ground_checker_sound(conservative_policy_sound _)(paired_runtime_model _)
 ltac:(split; [constructor|discriminate])ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)
 ltac:(intros s log vc Member; exact Member)paired_consume_success paired_log_valid)
 as[pc[out[ll[lf[Sub[Source[After Rest]]]]]]].
 exists pc,out; split; [exact Source|]. split; [exact After|].
 intros[Own Absent]; apply Absent.
 destruct Source as[v[pa[pb[D[J[[NL[NZ[Mem Foot]]]Other]]]]]]; apply J; left; apply Foot; reflexivity.
Qed.
Definition incompatible_pair_nl :nl_interpretation :=fun id values _=>if Nat.eq_dec id 0 then values=[7]else values=[8].
Lemma incompatible_shared_source pred rho w p :~mixed_meaning pred incompatible_pair_nl rho[]w paired_source p.
Proof.
 intros[v[pa[pb[D[J[[Left Cell][Right Pure]]]]]]]; cbn in Left,Right.
 injection Left; injection Right; congruence.
Qed.
Theorem normalization_preserves_both_nl_requirements pred rho w p :
 ~mixed_meaning pred incompatible_pair_nl rho[]w(compile_mixed_views 0 paired_views)p.
Proof.
 intro Compiled; apply(@automatic_mixed_compilation_meaning pred incompatible_pair_nl rho[]paired_source 0 paired_views w p
 ltac:(intros x F; cbn in F; contradiction)ltac:(intros x F; cbn in F; contradiction)paired_views_generated)in Compiled as[q[Equal Source]].
 exact(@incompatible_shared_source pred rho w q Source).
Qed.
