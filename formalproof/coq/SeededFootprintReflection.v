From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport
 ProductionBinders ResourceProduction BoundReadExpressions ReadArguments MixedAssertions ResourceCaseAlgebra
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 RefiningArguments RefiningContextNL SeededReadCaseExpansion SeededReadConsume SeededReadCompilation
 ExpressionReadFootprint ArgumentReadFootprint ArgumentFootprintReflection.
Import ListNotations.
Set Implicit Arguments.
Theorem compiled_seeded_case_exact_trace pred nl rho check context w c start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned ->subperm owned(wperm w) ->
 exists rho' rs path base reads,
 agrees_below start rho rho' /\prepare_read_seed c start=Some rs /\
 In(rs,path)(expand_seeded_read_case check context c start) /\
 heap_meaning pred rho'(rs++h(freeze context))(wmem w)base /\
 argument_reads rho' [] w(read_case_arguments c)(terms_denote rho'(read_seed_parameters c start))reads /\
 read_case_constraints nl w c(terms_denote rho'(read_seed_parameters c start)) /\
 (forall x,owned x <->trace_footprint base reads x).
Proof.
 intros Sound Context State Vars Formula Sub.
 apply close_seeded_paths_member in Formula as[rs[path[Member Formula]]].
 apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path owned State Vars Member)in Formula.
 destruct Formula as[rho'[Agree[Heap Checks]]].
 assert(models pred nl rho' context w)as Old.
 { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)),Context. }
 assert(models pred nl rho'(refined_context path)w)as Out.
 { eapply heap_update_only_model; [eapply seeded_path_shell; exact Member|exact Old|exact Heap|exact Sub]. }
 pose proof Member as Run; unfold expand_seeded_read_case in Run.
 destruct(prepare_read_seed c start)as[resources|]eqn:Seed; [|contradiction].
 apply in_map_iff in Run as[p[Eq Run]]; inversion Eq; subst resources p.
 destruct Checks as[Conditions[Match Tests]].
 destruct(@refining_arguments_footprint_reflect (read_case_arguments c) pred nl rho' check(add_resources context rs)w[]
   (read_seed_next c start)path owned Sound Run Tests Out Heap)as[base[reads[Base[Trace Equal]]]].
 rewrite Match in Trace.
 exists rho',rs,path,base,reads; split; [exact Agree|]. split; [reflexivity|]. split; [exact Member|].
 split; [exact Base|]. split; [exact Trace|]. split; [exact Conditions|exact Equal].
Qed.
Theorem compiled_seeded_case_exact_footprint pred nl rho check context w c start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->
 read_case_scoped 0 c ->mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned ->subperm owned(wperm w) ->
 exists rho' logical private reads,
 agrees_below start rho rho' /\read_case_meaning pred nl rho[]w c logical /\
 heap_meaning pred rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 argument_reads rho' [] w(read_case_arguments c)(terms_denote rho'(read_seed_parameters c start))reads /\
 (forall x,owned x <->logical x \/ private x \/ In x reads).
Proof.
 intros Sound Context State Vars Scope Formula Sub.
 destruct(@compiled_seeded_case_exact_trace pred nl rho check context w c start owned Sound Context State Vars Formula Sub)
 as[rho'[rs[path[base[reads[Agree[Seed[Member[Base[Trace[Conditions Equal]]]]]]]]]]].
 apply resource_heap_append in Base as[explicit[private[Apart[Join[Explicit Private]]]]].
 destruct(proj1(@read_case_seed_meaning c(read_seed_parameters c start)rs pred nl rho' w explicit Seed)
   (conj Conditions Explicit))as[logical[Logical Case]].
 assert(read_case_meaning pred nl rho[]w c logical)as Source.
 { apply read_case_arguments_meaning; exists(terms_denote rho'(read_seed_parameters c start)); split.
   - apply(@arguments_evaluate_below_agree(read_case_arguments c)[]start rho rho' w _ (read_case_arguments_scoped Scope)
       ltac:(intros x F; contradiction)ltac:(rewrite read_case_arguments_vars; exact Vars)Agree).
     eapply argument_reads_erases; exact Trace.
   - exact Case. }
 exists rho',logical,private,reads; split; [exact Agree|]. split; [exact Source|]. split.
 - apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)),Private.
 - split; [intros x L P; apply(Apart x); [apply Logical,L|exact P]|]. split; [exact Trace|].
   intro x; rewrite(Equal x); unfold trace_footprint; rewrite(Join x),(Logical x); tauto.
Qed.
