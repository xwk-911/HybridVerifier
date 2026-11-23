From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval PredicateConsume ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad RefiningArguments RefiningHeapOrigin RefiningDelta RefiningContextNL RefiningExplicitResources
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters.
Import ListNotations.
Set Implicit Arguments.
Definition expand_seeded_read_case check context c start :=match prepare_read_seed c start with
 |None=>[]
 |Some rs=>map(fun path=>(rs,path))(expand_refining_arguments check(add_resources context rs)[](read_case_arguments c)(read_seed_next c start))end.
Definition seeded_case_checks nl rho w c start path :=
 read_case_constraints nl w c(terms_denote rho(read_seed_parameters c start)) /\
 terms_denote rho(refined_arguments path)=terms_denote rho(read_seed_parameters c start) /\refined_arguments_hold rho path.
Theorem seeded_read_case_coverage pred nl rho check context w c start logical_owned private_owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 Forall storage_resource(h(freeze context)) ->read_spine_storage(read_case_spine c) ->
 argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 read_case_meaning pred nl rho[]w c logical_owned ->heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->
 subperm private_owned(wperm w) ->subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 exists rho' rs path,agrees_below start rho rho' /\In(rs,path)(expand_seeded_read_case check context c start) /\
 models pred nl rho'(refined_context path)w /\seeded_case_checks nl rho' w c start path /\
 heap_meaning pred rho' rs(wmem w)logical_owned.
Proof.
 intros Sound Model State Vars Scope PrivateShape ExplicitShape Locals Source Private SubPrivate SubSource Apart.
 destruct(@source_case_has_seed pred nl rho w c start logical_owned Source)as[values[rho1[rs[Length[Ag1[Eval[Result[Values[Run[Tests Heap]]]]]]]]]].
 assert(models pred nl rho1 context w)as Model1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Ag1)); exact Model).
 assert(heap_meaning pred rho1(h(freeze context))(wmem w)private_owned)as Private1 by
 (apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Ag1)); exact Private).
 assert(production_frame pred rho1 context w rs)as Frame by(exists private_owned,logical_owned; auto).
 assert(models pred nl rho1(add_resources context rs)w)as Augmented by(apply produce_resources_sound; assumption).
 pose proof(@prepared_read_seed_bounded c start rs Run)as Resources.
 assert(start<=read_seed_next c start)as Le by(unfold read_seed_next; lia).
 assert(bounded_state(read_seed_next c start)(add_resources context rs))as Bound by
 (apply add_resources_bounded; [exact(@below_mono start _ _ Le State)|exact Resources]).
 assert(arguments_evaluate rho1[]w(read_case_arguments c)values)as Eval1.
 { apply(@arguments_evaluate_below_agree(read_case_arguments c)[]start rho rho1 w values(read_case_arguments_scoped Scope)
 ltac:(intros x F; contradiction)ltac:(rewrite read_case_arguments_vars; exact Vars)Ag1); exact Eval. }
 assert(Forall storage_resource(h(freeze(add_resources context rs))))as Shape.
 { change(Forall storage_resource(rs++h(freeze context))); apply Forall_app; split; [eapply read_spine_seed_storage; eassumption|exact PrivateShape]. }
 destruct(@refining_arguments_coverage(read_case_arguments c)pred nl rho1 check(add_resources context rs)w[](read_seed_next c start)values
 Sound Augmented Bound ltac:(intros x F; contradiction)ltac:(rewrite read_case_arguments_vars; exact(@below_mono start _ _ Le Vars))
 (read_case_arguments_scoped Scope)Shape Locals Eval1)as[rho2[path[Ag2[Member[Holds[Out PathValues]]]]]].
 assert(terms_denote rho2(read_seed_parameters c start)=values)as SeedValues.
 { rewrite <-(@terms_agree rho1 rho2(read_seed_parameters c start)(bounded_agreement(fresh_read_parameters_bounded start(length(read_case_arguments c)))Ag2)); exact Values. }
 exists rho2,rs,path; split; [intros x H; rewrite Ag2; [apply Ag1,H|lia]|]. split.
 - unfold expand_seeded_read_case; rewrite Run; apply in_map,Member.
 - split; [exact Out|]. split.
   + split; [rewrite SeedValues; exact Tests|split; [rewrite PathValues,SeedValues; reflexivity|exact Holds]].
   + apply(@heap_agree pred rho1 rho2 rs(bounded_agreement Resources Ag2)); exact Heap.
Qed.
Theorem seeded_read_case_partition pred nl rho rho' check context w c start rs path full_owned :
 symcheck_sound check ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->agrees_below start rho rho' ->
 In(rs,path)(expand_seeded_read_case check context c start) ->models pred nl rho'(refined_context path)w ->
 seeded_case_checks nl rho' w c start path ->heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)full_owned ->subperm full_owned(wperm w) ->
 exists logical_owned transferred retained,
 read_case_meaning pred nl rho[]w c logical_owned /\subperm logical_owned transferred /\
 heap_meaning pred rho'(refinement_delta(h(freeze context))(h(freeze(refined_context path))))(wmem w)transferred /\
 heap_meaning pred rho'(h(freeze context))(wmem w)retained /\disjoint transferred retained /\joins transferred retained full_owned /\
 subperm logical_owned(wperm w) /\subperm retained(wperm(transfer w transferred)).
Proof.
 intros Sound State Vars Scope Agree Member Out[Tests[Match Holds]]Full Sub; unfold expand_seeded_read_case in Member.
 destruct(prepare_read_seed c start)as[resources|]eqn:Seed; [|contradiction]; apply in_map_iff in Member as[p[Eq Member]]; inversion Eq; subst.
 pose proof(@refining_arguments_read_origin(read_case_arguments c)check(add_resources context rs)[](read_seed_next c start)path Member)as Origin.
 assert(extends_refined_heap(rs++h(freeze context))(h(freeze(refined_context path))))as Ext.
 { destruct Origin as[d[b[E[I R]]]]; exists d,b; auto. }
 destruct(@refined_heap_partition_meaning pred rho'(h(freeze context))(h(freeze(refined_context path)))(wmem w)full_owned
 (@explicit_private_origin(h(freeze context))rs _ Ext)Full)as[transferred[retained[Delta[Base[Old[Apart Join]]]]]].
 destruct(@explicit_refinement_transfers_original pred rho'(h(freeze context))rs _ (wmem w)transferred Ext Delta)
 as[added[pe[Explicit[Sube Rest]]]].
 destruct(proj1(@read_case_seed_meaning c(read_seed_parameters c start)rs pred nl rho' w pe Seed)(conj Tests Explicit))as[logical_owned[Equal Result]].
 assert(subperm logical_owned transferred)as Included by(intros a Own; apply Sube,Equal,Own).
 assert(read_case_meaning pred nl rho[]w c logical_owned)as Source.
 { apply read_case_arguments_meaning; exists(terms_denote rho'(refined_arguments path)); split.
   - apply(@arguments_evaluate_below_agree(read_case_arguments c)[]start rho rho' w _(read_case_arguments_scoped Scope)
     ltac:(intros x F; contradiction)ltac:(rewrite read_case_arguments_vars; exact Vars)Agree).
     eapply refining_arguments_correct; eassumption.
   - rewrite Match; exact Result. }
 exists logical_owned,transferred,retained; split; [exact Source|]. split; [exact Included|]. split; [exact Delta|]. split; [exact Old|].
 split; [exact Apart|]. split; [exact Join|]. split.
 - intros a Own; apply Sub,Join; left; apply Included,Own.
 - intros a Own; split; [apply Sub,Join; right; exact Own|intro Taken; exact(Apart a Taken Own)].
Qed.
