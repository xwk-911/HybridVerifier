From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedConsumeCPS MixedClosure ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta RefiningWitnesses
 SourceArgumentCompilation SharedResourceCompilation RefiningExplicitResources RefiningExplicitConsume
 GroupedReadArguments GroupedReadCompilation GroupedReadCPS GroupedPrivateConsume.
Import ListNotations.
Set Implicit Arguments.
Definition compile_grouped_resources check context rs env groups start :=compile_grouped_reads check(add_resources context rs)env groups start.
Theorem compiled_grouped_resources_source pred nl rho check context w rs env groups start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(flat_map resource_vars rs) ->below start(terms_vars env) ->below start(arguments_vars(flatten_groups groups)) ->
 arguments_scoped(length env)(flatten_groups groups) ->
 mixed_meaning pred nl rho[]w(compile_grouped_resources check context rs env groups start)owned ->subperm owned(wperm w) ->
 production_frame pred rho context w rs /\source_groups nl rho env w groups.
Proof.
 intros Sound Context State Resources Env Vars Scope Formula Sub.
 assert(bounded_state start(add_resources context rs))as Bound by(apply add_resources_bounded; assumption).
 destruct(@compiled_grouped_reads_partition pred nl rho check(add_resources context rs)w env groups start owned
 Bound Env Vars Formula)as[rho'[p[pd[pb[Agree[Member[NL[Delta[Base[Old[Apart Join]]]]]]]]]]].
 assert(heap_meaning pred rho(rs++h(freeze context))(wmem w)pb)as Original.
 { apply(@heap_agree pred rho rho'(rs++h(freeze context))(bounded_agreement(bound_h Bound)Agree)); exact Old. }
 destruct(@heap_append_split pred rho rs(h(freeze context))(wmem w)pb Original)as[pe[po[Extra[Private[Separate Split]]]]].
 assert(production_frame pred rho context w rs)as Frame.
 { exists po,pe; split; [exact Private|]. split; [exact Extra|]. split; [exact Separate|]. split.
   - intros a H; apply Sub,Join; right; apply Split; right; exact H.
   - intros a H; apply Sub,Join; right; apply Split; left; exact H. }
 split; [exact Frame|]. eapply compiled_grouped_reads_source; [exact Sound|eapply produce_resources_sound; eassumption|
 exact Bound|exact Env|exact Vars|exact Scope|exact Formula|exact Sub].
Qed.
Definition produce_grouped_resources check context rs env groups start log Q :=
 produce_grouped_reads check(add_resources context rs)env groups start log Q.
Theorem produce_grouped_resources_sound pred nl rho check context w rs env groups start log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(flat_map resource_vars rs) ->below start(terms_vars env) ->below start(arguments_vars(flatten_groups groups)) ->
 arguments_scoped(length env)(flatten_groups groups) ->Forall storage_resource(h(freeze context)) ->Forall storage_resource rs ->
 argument_locals_covered(gamma(freeze context))env(flatten_groups groups) ->
 production_frame pred rho context w rs ->source_groups nl rho env w groups ->(forall next,preserves_log(Q next)) ->
 produce_grouped_resources check context rs env groups start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Context Wf State Resources Env Vars Scope Private Explicit Locals Frame Source Keep Run Valid.
 eapply produce_grouped_reads_sound; [exact Sound|eapply produce_resources_sound; eassumption|exact Wf|
 apply add_resources_bounded; assumption|exact Env|exact Vars|exact Scope| |exact Locals|exact Source|exact Keep|exact Run|exact Valid].
 apply Forall_app; auto.
Qed.
Definition consume_grouped_resources pred nl cert check loc context rs env groups start choice witnesses s plan log Q :=
 match nth_error(expand_refining_arguments check(add_resources context rs)env(flatten_groups groups)start)choice with
 |None=>(false,log)
 |Some p=>if Nat.eqb(length witnesses)(refined_next p-start)
   then consume_grouped_path pred nl cert check loc context groups(witness_path start witnesses p)s plan log Q
   else(false,log)end.
Theorem consume_grouped_resources_sound pred nl rho cert check loc context rs env groups start choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(flat_map resource_vars rs) ->Forall storage_resource rs ->
 below start(terms_vars env) ->below start(arguments_vars(flatten_groups groups)) ->arguments_scoped(length env)(flatten_groups groups) ->preserves_log Q ->
 consume_grouped_resources pred nl cert check loc context rs env groups start choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned pc retained explicit_owned out ll lf,
 mixed_meaning pred nl rho[]w(compile_grouped_resources check context rs env groups start)owned /\
 production_frame pred rho context w rs /\source_groups nl rho env w groups /\subperm pc(wperm w) /\
 heap_meaning pred rho rs(wmem w)explicit_owned /\subperm explicit_owned pc /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Resources Shape Env Vars Scope Keep Run Valid; unfold consume_grouped_resources in Run.
 destruct(nth_error(expand_refining_arguments check(add_resources context rs)env(flatten_groups groups)start)choice)as[p|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next p-start))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 assert(In p(expand_refining_arguments check(add_resources context rs)env(flatten_groups groups)start))as Member by(eapply nth_error_In; exact Choice).
 assert(bounded_state start(add_resources context rs))as Bound by(apply add_resources_bounded; assumption).
 destruct(@consume_grouped_path_certificate pred nl rho cert check loc context groups(witness_path start witnesses p)s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 assert(mixed_meaning pred nl rho[]w(compile_grouped_resources check context rs env groups start)owned)as Closed.
 { apply close_grouped_paths_member; exists p; split; [exact Member|].
   destruct(@refining_arguments_bounded(flatten_groups groups)check(add_resources context rs)env start p Bound Env Vars Member)as[Le[St[Vt Tt]]].
   eapply witnessed_grouped_path_closed; [exact Le|eapply open_grouped_path_bounded; eassumption|exact Arity|exact Full]. }
 destruct(@compiled_grouped_resources_source pred nl rho check context w rs env groups start owned
 Sound Context State Resources Env Vars Scope Closed SubFull)as[Frame Source].
 pose proof(@witnessed_arguments_origin check(add_resources context rs)env(flatten_groups groups)start p witnesses Bound Member)as Origin.
 assert(extends_refined_heap(rs++h(freeze context))(h(freeze(refined_context(witness_path start witnesses p)))))as Ext.
 { destruct Origin as[d[b[E[I R]]]]; exists d,b; auto. }
 assert(Forall storage_resource(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p))))))as TransferShape.
 { eapply explicit_storage_transfer_shape; [exact Shape|exact Origin]. }
 destruct(@consume_grouped_path_resources pred nl rho cert check loc context groups(witness_path start witnesses p)s w plan log Q final
 Sound Policy Model Wf(@explicit_private_origin(h(freeze context))rs _ Ext)TransferShape Keep Run Valid)
 as[pc[retained[out[ll[lf[NL[Sub[Delta[Base[Old[Apart[Retained[After[Wout[Next[VL VF]]]]]]]]]]]]]]]].
 destruct(@explicit_refinement_transfers_original pred rho(h(freeze context))rs _ (wmem w)pc Ext Delta)
 as[added[pe[Explicit[Sube Rest]]]].
 exists owned,pc,retained,pe,out,ll,lf; split; [exact Closed|]. split; [exact Frame|]. split; [exact Source|].
 split; [exact Sub|]. split; [exact Explicit|]. split; [exact Sube|]. split; [exact Old|]. split; [exact Retained|].
 split; [exact After|]. split; [exact Wout|auto].
Qed.
