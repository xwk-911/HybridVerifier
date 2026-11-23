From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedReadExpansion MixedConsumeCPS ReadArguments
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta.
From HybridQCP Require Import SourceArgumentCompilation InitializedLoadCoverage RefiningWitnesses RefiningPathConsume.
From HybridQCP Require Import AllocationFacts SharedResourceCompilation RefiningExplicitResources.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RefiningExplicitConsume.
(* Arbitrary explicit predicates are accepted by the same executable consumer.
   Its existing precision policy determines which symbolic residuals survive.
   The storage-specific theorem remains available with its stronger private
   permission conclusion; this theorem does not assume that conclusion. *)
Theorem consume_refining_arbitrary_resources_sound pred nl rho cert check loc context rs env es start id choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(flat_map resource_vars rs) ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->preserves_log Q ->
 consume_refining_resources pred nl cert check loc context rs env es start id choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned pc explicit_owned out ll lf,
 mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es start id)owned /\
 production_frame pred rho context w rs /\source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho rs(wmem w)explicit_owned /\subperm explicit_owned pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Resources Env Vars Scope Keep Run Valid; unfold consume_refining_resources in Run.
 destruct(nth_error(expand_refining_arguments check(add_resources context rs)env es start)choice)as[p|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next p-start))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 assert(In p(expand_refining_arguments check(add_resources context rs)env es start))as Member by(eapply nth_error_In; exact Choice).
 assert(bounded_state start(add_resources context rs))as Bound by(apply add_resources_bounded; assumption).
 destruct(@consume_refining_path_certificate pred nl rho cert check loc context id(witness_path start witnesses p)s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 assert(mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es start id)owned)as Closed.
 { apply close_refining_contexts_member; exists p; split; [exact Member|].
   destruct(@refining_arguments_bounded es check(add_resources context rs)env start p Bound Env Vars Member)as[Le[St[Vt Tt]]].
   eapply witnessed_context_implies_closed; [exact Le|eapply open_refining_context_bounded; eassumption|exact Arity|exact Full]. }
 destruct(@compiled_refining_resources_source pred nl rho check context w rs env es start id owned
 Sound Context State Resources Env Vars Scope Closed SubFull)as[Frame Source].
 pose proof(@witnessed_arguments_origin check(add_resources context rs)env es start p witnesses Bound Member)as Origin.
 assert(extends_refined_heap(rs++h(freeze context))(h(freeze(refined_context(witness_path start witnesses p)))))as Ext.
 { destruct Origin as[d[b[E[I R]]]]; exists d,b; auto. }
 assert(models pred nl rho(certified_refining_state pred nl loc s id(witness_path start witnesses p))w)as Certified.
 { destruct Model as[Old Rest]; split; [exists owned; split; [exact SubFull|]|exact Rest].
   apply open_refining_context_meaning in Full as[NL[Heap Tests]]; exact Heap. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (certified_refining_state pred nl loc s id(witness_path start witnesses p))w
 (open_refining_transfer context id(witness_path start witnesses p))plan
 (refining_path_vc pred nl loc s id(witness_path start witnesses p)::log)Q final
 Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply open_refining_transfer_meaning in Target as[NL[Delta Tests]].
 destruct(@explicit_refinement_transfers_original pred rho(h(freeze context))rs _ (wmem w)pc Ext Delta)
 as[added[pe[Explicit[Sube Rest]]]].
 exists owned,pc,pe,out,ll,lf; split; [exact Closed|]. split; [exact Frame|]. split; [exact Source|].
 split; [exact Sub|]. split; [exact Explicit|]. split; [exact Sube|].
 split; [exact After|]. split; [exact Wout|auto].
Qed.
