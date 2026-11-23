From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedReadExpansion MixedConsumeCPS ReadArguments
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta.
From HybridQCP Require Import SourceArgumentCompilation InitializedLoadCoverage RefiningWitnesses RefiningPathConsume.
From HybridQCP Require Import AllocationFacts SharedResourceCompilation RefiningExplicitResources.
Import ListNotations.
Set Implicit Arguments.

Lemma storage_heap_exact pred rho hs m p a : Forall storage_resource hs ->heap_meaning pred rho hs m p ->
 (p a <->exists b T v,In(Storage(Cell b T v))hs /\denote rho b=a).
Proof.
 intros Shape Heap; split.
 - intro Own; eapply storage_heap_owns_cell; eassumption.
 - intros[b[T[v[Member <-]]]].
   destruct(@heap_resource_members pred rho hs m p Heap(Storage(Cell b T v))Member)as[pr[Sub Cell]].
   apply Sub; destruct v; destruct Cell as[N[V Foot]]; apply Foot; reflexivity.
Qed.
Lemma storage_heap_footprint_unique pred rho hs m p q :
 Forall storage_resource hs ->heap_meaning pred rho hs m p ->heap_meaning pred rho hs m q ->forall a,p a <->q a.
Proof.
 intros Shape Hp Hq a; rewrite(@storage_heap_exact pred rho hs m p a Shape Hp),(@storage_heap_exact pred rho hs m q a Shape Hq); reflexivity.
Qed.
Theorem consume_refining_storage_resources pred nl rho cert check loc context id p s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 extends_refined_heap(h(freeze context))(h(freeze(refined_context p))) ->
 Forall storage_resource(refinement_delta(h(freeze context))(h(freeze(refined_context p)))) ->
 preserves_log Q ->consume_refining_path pred nl cert check loc context id p s plan log Q=(true,final) ->log_valid pred nl final ->
 exists pc retained out ll lf,
 nl id(terms_denote rho(refined_arguments p))w /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc /\
 heap_meaning pred rho(refinement_base(h(freeze context))(h(freeze(refined_context p))))(wmem w)retained /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\
 subperm retained(wperm(transfer w pc)) /\symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Origin Init Keep Run Valid.
 destruct(@consume_refining_path_certificate pred nl rho cert check loc context id p s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 apply open_refining_context_meaning in Full as[NL[Heap Tests]].
 assert(models pred nl rho(certified_refining_state pred nl loc s id p)w)as Certified.
 { destruct Model as[Old Rest]; split; [exists owned; auto|exact Rest]. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (certified_refining_state pred nl loc s id p)w(open_refining_transfer context id p)plan
 (refining_path_vc pred nl loc s id p::log)Q final Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply open_refining_transfer_meaning in Target as[NL'[Delta Tests']].
 destruct(@refined_heap_partition_meaning pred rho(h(freeze context))(h(freeze(refined_context p)))(wmem w)owned Origin Heap)
 as[pd[pb[Hd[Hb[Ho[Apart Join]]]]]].
 pose proof(@storage_heap_footprint_unique pred rho
 (refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc pd
 Init Delta Hd)as Equal.
 assert(disjoint pc pb)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 assert(subperm pb(wperm(transfer w pc)))as Retained.
 { intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)]. }
 exists pc,pb,out,ll,lf; split; [exact NL|]. split; [exact Sub|].
 split; [exact Delta|]. split; [exact Hb|]. split; [exact Ho|]. split; [exact Disjoint|].
 split; [exact Retained|]. split; [exact After|]. split; [exact Wout|auto].
Qed.

Definition consume_refining_resources pred nl cert check loc context rs env es start id choice witnesses s plan log Q :=
 match nth_error(expand_refining_arguments check(add_resources context rs)env es start)choice with
 |None=>(false,log)
 |Some p=>if Nat.eqb(length witnesses)(refined_next p-start)
   then consume_refining_path pred nl cert check loc context id(witness_path start witnesses p)s plan log Q
   else(false,log)end.
Theorem consume_refining_resources_sound pred nl rho cert check loc context rs env es start id choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(flat_map resource_vars rs) ->Forall storage_resource rs ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->preserves_log Q ->
 consume_refining_resources pred nl cert check loc context rs env es start id choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned pc retained explicit_owned out ll lf,
 mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es start id)owned /\
 production_frame pred rho context w rs /\source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho rs(wmem w)explicit_owned /\subperm explicit_owned pc /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Resources Shape Env Vars Scope Keep Run Valid; unfold consume_refining_resources in Run.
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
 assert(Forall storage_resource(refinement_delta(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p))))))as TransferShape.
 { eapply explicit_storage_transfer_shape; [exact Shape|exact Origin]. }
 destruct(@consume_refining_storage_resources pred nl rho cert check loc context id(witness_path start witnesses p)s w plan log Q final
 Sound Policy Model Wf(@explicit_private_origin(h(freeze context))rs _ Ext)TransferShape Keep Run Valid)
 as[pc[retained[out[ll[lf[NL[Sub[Delta[Base[Old[Apart[Retained[After[Wout[Next[VL VF]]]]]]]]]]]]]]]].
 destruct(@explicit_refinement_transfers_original pred rho(h(freeze context))rs _ (wmem w)pc Ext Delta)
 as[added[pe[Explicit[Sube Rest]]]].
 exists owned,pc,retained,pe,out,ll,lf; split; [exact Closed|]. split; [exact Frame|]. split; [exact Source|].
 split; [exact Sub|]. split; [exact Explicit|]. split; [exact Sube|]. split; [exact Old|]. split; [exact Retained|].
 split; [exact After|]. split; [exact Wout|auto].
Qed.
