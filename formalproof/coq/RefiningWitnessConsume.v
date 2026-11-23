From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedReadExpansion MixedConsumeCPS ReadArguments
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta.
From HybridQCP Require Import SourceArgumentCompilation InitializedLoadCoverage RefiningWitnesses RefiningPathConsume.
Import ListNotations.
Set Implicit Arguments.

Theorem consume_refining_path_resources pred nl rho cert check loc context id p s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 extends_refined_heap(h(freeze context))(h(freeze(refined_context p))) ->
 initialized_heap(refinement_delta(h(freeze context))(h(freeze(refined_context p)))) ->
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
 pose proof(@initialized_heap_footprint_unique pred rho
 (refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc pd
 Init Delta Hd)as Equal.
 assert(disjoint pc pb)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 assert(subperm pb(wperm(transfer w pc)))as Retained.
 { intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)]. }
 exists pc,pb,out,ll,lf; split; [exact NL|]. split; [exact Sub|].
 split; [exact Delta|]. split; [exact Hb|]. split; [exact Ho|]. split; [exact Disjoint|].
 split; [exact Retained|]. split; [exact After|]. split; [exact Wout|auto].
Qed.

Definition consume_refining_choice pred nl cert check loc context env es start id choice witnesses s plan log Q :=
 match nth_error(expand_refining_arguments check context env es start)choice with
 |None=>(false,log)
 |Some p=>if Nat.eqb(length witnesses)(refined_next p-start)
   then consume_refining_path pred nl cert check loc context id(witness_path start witnesses p)s plan log Q
   else(false,log)end.
Theorem consume_refining_choice_sound pred nl rho cert check loc context env es start id choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->below start(terms_vars env) ->below start(arguments_vars es) ->
 arguments_scoped(length env)es ->preserves_log Q ->
 consume_refining_choice pred nl cert check loc context env es start id choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned pc retained out ll lf,
 mixed_meaning pred nl rho[]w(compile_refining_context check context env es start id)owned /\subperm owned(wperm w) /\
 source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\subperm retained(wperm(transfer w pc)) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Env Vars Scope Keep Run Valid; unfold consume_refining_choice in Run.
 destruct(nth_error(expand_refining_arguments check context env es start)choice)as[p|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(refined_next p-start))eqn:Arity; [apply Nat.eqb_eq in Arity|discriminate].
 assert(In p(expand_refining_arguments check context env es start))as Member by(eapply nth_error_In; exact Choice).
 destruct(@consume_refining_path_certificate pred nl rho cert check loc context id(witness_path start witnesses p)s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 pose proof(@witnessed_arguments_evaluate pred nl rho check context w env es start p witnesses owned id
 Sound Context State Env Vars Scope Member Full SubFull)as Eval.
 assert(mixed_meaning pred nl rho[]w(compile_refining_context check context env es start id)owned)as Closed.
 { apply close_refining_contexts_member; exists p; split; [exact Member|].
   destruct(@refining_arguments_bounded es check context env start p State Env Vars Member)as[Le[St[Vt Tt]]].
   eapply witnessed_context_implies_closed; [exact Le|eapply open_refining_context_bounded; eassumption|exact Arity|exact Full]. }
 pose proof(@witnessed_arguments_origin check context env es start p witnesses State Member)as Origin.
 assert(extends_refined_heap(h(freeze context))(h(freeze(refined_context(witness_path start witnesses p)))))as Ext.
 { destruct Origin as[d[b[E[I R]]]]; exists d,b; auto. }
 pose proof(read_origin_delta_initialized Origin)as Init.
 destruct(@consume_refining_path_resources pred nl rho cert check loc context id(witness_path start witnesses p)s w plan log Q final
 Sound Policy Model Wf Ext Init Keep Run Valid)
 as[pc[retained[out[ll[lf[NL[Sub[Delta[Base[Old[Apart[Retained[After[Wout[Next[VL VF]]]]]]]]]]]]]]]].
 exists owned,pc,retained,out,ll,lf; split; [exact Closed|]. split; [exact SubFull|]. split.
 - exists(terms_denote rho(refined_arguments(witness_path start witnesses p))); auto.
 - split; [exact Sub|]. split; [exact Old|]. split; [exact Apart|]. split; [exact Retained|].
   split; [exact After|]. split; [exact Wout|auto].
Qed.
