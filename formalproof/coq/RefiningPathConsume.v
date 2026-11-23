From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedReadExpansion MixedConsumeCPS ReadArguments
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta.
Import ListNotations.
Set Implicit Arguments.

(* A resolved path is frozen before consumption. Its existing symbolic names
   must be justified by the read-only VC, never guessed or freshly assumed. *)
Definition open_refining_transfer context id p := HNL id(map QFree(refined_arguments p))
 (quote_read_body(refinement_delta(h(freeze context))(h(freeze(refined_context p))))(refined_tests p)).
Lemma open_refining_transfer_meaning pred nl rho env w context id p pc :
 mixed_meaning pred nl rho env w(open_refining_transfer context id p)pc <->
 nl id(terms_denote rho(refined_arguments p))w /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc /\
 refined_arguments_hold rho p.
Proof. unfold open_refining_transfer; cbn[mixed_meaning]; rewrite eval_free_terms,quote_read_body_meaning; reflexivity. Qed.
Definition refining_path_vc pred nl loc s id p := HVC loc(freeze s)(mixed_goal pred nl(open_refining_context id p)).
Definition certified_refining_state pred nl loc s id p :=
 with_heaps(State(freeze s)(refining_path_vc pred nl loc s id p::vcs s))
 (h(freeze(refined_context p)))(hopt(freeze s)).
Definition consume_refining_path pred nl cert check loc context id p s plan log Q :=
 consume_mixed pred nl cert check(fun _=>true)loc(certified_refining_state pred nl loc s id p)
 (open_refining_transfer context id p)plan(refining_path_vc pred nl loc s id p::log)Q.
Lemma consume_refining_path_keeps pred nl cert check loc context id p s plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_refining_path pred nl cert check loc context id p s plan log Q)).
Proof.
 intros Keep vc Member; apply consume_mixed_keeps_log; [exact Keep|right; exact Member].
Qed.
Lemma consume_refining_path_certificate pred nl rho cert check loc context id p s w plan log Q final :
 models pred nl rho s w ->preserves_log Q ->
 consume_refining_path pred nl cert check loc context id p s plan log Q=(true,final) ->log_valid pred nl final ->
 exists owned,subperm owned(wperm w) /\mixed_meaning pred nl rho[]w(open_refining_context id p)owned.
Proof.
 intros Model Keep Run Valid.
 assert(In(refining_path_vc pred nl loc s id p)final)as Member.
 { pose proof(@consume_mixed_keeps_log pred nl cert check(fun _=>true)loc
   (certified_refining_state pred nl loc s id p)(open_refining_transfer context id p)plan
   (refining_path_vc pred nl loc s id p::log)Q Keep(refining_path_vc pred nl loc s id p)(or_introl eq_refl))as InFinal.
   change(In(refining_path_vc pred nl loc s id p)(snd(consume_refining_path pred nl cert check loc context id p s plan log Q)))in InFinal.
   rewrite Run in InFinal; exact InFinal. }
 apply Forall_forall with(x:=refining_path_vc pred nl loc s id p)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem consume_refining_path_sound pred nl rho cert check loc context env es n id p s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->In p(expand_refining_arguments check context env es n) ->
 preserves_log Q ->consume_refining_path pred nl cert check loc context id p s plan log Q=(true,final) ->log_valid pred nl final ->
 exists pc retained out ll lf,
 arguments_evaluate rho(map(denote rho)env)w es(terms_denote rho(refined_arguments p)) /\
 nl id(terms_denote rho(refined_arguments p))w /\subperm pc(wperm w) /\
 heap_meaning pred rho(refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc /\
 heap_meaning pred rho(refinement_base(h(freeze context))(h(freeze(refined_context p))))(wmem w)retained /\
 heap_meaning pred rho(h(freeze context))(wmem w)retained /\disjoint pc retained /\
 subperm retained(wperm(transfer w pc)) /\symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context Member Keep Run Valid.
 destruct(@consume_refining_path_certificate pred nl rho cert check loc context id p s w plan log Q final
 Model Keep Run Valid)as[owned[SubFull Full]].
 apply open_refining_context_meaning in Full as[NL[Heap Tests]].
 assert(models pred nl rho(refined_context p)w)as Expanded.
 { eapply heap_update_only_model; [eapply refining_arguments_shell; exact Member|exact Context|exact Heap|exact SubFull]. }
 pose proof(@refining_arguments_correct es pred nl rho check context w env n p Sound Member Tests Expanded)as Eval.
 assert(models pred nl rho(certified_refining_state pred nl loc s id p)w)as Certified.
 { destruct Model as[Old Rest]; split; [exists owned; auto|exact Rest]. }
 destruct(@consume_mixed_sound pred nl rho cert check(fun _=>true)loc
 (certified_refining_state pred nl loc s id p)w(open_refining_transfer context id p)plan
 (refining_path_vc pred nl loc s id p::log)Q final Sound Policy Certified Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Target[After[Wout[Next[VL VF]]]]]]]]]].
 apply open_refining_transfer_meaning in Target as[NL'[Delta Tests']].
 destruct(@refining_arguments_footprints pred rho check context env es n p(wmem w)owned Member Heap)
 as[pd[pb[Hd[Hb[Ho[Apart Join]]]]]].
 pose proof(@initialized_heap_footprint_unique pred rho
 (refinement_delta(h(freeze context))(h(freeze(refined_context p))))(wmem w)pc pd
 (@refining_arguments_delta_initialized check context env es n p Member)Delta Hd)as Equal.
 assert(disjoint pc pb)as Disjoint by(intros a A B; apply(Apart a); [apply Equal,A|exact B]).
 assert(subperm pb(wperm(transfer w pc)))as Retained.
 { intros a Own; split; [apply SubFull,Join; right; exact Own|intro Taken; exact(Disjoint a Taken Own)]. }
 exists pc,pb,out,ll,lf; split; [exact Eval|]. split; [exact NL|]. split; [exact Sub|].
 split; [exact Delta|]. split; [exact Hb|]. split; [exact Ho|]. split; [exact Disjoint|].
 split; [exact Retained|]. split; [exact After|]. split; [exact Wout|auto].
Qed.
