From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
 ConditionalEval PredicateConsume EvalWellFormed ProductionBinders CallArguments
 BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import ArgumentsHeapSound.
Import ListNotations.
Set Implicit Arguments.
Theorem eval_borrowed_arguments_sound es pred nl rho check s w n tags owned borrowed log K final :
 symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->map snd tags=h(freeze s) ->
 tagged_access_model pred rho w tags owned borrowed ->arguments_keeps_log K ->
 eval_arguments check s es n log K=(true,final) ->log_valid pred nl final ->
 exists rho' out ts next local_log after_log,
 agrees_below n rho rho' /\n<=next /\bounded_state next out /\below next(terms_vars ts) /\
 models pred nl rho' out w /\heap_wf(freeze out) /\
 CallArguments.arguments_evaluate rho w es(terms_denote rho' ts) /\
 map snd tags=h(freeze out) /\tagged_access_model pred rho' w tags owned borrowed /\below next(access_vars tags) /\
 K out ts next local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
 intros Sound Model Wf Bound Expr Shape Access Keep Run Valid.
 destruct(@eval_arguments_sound_same_heap es pred nl rho check s w n log K final Sound Model Wf Bound Expr Keep Run Valid)
 as(rho' & out & ts & next & ll & lf & Agree & Le & B & Bt & M & W & Eval & End & Vl & Vf & Heap).
 assert(below n(access_vars tags))as Tags.
 { unfold access_vars; rewrite Shape; apply bound_h,Bound. }
 exists rho',out,ts,next,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact B|]. split; [exact Bt|].
 split; [exact M|]. split; [exact W|]. split; [exact Eval|]. split; [congruence|].
 split; [eapply tagged_access_agrees; eauto|]. split; [eapply below_mono; eauto|]. split; [exact End|]. split; assumption.
Qed.
