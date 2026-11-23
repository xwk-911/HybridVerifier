From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval EvalWellFormed
 PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame DeclarationCPS ScopeExitCPS.
From HybridQCP Require Import ParameterCleanup ParameterCleanupCPS.
Import ListNotations.
Set Implicit Arguments.
Definition return_cleanup_cps pred check upd code loc bindings slots s expression n log
 (Q:nat->term->continuation) :=ceval Executing check s expression n log(fun out=>
 cleanup_parameters_cps pred check upd code loc bindings slots(output_state out)(output_log out)
 (Q(next_symbol out)(output_value out))).
Definition return_cleanup_executes rho before expression slots saved value after :=
 cevaluates rho before expression value /\parameters_cleanup before(cleanup_slot_values rho slots)saved after.
Lemma cleanup_slot_values_agree rho rho1 slots :agree_on(cleanup_slot_vars slots)rho rho1 ->
 cleanup_slot_values rho slots=cleanup_slot_values rho1 slots.
Proof.
 induction slots as[|[address T]rest IH]; intro Agree; [reflexivity|].
 change(agree_on(term_vars address++cleanup_slot_vars rest)rho rho1)in Agree.
 apply agree_app in Agree as[A R].
 change((denote rho address,T)::cleanup_slot_values rho rest=(denote rho1 address,T)::cleanup_slot_values rho1 rest).
 rewrite(@term_agree rho rho1 address A).
 f_equal; apply IH,R.
Qed.
Lemma saved_bindings_agree rho rho1 bindings saved :
 agree_on(flat_map(fun xt=>term_vars(snd xt))bindings)rho rho1 ->env_matches rho bindings saved ->env_matches rho1 bindings saved.
Proof.
 intros Agree Env; apply Forall_forall; intros[x t]Member.
 apply Forall_forall with(x:=(x,t))in Env; [|exact Member]. cbn in Env|-*.
 rewrite <-(@term_agree rho rho1 t); [exact Env|].
 intros z Z; apply Agree,in_flat_map; exists(x,t); auto.
Qed.
Lemma return_cleanup_keeps pred check upd code loc bindings slots s expression n log Q :
 (forall next value,preserves_log(Q next value)) ->forall v,In v log ->
 In v(snd(return_cleanup_cps pred check upd code loc bindings slots s expression n log Q)).
Proof.
 intros Keep v Member; apply ceval_keeps_log; [|exact Member].
 intros out u InLog; apply cleanup_parameters_keeps; [apply Keep|exact InLog].
Qed.
Theorem return_cleanup_cps_sound pred nl rho check upd code loc bindings slots s w expression n saved log Q final :
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 (forall next value,preserves_log(Q next value)) ->
 return_cleanup_cps pred check upd code loc bindings slots s expression n log Q=(true,final) ->log_valid pred nl final ->
 exists rho1 next value out after ll lf,agrees_below n rho rho1 /\n<=next /\below next(term_vars value) /\
 return_cleanup_executes rho w expression slots saved(denote rho1 value)after /\
 models pred nl rho1 out after /\heap_wf(freeze out) /\bounded_state next out /\
 Q next value out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Local Update Scoped Model Wf Bound Expression Slots Bindings Env Keep Run Valid.
 destruct(@ceval_sound_wf expression pred nl rho Executing check s w n log
 (fun out=>cleanup_parameters_cps pred check upd code loc bindings slots(output_state out)(output_log out)
 (Q(next_symbol out)(output_value out)))final Sound Model Wf Bound Expression ltac:(discriminate)
 ltac:(intros out v Member; apply cleanup_parameters_keeps; [apply Keep|exact Member])Run Valid)
 as(rho1 & evaluated & done & Agree & Le & Bound1 & ValueBound & Model1 & Wf1 & Eval & Next & Valid1).
 assert(env_matches rho1 bindings saved)as Saved.
 { eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env]. }
 destruct(@cleanup_parameters_cps_sound pred nl rho1 check upd code loc bindings slots(output_state evaluated)w saved(next_symbol evaluated)
 (output_log evaluated)(Q(next_symbol evaluated)(output_value evaluated))done Sound Local Update Scoped Model1 Wf1 Bound1
 (@below_mono n(next_symbol evaluated)_ Le Slots)(@below_mono n(next_symbol evaluated)_ Le Bindings)Saved
 (Keep _ _)Next Valid1)as(after & out & ll & Cleanup & Model2 & Wf2 & Bound2 & Finish & Valid2).
 exists rho1,(next_symbol evaluated),(output_value evaluated),out,after,ll,done.
 split; [exact Agree|]. split; [exact Le|]. split; [exact ValueBound|]. split.
 - split; [exact Eval|]. rewrite(@cleanup_slot_values_agree rho rho1 slots(bounded_agreement Slots Agree)); exact Cleanup.
 - split; [exact Model2|]. split; [exact Wf2|]. split; [exact Bound2|]. split; [exact Finish|]. split; assumption.
Qed.
