From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
 BranchCPS PredicateConsume ReadSourceAssertions NLFootprintSupport TaggedReadPartition TaggedHeapPartition TaggedSourceTree BorrowedProgram BorrowedTree
 BorrowedAccessWrite BorrowedCallPartition BorrowedLoopCutpoints HybridEffects StructuredFrames StructuredEffects RecursiveLoopPrefixes.
From HybridQCPWork Require Import SupportedObservedEffects SupportedObservedTreeEffects SupportedObservedEffectAgreement SupportedObservedTreeFootprints.
Import ListNotations.
Set Implicit Arguments.
Definition supported_body_effects pred nl demand pre impl body rho before after events :=
 exists structured,supported_tree_effect_run pred nl demand pre impl rho before body after structured /\events=project_events structured.
Lemma supported_body_effects_sound pred nl demand pre impl body rho before after events :
 supported_body_effects pred nl demand pre impl body rho before after events ->traced_frame events before after /\traced_storage events before after.
Proof. intros[structured[Trace ->]]; exact(supported_tree_effects_preserve Trace). Qed.
Lemma supported_body_effects_agree pred nl demand pre post impl body rho rho' before after events :
 agree_on(borrowed_tree_vars pre post body)rho rho' ->supported_body_effects pred nl demand pre impl body rho before after events ->
 supported_body_effects pred nl demand pre impl body rho' before after events.
Proof.
 intros Agree[structured[Trace Project]]; exists structured; split; [|exact Project].
 eapply supported_tree_effect_run_agree; eassumption.
Qed.
Lemma supported_body_prefix_projects pred nl demand pre impl body rho guard initial count after events :
 borrowed_effect_prefix(fun r w after=>tagged_tree_runs impl r w body after)(supported_body_effects pred nl demand pre impl body)rho guard initial count after events ->
 exists structured,supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after structured /\events=project_events structured.
Proof.
 intro Prefix; induction Prefix.
 - exists[]; split; [constructor|reflexivity].
 - destruct IHPrefix as[structured[Prior Project]]; destruct H2 as[more[Trace More]].
   exists(structured++more); split; [eapply STEP_step; eassumption|rewrite project_events_app; congruence].
Qed.
Lemma supported_tree_prefix_agree pred nl demand pre post impl rho rho' guard body initial count after events :
 supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after events ->
 agree_on(cexpr_vars guard++borrowed_tree_vars pre post body)rho rho' ->
 supported_tree_effect_prefix pred nl demand pre impl rho' guard body initial count after events.
Proof.
 intro Prefix; induction Prefix; intro Agree; [constructor|].
 eapply STEP_step; [apply IHPrefix,Agree|eapply cevaluates_agree; [|exact H]|exact H0|eapply(@supported_tree_effect_run_agree pred nl demand pre post impl rho before body after eb); [exact H1|]];
 intros z V; apply Agree,in_or_app; auto.
Qed.
(* No execution, reachability, safety, or postcondition occurs in this goal.
   Each retained separating witness is checked at the actual frozen snapshot. *)
Definition supported_loop_resource_goal pred nl demand pre body tags kb selected select n :valuation->world->Prop :=fun rho w=>
 forall owned seen,tagged_access_model pred rho w tags owned seen ->
 (exists retained,subperm retained owned /\supported_tree_scoped_heap selected pred nl demand pre rho(wenv w)body
 (filter kb(partition_side true tags))(wmem w)retained) /\
 (forall rhoE next residual remaining,agrees_below n rho rhoE ->n<=next ->bounded_state next residual ->
 map snd(retained_call_tags select tags)=h(freeze residual) ->models pred nl rhoE residual w ->
 tagged_access_model pred rhoE w(retained_call_tags select tags)remaining seen ->
 supported_tree_scoped_heap selected pred nl demand pre rhoE(wenv w)body
 (filter(fun _=>true)(partition_side true(retained_call_tags select tags)))(wmem w)remaining).
Definition check_supported_loop_resources pred nl demand pre body tags kb selected select before n loc log(Q:continuation) :=
 let '(checked,logs):=addcheck before loc(supported_loop_resource_goal pred nl demand pre body tags kb selected select n)log in Q checked logs.
Lemma check_supported_loop_resources_keeps pred nl demand pre body tags kb selected select before n loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(check_supported_loop_resources pred nl demand pre body tags kb selected select before n loc log Q)).
Proof. intros Keep v Member; apply Keep; right; exact Member. Qed.
Lemma check_supported_loop_resources_certifies pred nl demand pre body tags kb selected select before n loc log Q final rho w :
 models pred nl rho before w ->preserves_log Q ->
 check_supported_loop_resources pred nl demand pre body tags kb selected select before n loc log Q=(true,final) ->log_valid pred nl final ->
 supported_loop_resource_goal pred nl demand pre body tags kb selected select n rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze before)(supported_loop_resource_goal pred nl demand pre body tags kb selected select n)).
 change(Q(State(freeze before)(vc::vcs before))(vc::log)=(true,final))in Run.
 pose proof(Keep(State(freeze before)(vc::vcs before))(vc::log)vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member; apply Forall_forall with(x:=vc)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem supported_loop_resource_scopes pred nl demand pre post impl body rho guard initial n tags owned seen kb selected select :
 below n(cexpr_vars guard) ->below n(borrowed_tree_vars pre post body) ->
 tagged_access_model pred rho initial tags owned seen ->
 supported_loop_resource_goal pred nl demand pre body tags kb selected select n rho initial ->
 (exists retained,subperm retained owned /\forall count reached events,
 borrowed_effect_prefix(fun r w after=>tagged_tree_runs impl r w body after)(supported_body_effects pred nl demand pre impl body)rho guard initial count reached events ->
 trace_scoped_heap selected pred rho events(filter kb(partition_side true tags))(wmem initial)retained) /\
 (forall rhoE next residual remaining,agrees_below n rho rhoE ->n<=next ->bounded_state next residual ->
 map snd(retained_call_tags select tags)=h(freeze residual) ->models pred nl rhoE residual initial ->
 tagged_access_model pred rhoE initial(retained_call_tags select tags)remaining seen ->
 forall count reached events,
 borrowed_effect_prefix(fun r w after=>tagged_tree_runs impl r w body after)(supported_body_effects pred nl demand pre impl body)rho guard initial count reached events ->
 trace_scoped_heap selected pred rhoE events(filter(fun _=>true)(partition_side true(retained_call_tags select tags)))(wmem initial)remaining).
Proof.
 intros Bg Bbody Access Goal; destruct(Goal owned seen Access)as[[retained[Included Scope]]Exit].
 split.
 - exists retained; split; [exact Included|]. intros count reached events Prefix.
   destruct(supported_body_prefix_projects Prefix)as[structured[Trace Project]]; subst events.
   eapply supported_tree_scope_from_syntax; [exact Trace| |exact Scope].
   intros a Own; apply(proj2(proj2(proj2 Access))); left; apply Included,Own.
 - intros rhoE next residual remaining Agree Le Bound Shape Model Residual count reached events Prefix.
   destruct(supported_body_prefix_projects Prefix)as[structured[Trace Project]]; subst events.
   assert(supported_tree_effect_prefix pred nl demand pre impl rhoE guard body initial count reached structured)as TraceE.
   { eapply supported_tree_prefix_agree; [exact Trace|]. intros z V; symmetry; apply Agree. apply in_app_iff in V as[G|B]; [apply Bg,G|apply Bbody,B]. }
   eapply supported_tree_scope_from_syntax; [exact TraceE| |eapply Exit; eassumption].
   intros a Own; apply(proj2(proj2(proj2 Residual))); left; exact Own.
Qed.
