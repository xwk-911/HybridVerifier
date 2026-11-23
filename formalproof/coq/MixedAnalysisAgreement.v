From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders WriteBounds CallArguments ProgramExec EffectAnalysis FootprintFrames
  MixedAssertions MixedContractKinds MixedProgram MixedTree MixedEffectAnalysis MixedTreeAnalysis MixedTreeFootprints
  MixedRetainedFootprints RetainedHeap.
Import ListNotations.
Set Implicit Arguments.

Lemma mixed_callsite_variables p : forall specs fn es,
  In(CallSite fn es)(effect_hints p) ->forall z,
  In z(flat_map cexpr_vars es++hformula_vars(mrequires(specs fn))) ->In z(mixed_program_vars specs p).
Proof.
  induction p as[|loc l e T|loc fn0 args x T|a IHa b IHb|g a IHa b IHb]; intros specs fn es Site z Member; cbn in Site|-*.
  - contradiction.
  - destruct l; destruct Site as[Eq|[]]; discriminate.
  - destruct Site as[Eq|[Eq|[]]]; [inversion Eq; subst|discriminate].
    repeat rewrite in_app_iff in *; tauto.
  - apply in_app_iff in Site as[Sa|Sb]; apply in_app_iff; [left; eapply IHa|right; eapply IHb]; eassumption.
  - apply in_app_iff in Site as[Sa|Sb]; repeat rewrite in_app_iff; right; [left; eapply IHa|right; eapply IHb]; eassumption.
Qed.
Lemma mixed_owned_protection_agree p pred nl specs rho rho' env a :
  agree_on(mixed_program_vars specs p)rho rho' ->
  mixed_owned_calls_protect pred nl specs rho env(effect_hints p)a ->
  mixed_owned_calls_protect pred nl specs rho' env(effect_hints p)a.
Proof.
  intros Agree Protect fn es values before consumed kind Site Env Args Sub Pre Own.
  apply(Protect fn es values before consumed kind Site Env); try assumption.
  - eapply arguments_evaluate_agree; [|exact Args]. intros z H; symmetry; apply Agree.
    eapply mixed_callsite_variables; [exact Site|apply in_or_app; left; exact H].
  - apply(@mixed_kind_meaning_agree(mrequires(specs fn))pred nl rho' rho values before kind consumed); [|exact Pre].
    intros z H; symmetry; apply Agree; eapply mixed_callsite_variables; [exact Site|apply in_or_app; right; exact H].
Qed.
Theorem mixed_tree_protection_agree p : forall pred nl specs rho rho' env a,
  agree_on(mixed_tree_vars specs p)rho rho' ->mixed_tree_call_protection pred nl specs rho env a p ->
  mixed_tree_call_protection pred nl specs rho' env a p.
Proof.
  induction p as[p|p IHp q IHq|g p IHp q IHq|loc x T p IH|loc inv g p IH|loc lhs rhs select upd];
    intros pred nl specs rho rho' env a Agree Protect; cbn in Agree,Protect|-*.
  - eapply mixed_owned_protection_agree; eassumption.
  - destruct Protect as[P Q]; split; [eapply IHp|eapply IHq]; try eassumption;
      intros z H; apply Agree,in_or_app; auto.
  - destruct Protect as[P Q]; split; [eapply IHp|eapply IHq]; try eassumption;
      intros z H; apply Agree; repeat rewrite in_app_iff; auto.
  - intros b Ne; eapply IH; [exact Agree|apply Protect,Ne].
  - eapply IH; [|exact Protect]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
  - exact I.
Qed.
Theorem mixed_analyzed_heap_agree hs : forall pred nl specs rho rho' env body m p,
  agree_on(flat_map resource_vars hs)rho rho' ->agree_on(mixed_tree_vars specs body)rho rho' ->
  mixed_tree_analyzed_heap pred nl specs rho env body hs m p ->mixed_tree_analyzed_heap pred nl specs rho' env body hs m p.
Proof.
  induction hs as[|r hs IH]; intros pred nl specs rho rho' env body m p Ah Ab Heap; [exact Heap|].
  apply agree_app in Ah as[Ar Ah].
  destruct Heap as[pr[pt[D[J[[R[P W]]Rest]]]]].
  exists pr,pt; split; [exact D|]. split; [exact J|]. split.
  - split; [exact(proj1(@resource_agree pred rho rho' r Ar m pr)R)|]. split; [|exact W].
    intros a Own; eapply mixed_tree_protection_agree; [exact Ab|apply P,Own].
  - eapply IH; eassumption.
Qed.
Theorem source_residual_scope_after_extension pred nl specs rho rho' check s initial body keep residual frame n :
  symcheck_sound check ->models pred nl rho s initial ->bounded_state n s ->below n(mixed_tree_vars specs body) ->
  agrees_below n rho rho' ->subperm frame(wperm initial) ->
  retained_resources residual(h(freeze s)) ->Forall(fun r=>keep r=true)residual ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter keep(h(freeze s)))(wmem initial)frame ->
  exists q,subperm q(wperm initial) /\subperm q frame /\
    mixed_tree_scoped_heap(select_havoc check s(mixed_tree_write_hints body))pred nl specs rho'(wenv initial)body residual(wmem initial)q.
Proof.
  intros Solver Model Bound Bbody Agree Sub Ret Selected Heap.
  eapply source_residual_scope_from_retention; [exact Solver| |exact Sub|exact Ret|exact Selected|].
  - apply(@snapshot_agree pred nl rho rho'(freeze s)initial(bounded_agreement Bound Agree)),Model.
  - eapply mixed_analyzed_heap_agree; [|exact(bounded_agreement Bbody Agree)|exact Heap].
    apply bounded_agreement with(n:=n); [apply filtered_resources_bounded,bound_h,Bound|exact Agree].
Qed.
