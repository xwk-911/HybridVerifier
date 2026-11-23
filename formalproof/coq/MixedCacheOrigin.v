From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume ConsumeFrame QuantifiedSupport ProductionBinders WriteBounds MemoryFrame ProgramExec Havoc HavocExit TracedLoopExit
  EffectAnalysis FootprintFrames MixedProgram MixedTree MixedTreeEffects MixedTreeFrames MixedTreeAnalysis MixedTreeFootprints
  MixedAnalysisAgreement RetainedHeap.
Import ListNotations.
Set Implicit Arguments.

(* Cache witnesses are independent: neither this definition nor its transport
   requires caches to be disjoint from each other or from the ordinary heap. *)
Definition cache_origin_protected pred nl specs rho initial body hs := Forall(fun r=>exists p,
  subperm p(wperm initial) /\resource_meaning pred rho r(wmem initial)p /\
  mixed_tree_footprint_protected pred nl specs rho(wenv initial)body p)hs.
Definition cache_unwrittenb check s body r := match r with
  | Storage _=>negb(select_havoc check s(mixed_tree_write_hints body)r)
  | Predicate _ _=>false end.
Lemma surviving_cache_retention check selected residual :
  retained_resources(surviving_cache check selected residual)(hopt(freeze residual)).
Proof. unfold surviving_cache,havoc_exit_base; cbn; apply retained_filter. Qed.
Lemma cache_origin_agree hs : forall pred nl specs rho rho' initial body,
  agree_on(flat_map resource_vars hs)rho rho' ->agree_on(mixed_tree_vars specs body)rho rho' ->
  cache_origin_protected pred nl specs rho initial body hs ->cache_origin_protected pred nl specs rho' initial body hs.
Proof.
  induction hs as[|r hs IH]; intros pred nl specs rho rho' initial body Ah Ab Origin; [constructor|].
  apply agree_app in Ah as[Ar Ah]; inversion Origin as[|? ? Head Tail]; subst.
  destruct Head as[p[Sub[R Protect]]]; constructor.
  - exists p; split; [exact Sub|]. split; [exact(proj1(@resource_agree pred rho rho' r Ar(wmem initial)p)R)|].
    intros a Own; eapply mixed_tree_protection_agree; [exact Ab|apply Protect,Own].
  - eapply IH; eassumption.
Qed.
Lemma cache_unwrittenb_sound pred nl rho check s initial body r p :
  symcheck_sound check ->models pred nl rho s initial ->resource_meaning pred rho r(wmem initial)p ->
  cache_unwrittenb check s body r=true ->footprint_unwritten(wenv initial)(mixed_tree_write_hints body)p.
Proof.
  intros Solver Model R Selected; destruct r as[c|id args]; [|discriminate].
  apply negb_true_iff in Selected; intros a Own.
  assert(a=denote rho(address c))as->by(apply(@resource_storage_footprint pred rho c(wmem initial)p R),Own).
  eapply unselected_storage_not_written; eassumption.
Qed.
(* Only caches that survive the actual exit filter need protection. The
   original cache list supplies their variable bounds, not protection for
   entries which consumption or havoc has already discarded. *)
Theorem surviving_cache_scope_selected_origin pred nl specs rho rho' check selected s initial body residual n :
  symcheck_sound check ->models pred nl rho s initial ->bounded_state n s ->below n(mixed_tree_vars specs body) ->
  agrees_below n rho rho' ->retained_resources(hopt(freeze residual))(hopt(freeze s)) ->
  cache_origin_protected pred nl specs rho initial body(surviving_cache check selected residual) ->
  Forall(fun r=>cache_unwrittenb check s body r=true)(surviving_cache check selected residual) ->
  forall r,In r(surviving_cache check selected residual) ->exists p,subperm p(wperm initial) /\
    resource_meaning pred rho' r(wmem initial)p /\mixed_tree_footprint_protected pred nl specs rho'(wenv initial)body p /\
    footprint_unwritten(wenv initial)(mixed_tree_write_hints body)p.
Proof.
  intros Solver Model Bound Bbody Agree Ret Origin Checked.
  assert(retained_resources(surviving_cache check selected residual)(hopt(freeze s)))as Survives.
  { eapply retained_trans; [apply surviving_cache_retention|exact Ret]. }
  assert(models pred nl rho' s initial)as Model'.
  { apply(@snapshot_agree pred nl rho rho'(freeze s)initial(bounded_agreement Bound Agree)),Model. }
  assert(cache_origin_protected pred nl specs rho' initial body(surviving_cache check selected residual))as Origin'.
  { eapply cache_origin_agree; [|exact(bounded_agreement Bbody Agree)|exact Origin].
    apply bounded_agreement with(n:=n); [|exact Agree].
    intros z Member; apply(bound_hopt Bound); eapply retained_variables; eassumption. }
  intros r Member; apply Forall_forall with(x:=r)in Origin'; [|exact Member].
  apply Forall_forall with(x:=r)in Checked; [|exact Member].
  destruct Origin' as[p[Sub[R Protect]]]; exists p; split; [exact Sub|]. split; [exact R|]. split; [exact Protect|].
  eapply cache_unwrittenb_sound; eassumption.
Qed.
Theorem surviving_cache_scope_from_origin pred nl specs rho rho' check selected s initial body residual n :
  symcheck_sound check ->models pred nl rho s initial ->bounded_state n s ->below n(mixed_tree_vars specs body) ->
  agrees_below n rho rho' ->retained_resources(hopt(freeze residual))(hopt(freeze s)) ->
  cache_origin_protected pred nl specs rho initial body(hopt(freeze s)) ->
  Forall(fun r=>cache_unwrittenb check s body r=true)(surviving_cache check selected residual) ->
  forall r,In r(surviving_cache check selected residual) ->exists p,subperm p(wperm initial) /\
    resource_meaning pred rho' r(wmem initial)p /\mixed_tree_footprint_protected pred nl specs rho'(wenv initial)body p /\
    footprint_unwritten(wenv initial)(mixed_tree_write_hints body)p.
Proof.
  intros Solver Model Bound Bbody Agree Ret Origin Checked.
  assert(models pred nl rho' s initial)as Model'.
  { apply(@snapshot_agree pred nl rho rho'(freeze s)initial(bounded_agreement Bound Agree)),Model. }
  assert(cache_origin_protected pred nl specs rho' initial body(hopt(freeze s)))as Origin'.
  { eapply cache_origin_agree; [exact(bounded_agreement(bound_hopt Bound)Agree)|exact(bounded_agreement Bbody Agree)|exact Origin]. }
  assert(retained_resources(surviving_cache check selected residual)(hopt(freeze s)))as Survives.
  { eapply retained_trans; [apply surviving_cache_retention|exact Ret]. }
  pose proof(@retained_forall _ _ _ Survives Origin')as Surviving.
  intros r Member; apply Forall_forall with(x:=r)in Surviving; [|exact Member].
  apply Forall_forall with(x:=r)in Checked; [|exact Member].
  destruct Surviving as[p[Sub[R Protect]]]; exists p; split; [exact Sub|]. split; [exact R|]. split; [exact Protect|].
  eapply cache_unwrittenb_sound; eassumption.
Qed.
Theorem actual_surviving_caches_preserved pred nl specs impl rho rho' check selected s initial body residual guard count after events n :
  symcheck_sound check ->predicates_local pred ->models pred nl rho s initial ->bounded_state n s ->below n(mixed_tree_vars specs body) ->
  agrees_below n rho rho' ->retained_resources(hopt(freeze residual))(hopt(freeze s)) ->
  cache_origin_protected pred nl specs rho initial body(hopt(freeze s)) ->
  Forall(fun r=>cache_unwrittenb check s body r=true)(surviving_cache check selected residual) ->
  mixed_tree_effect_prefix pred nl specs impl rho' guard body initial count after events ->
  Forall(fun r=>holds_in(resource_meaning pred rho' r)after)(surviving_cache check selected residual).
Proof.
  intros Solver Local Model Bound Bbody Agree Ret Origin Checked Prefix.
  eapply mixed_tree_cache_from_syntax; [exact Local|exact Prefix|].
  eapply surviving_cache_scope_from_origin; eassumption.
Qed.
