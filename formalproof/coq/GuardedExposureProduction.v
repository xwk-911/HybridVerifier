From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedClosure MixedProduction MixedConsumeCPS ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL SourceArgumentCompilation
 InitializedLoadCoverage RefiningWitnesses RefiningExplicitResources RefiningExplicitConsume RefiningPredicateConsume.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import QuantifiedResourceExposure GuardedResourceViews.
Theorem source_guarded_exposure_compile pred nl rho check context w original views env es start id :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->Forall(guarded_view_bounded start)views ->
 Forall(fun v=>Forall storage_resource(view_resources(guarded_resources v)))views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 guarded_exposure_complete pred original start views ->production_frame pred rho context w original ->
 source_argument_nl nl rho env w es id ->exists owned,
 mixed_meaning pred nl rho[]w(compile_guarded_exposure check context views env es start id)owned /\subperm owned(wperm w).
Proof.
 intros Sound Context State Bounds Shapes Env Vars Scope Private Locals Complete
 [po[pe[Old[Original[Apart[Subo Sube]]]]]] Source.
 destruct(Complete rho(wmem w)pe Original)as[v[Member[rho'[Agree[Guard Heap]]]]].
 apply Forall_forall with(x:=v)in Bounds; [|exact Member].
 apply Forall_forall with(x:=v)in Shapes; [|exact Member].
 assert(models pred nl rho' context w)as Context'.
 { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Context. }
 assert(heap_meaning pred rho'(h(freeze context))(wmem w)po)as Old'.
 { apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Old. }
 assert(source_argument_nl nl rho' env w es id)as Source'.
 { apply(@source_argument_nl_agrees nl rho rho' env w es start id Env Vars Scope Agree); exact Source. }
 destruct(@source_refining_resources_compile pred nl rho' check context w(view_resources(guarded_resources v))env es(start+view_count(guarded_resources v))id
 Sound Context'(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)State)(proj1 Bounds)
 (@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Env)(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Vars)
 Scope Private Shapes Locals ltac:(exists po,pe; auto)Source')as[owned[Formula Sub]].
 exists owned; split; [apply guarded_exposure_member; exists v; split; [exact Member|]|exact Sub].
 apply guarded_view_compile_meaning; [exact State|exact Bounds|exact Env|exact Vars|].
 exists rho'; auto.
Qed.
Theorem compiled_guarded_exposure_source pred nl rho check context w original views env es start id owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->Forall(guarded_view_bounded start)views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 guarded_exposure_sound pred original start views ->
 mixed_meaning pred nl rho[]w(compile_guarded_exposure check context views env es start id)owned ->subperm owned(wperm w) ->
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id.
Proof.
 intros Sound Context State Bounds Env Vars Scope Fold Formula Sub.
 apply guarded_exposure_member in Formula as[v[Member Formula]].
 apply Forall_forall with(x:=v)in Bounds; [|exact Member].
 apply(@guarded_view_compile_meaning pred nl rho w check context env es start id v owned State Bounds Env Vars)in Formula as[rho'[Agree[Guard Formula]]].
 assert(models pred nl rho' context w)as Context'.
 { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Context. }
 destruct(@compiled_refining_resources_source pred nl rho' check context w(view_resources(guarded_resources v))env es(start+view_count(guarded_resources v))id owned
 Sound Context'(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)State)(proj1 Bounds)
 (@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Env)(@below_mono start(start+view_count(guarded_resources v))_ ltac:(lia)Vars)
 Scope Formula Sub)as[[po[pe[Old[Extra[Disjoint[Subo Sube]]]]]] Source].
 split.
 - exists po,pe; split.
   + apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Old.
   + split; [apply(Fold rho v Member); exists rho'; auto|auto].
 - apply(@source_argument_nl_agrees nl rho rho' env w es start id Env Vars Scope Agree); exact Source.
Qed.
Lemma compile_guarded_exposure_bounded check context views env es start id :
 below start(hformula_vars(compile_guarded_exposure check context views env es start id)).
Proof.
 induction views; cbn[compile_guarded_exposure hformula_vars].
 - intros x F; cbn in F; contradiction.
 - apply below_app; split; [apply close_mixed_bounded|exact IHviews].
Qed.
Definition produce_guarded_exposure check context views env es start id log Q :=
 produce_mixed check(clear_ordinary_context context)(compile_guarded_exposure check context views env es start id)start log Q.
Theorem produce_guarded_exposure_sound pred nl rho check context w original views env es start id log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 Forall(guarded_view_bounded start)views ->Forall(fun v=>Forall storage_resource(view_resources(guarded_resources v)))views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 guarded_exposure_complete pred original start views ->production_frame pred rho context w original ->
 source_argument_nl nl rho env w es id ->(forall next,preserves_log(Q next)) ->
 produce_guarded_exposure check context views env es start id log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Context Wf State Bounds Shapes Env Vars Scope Private Locals Complete Frame Source Keep Run Valid.
 destruct(@source_guarded_exposure_compile pred nl rho check context w original views env es start id
 Sound Context State Bounds Shapes Env Vars Scope Private Locals Complete Frame Source)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_guarded_exposure check context views env es start id)start(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Context)Wf(clear_ordinary_context_bounded State)
 (@compile_guarded_exposure_bounded check context views env es start id)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.
