From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedClosure MixedProduction MixedConsumeCPS ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL SourceArgumentCompilation
 InitializedLoadCoverage RefiningWitnesses RefiningExplicitResources RefiningExplicitConsume RefiningPredicateConsume.
Import ListNotations.
Set Implicit Arguments.

Record quantified_resource_view := ResourceView {view_count:nat; view_resources:list resource}.
Definition view_bounded start v :=below(start+view_count v)(flat_map resource_vars(view_resources v)).
Definition quantified_view_meaning pred rho start v m p :=exists rho',
 agrees_below start rho rho' /\heap_meaning pred rho'(view_resources v)m p.
Definition quantified_exposure_sound pred original start views :=forall rho v,
 In v views ->forall m p,quantified_view_meaning pred rho start v m p ->heap_meaning pred rho original m p.
Definition quantified_exposure_complete pred original start views :=forall rho m p,
 heap_meaning pred rho original m p ->exists v,In v views /\quantified_view_meaning pred rho start v m p.

(* The predicate witnesses surround the ENTIRE read compilation. The inner
   read binder starts after them; both use capture-avoiding mixed closure. *)
Definition compile_quantified_view check context env es start id v :=
 close_mixed start(view_count v)
 (compile_refining_resources check context(view_resources v)env es(start+view_count v)id).
Fixpoint compile_quantified_exposure check context views env es start id :=match views with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |v::vs=>HOr(compile_quantified_view check context env es start id v)
 (compile_quantified_exposure check context vs env es start id)end.
Lemma quantified_view_compile_meaning pred nl rho w check context env es start id v owned :
 mixed_meaning pred nl rho[]w(compile_quantified_view check context env es start id v)owned <->
 exists rho',agrees_below start rho rho' /\mixed_meaning pred nl rho'[]w
 (compile_refining_resources check context(view_resources v)env es(start+view_count v)id)owned.
Proof. apply close_mixed_meaning,compile_refining_context_bounded. Qed.
Lemma quantified_exposure_member pred nl rho w check context views env es start id owned :
 mixed_meaning pred nl rho[]w(compile_quantified_exposure check context views env es start id)owned <->
 exists v,In v views /\mixed_meaning pred nl rho[]w(compile_quantified_view check context env es start id v)owned.
Proof.
 induction views as[|v vs IH]; cbn[compile_quantified_exposure mixed_meaning].
 - cbn; unfold pure; firstorder.
 - rewrite IH; split.
   + intros[H|[r[M H]]]; [exists v|exists r]; cbn; auto.
   + intros[r[[<-|M]H]]; [left; exact H|right; exists r; auto].
Qed.
Lemma source_argument_nl_agrees nl rho rho' env w es start id :
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 agrees_below start rho rho' ->(source_argument_nl nl rho env w es id <->source_argument_nl nl rho' env w es id).
Proof.
 intros Env Vars Scope Agree; unfold source_argument_nl; split; intros[values[Eval NL]]; exists values; split; [|exact NL| |exact NL];
 apply(@arguments_evaluate_below_agree es env start rho rho' w values Scope Env Vars Agree); exact Eval.
Qed.
Theorem source_quantified_exposure_compile pred nl rho check context w original views env es start id :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->Forall(view_bounded start)views ->
 Forall(fun v=>Forall storage_resource(view_resources v))views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 quantified_exposure_complete pred original start views ->production_frame pred rho context w original ->
 source_argument_nl nl rho env w es id ->exists owned,
 mixed_meaning pred nl rho[]w(compile_quantified_exposure check context views env es start id)owned /\subperm owned(wperm w).
Proof.
 intros Sound Context State Bounds Shapes Env Vars Scope Private Locals Complete
 [po[pe[Old[Original[Apart[Subo Sube]]]]]] Source.
 destruct(Complete rho(wmem w)pe Original)as[v[Member[rho'[Agree Heap]]]].
 apply Forall_forall with(x:=v)in Bounds; [|exact Member].
 apply Forall_forall with(x:=v)in Shapes; [|exact Member].
 assert(models pred nl rho' context w)as Context'.
 { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Context. }
 assert(heap_meaning pred rho'(h(freeze context))(wmem w)po)as Old'.
 { apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Old. }
 assert(source_argument_nl nl rho' env w es id)as Source'.
 { apply(@source_argument_nl_agrees nl rho rho' env w es start id Env Vars Scope Agree); exact Source. }
 destruct(@source_refining_resources_compile pred nl rho' check context w(view_resources v)env es(start+view_count v)id
 Sound Context'(@below_mono start(start+view_count v)_ ltac:(lia)State)Bounds
 (@below_mono start(start+view_count v)_ ltac:(lia)Env)(@below_mono start(start+view_count v)_ ltac:(lia)Vars)
 Scope Private Shapes Locals ltac:(exists po,pe; auto)Source')as[owned[Formula Sub]].
 exists owned; split; [apply quantified_exposure_member; exists v; split; [exact Member|]|exact Sub].
 apply quantified_view_compile_meaning; exists rho'; auto.
Qed.
Theorem compiled_quantified_exposure_source pred nl rho check context w original views env es start id owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->Forall(view_bounded start)views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 quantified_exposure_sound pred original start views ->
 mixed_meaning pred nl rho[]w(compile_quantified_exposure check context views env es start id)owned ->subperm owned(wperm w) ->
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id.
Proof.
 intros Sound Context State Bounds Env Vars Scope Fold Formula Sub.
 apply quantified_exposure_member in Formula as[v[Member Formula]].
 apply quantified_view_compile_meaning in Formula as[rho'[Agree Formula]].
 apply Forall_forall with(x:=v)in Bounds; [|exact Member].
 assert(models pred nl rho' context w)as Context'.
 { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Context. }
 destruct(@compiled_refining_resources_source pred nl rho' check context w(view_resources v)env es(start+view_count v)id owned
 Sound Context'(@below_mono start(start+view_count v)_ ltac:(lia)State)Bounds
 (@below_mono start(start+view_count v)_ ltac:(lia)Env)(@below_mono start(start+view_count v)_ ltac:(lia)Vars)
 Scope Formula Sub)as[[po[pe[Old[Extra[Disjoint[Subo Sube]]]]]] Source].
 split.
 - exists po,pe; split.
   + apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Old.
   + split; [apply(Fold rho v Member); exists rho'; auto|auto].
 - apply(@source_argument_nl_agrees nl rho rho' env w es start id Env Vars Scope Agree); exact Source.
Qed.
Lemma compile_quantified_exposure_bounded check context views env es start id :
 below start(hformula_vars(compile_quantified_exposure check context views env es start id)).
Proof.
 induction views; cbn[compile_quantified_exposure hformula_vars].
 - intros x F; cbn in F; contradiction.
 - apply below_app; split; [apply close_mixed_bounded|exact IHviews].
Qed.
Definition produce_quantified_exposure check context views env es start id log Q :=
 produce_mixed check(clear_ordinary_context context)(compile_quantified_exposure check context views env es start id)start log Q.
Theorem produce_quantified_exposure_sound pred nl rho check context w original views env es start id log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 Forall(view_bounded start)views ->Forall(fun v=>Forall storage_resource(view_resources v))views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 quantified_exposure_complete pred original start views ->production_frame pred rho context w original ->
 source_argument_nl nl rho env w es id ->(forall next,preserves_log(Q next)) ->
 produce_quantified_exposure check context views env es start id log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Context Wf State Bounds Shapes Env Vars Scope Private Locals Complete Frame Source Keep Run Valid.
 destruct(@source_quantified_exposure_compile pred nl rho check context w original views env es start id
 Sound Context State Bounds Shapes Env Vars Scope Private Locals Complete Frame Source)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_quantified_exposure check context views env es start id)start(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Context)Wf(clear_ordinary_context_bounded State)
 (@compile_quantified_exposure_bounded check context views env es start id)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.
