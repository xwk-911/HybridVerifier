From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions MixedMatching MixedReadExpansion MixedConsumeCPS ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL RefiningDelta SourceArgumentCompilation
 InitializedLoadCoverage RefiningWitnesses RefiningPathConsume SharedResourceCompilation RefiningExplicitResources
 RefiningExplicitConsume RefiningPredicateConsume.
Import ListNotations.
Set Implicit Arguments.

(* A finite predicate unfolding preserves the SAME footprint. These are
   declaration obligations, not axioms about symbolic execution. Completeness
   is needed by produce; consumption only needs the reverse entailment. *)
Definition exposure_sound pred original alternatives :=forall rho rs,
 In rs alternatives ->forall m p,heap_meaning pred rho rs m p ->heap_meaning pred rho original m p.
Definition exposure_complete pred original alternatives :=forall rho m p,
 heap_meaning pred rho original m p ->exists rs,In rs alternatives /\heap_meaning pred rho rs m p.
Fixpoint compile_exposed_resources check context alternatives env es start id :=match alternatives with
 |[]=>HPhi(QAtom(QRelation(fun _=>False)[]))
 |rs::rest=>HOr(compile_refining_resources check context rs env es start id)
   (compile_exposed_resources check context rest env es start id)end.
Lemma exposed_compilation_member pred nl rho w check context alternatives env es start id owned :
 mixed_meaning pred nl rho[]w(compile_exposed_resources check context alternatives env es start id)owned <->
 exists rs,In rs alternatives /\mixed_meaning pred nl rho[]w(compile_refining_resources check context rs env es start id)owned.
Proof.
 induction alternatives as[|rs rest IH]; cbn[compile_exposed_resources mixed_meaning].
 - cbn; unfold pure; firstorder.
 - rewrite IH; split.
   + intros[H|[r[M H]]]; [exists rs|exists r]; cbn; auto.
   + intros[r[[<-|M]H]]; [left; exact H|right; exists r; auto].
Qed.
Theorem source_exposed_resources_compile pred nl rho check context w original alternatives env es start id :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 Forall(fun rs=>below start(flat_map resource_vars rs))alternatives ->
 Forall(fun rs=>Forall storage_resource rs)alternatives ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 exposure_complete pred original alternatives ->production_frame pred rho context w original ->
 source_argument_nl nl rho env w es id ->exists owned,
 mixed_meaning pred nl rho[]w(compile_exposed_resources check context alternatives env es start id)owned /\subperm owned(wperm w).
Proof.
 intros Sound Context State Bounds Shapes Env Vars Scope Private Locals Complete
 [po[pe[Old[Original[Apart[Subo Sube]]]]]] Source.
 destruct(Complete rho(wmem w)pe Original)as[rs[Member Heap]].
 apply Forall_forall with(x:=rs)in Bounds; [|exact Member].
 apply Forall_forall with(x:=rs)in Shapes; [|exact Member].
 destruct(@source_refining_resources_compile pred nl rho check context w rs env es start id
 Sound Context State Bounds Env Vars Scope Private Shapes Locals
 ltac:(exists po,pe; auto)Source)as[owned[Formula Sub]].
 exists owned; split; [apply exposed_compilation_member; exists rs; auto|exact Sub].
Qed.
Theorem compiled_exposed_resources_source pred nl rho check context w original alternatives env es start id owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 Forall(fun rs=>below start(flat_map resource_vars rs))alternatives ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 exposure_sound pred original alternatives ->
 mixed_meaning pred nl rho[]w(compile_exposed_resources check context alternatives env es start id)owned ->subperm owned(wperm w) ->
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id.
Proof.
 intros Sound Context State Bounds Env Vars Scope Fold Formula Sub.
 apply exposed_compilation_member in Formula as[rs[Member Formula]].
 apply Forall_forall with(x:=rs)in Bounds; [|exact Member].
 destruct(@compiled_refining_resources_source pred nl rho check context w rs env es start id owned
 Sound Context State Bounds Env Vars Scope Formula Sub)as[[po[pe[Old[Extra[Disjoint[Subo Sube]]]]]] Source].
 split; [exists po,pe; split; [exact Old|]; split; [eapply Fold; eassumption|auto]|exact Source].
Qed.
Definition consume_exposed_resources pred nl cert check loc context alternatives env es start id view choice witnesses s plan log Q :=
 match nth_error alternatives view with
 |None=>(false,log)
 |Some rs=>consume_refining_resources pred nl cert check loc context rs env es start id choice witnesses s plan log Q end.
Theorem consume_exposed_resources_sound pred nl rho cert check loc context original alternatives env es start id view choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->
 Forall(fun rs=>below start(flat_map resource_vars rs))alternatives ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 exposure_sound pred original alternatives ->preserves_log Q ->
 consume_exposed_resources pred nl cert check loc context alternatives env es start id view choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists owned pc explicit_owned out ll lf,
 mixed_meaning pred nl rho[]w(compile_exposed_resources check context alternatives env es start id)owned /\
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho original(wmem w)explicit_owned /\subperm explicit_owned pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State Bounds Env Vars Scope Fold Keep Run Valid.
 unfold consume_exposed_resources in Run; destruct(nth_error alternatives view)as[rs|]eqn:Choice; [|discriminate].
 assert(In rs alternatives)as Member by(eapply nth_error_In; exact Choice).
 apply Forall_forall with(x:=rs)in Bounds; [|exact Member].
 destruct(@consume_refining_arbitrary_resources_sound pred nl rho cert check loc context rs env es start id choice witnesses s w plan log Q final
 Sound Policy Model Wf Context State Bounds Env Vars Scope Keep Run Valid)
 as[owned[pc[pe[out[ll[lf[Formula[Frame[Source[Sub[Extra[Sube[After[Wout Rest]]]]]]]]]]]]]].
 exists owned,pc,pe,out,ll,lf; split; [apply exposed_compilation_member; exists rs; auto|].
 split.
 - destruct Frame as[po[pr[Old[Heap[D[Spo Spr]]]]]]; exists po,pr; split; [exact Old|].
   split; [eapply Fold; eassumption|auto].
 - split; [exact Source|]. split; [exact Sub|]. split; [eapply Fold; eassumption|].
   split; [exact Sube|]. split; [exact After|]. split; [exact Wout|exact Rest].
Qed.

From HybridQCP Require Import MixedProduction.
Lemma compile_exposed_resources_bounded check context alternatives env es start id :
 below start(hformula_vars(compile_exposed_resources check context alternatives env es start id)).
Proof.
 induction alternatives; cbn[compile_exposed_resources hformula_vars].
 - intros x F; cbn in F; contradiction.
 - apply below_app; split; [apply compile_refining_context_bounded|exact IHalternatives].
Qed.
Definition produce_exposed_resources check context alternatives env es start id log Q :=
 produce_mixed check(clear_ordinary_context context)
 (compile_exposed_resources check context alternatives env es start id)start log Q.
Theorem produce_exposed_resources_sound pred nl rho check context w original alternatives env es start id log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 Forall(fun rs=>below start(flat_map resource_vars rs))alternatives ->
 Forall(fun rs=>Forall storage_resource rs)alternatives ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 exposure_complete pred original alternatives ->production_frame pred rho context w original ->
 source_argument_nl nl rho env w es id ->(forall next,preserves_log(Q next)) ->
 produce_exposed_resources check context alternatives env es start id log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Context Wf State Bounds Shapes Env Vars Scope Private Locals Complete Frame Source Keep Run Valid.
 destruct(@source_exposed_resources_compile pred nl rho check context w original alternatives env es start id
 Sound Context State Bounds Shapes Env Vars Scope Private Locals Complete Frame Source)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_exposed_resources check context alternatives env es start id)start(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Context)Wf(clear_ordinary_context_bounded State)
 (@compile_exposed_resources_bounded check context alternatives env es start id)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.
