From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure
 MixedAssertions MixedMatching MixedConsumeCPS ReadArguments ArgumentCoverage
 RefiningLoad RefiningArguments RefiningHeapOrigin RefiningContextNL SourceArgumentCompilation
 RefiningWitnesses RefiningPathConsume RefiningExplicitResources RefiningExplicitConsume RefiningPredicateConsume
 QuantifiedResourceExposure QuantifiedExposureConsume GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.

Lemma refining_resources_keep_log pred nl cert check loc context rs env es start id choice witnesses s plan log Q :
 preserves_log Q ->forall vc,In vc log ->
 In vc(snd(consume_refining_resources pred nl cert check loc context rs env es start id choice witnesses s plan log Q)).
Proof.
 intros Keep vc Member; unfold consume_refining_resources.
 destruct(nth_error(expand_refining_arguments check(add_resources context rs)env es start)choice)as[p|]; [|exact Member].
 destruct(Nat.eqb(length witnesses)(refined_next p-start)); [apply consume_refining_path_keeps; assumption|exact Member].
Qed.
Definition guarded_witness_vc loc s start witnesses v :=HVC loc(freeze s)
 (fun rho (_:world)=>view_guard v(terms_denote rho(map(witness_term start witnesses)(guard_arguments v)))).
Definition consume_guarded_exposure pred nl cert check loc context views env es start id view witnesses choice read_witnesses s plan log Q :=
 match nth_error views view with
 |None=>(false,log)
 |Some v=>if Nat.eqb(length witnesses)(view_count(guarded_resources v))then
 let vc:=guarded_witness_vc loc s start witnesses v in
 consume_refining_resources pred nl cert check loc context(instantiate_resource_view start witnesses(guarded_resources v))env es
 (witness_fresh start witnesses)id choice read_witnesses(State(freeze s)(vc::vcs s))plan(vc::log)Q
 else(false,log)end.
Lemma guarded_witness_certificate pred nl rho cert check loc context v env es start id witnesses choice read_witnesses s w plan log Q final :
 models pred nl rho s w ->preserves_log Q ->
 consume_refining_resources pred nl cert check loc context(instantiate_resource_view start witnesses(guarded_resources v))env es
 (witness_fresh start witnesses)id choice read_witnesses
 (State(freeze s)(guarded_witness_vc loc s start witnesses v::vcs s))plan
 (guarded_witness_vc loc s start witnesses v::log)Q=(true,final) ->log_valid pred nl final ->
 view_guard v(terms_denote rho(map(witness_term start witnesses)(guard_arguments v))).
Proof.
 intros Model Keep Run Valid.
 pose proof(@refining_resources_keep_log pred nl cert check loc context
 (instantiate_resource_view start witnesses(guarded_resources v))env es(witness_fresh start witnesses)id choice read_witnesses
 (State(freeze s)(guarded_witness_vc loc s start witnesses v::vcs s))plan
 (guarded_witness_vc loc s start witnesses v::log)Q Keep
 (guarded_witness_vc loc s start witnesses v)(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member.
 apply Forall_forall with(x:=guarded_witness_vc loc s start witnesses v)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Lemma instantiated_guarded_view_meaning pred rho start witnesses v m p :
 view_guard v(terms_denote rho(map(witness_term start witnesses)(guard_arguments v))) ->
 heap_meaning pred rho(instantiate_resource_view start witnesses(guarded_resources v))m p ->
 guarded_view_meaning pred rho start v m p.
Proof.
 intros Guard Heap; exists(env_valuation start rho(terms_denote rho witnesses)); split; [apply env_valuation_agrees|].
 split; [rewrite witness_terms_meaning in Guard; exact Guard|apply witness_heap_meaning; exact Heap].
Qed.
Theorem consume_guarded_exposure_sound pred nl rho cert check loc context original views env es start id view witnesses choice read_witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->Forall(guarded_view_bounded start)views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 guarded_exposure_sound pred original start views ->preserves_log Q ->
 consume_guarded_exposure pred nl cert check loc context views env es start id view witnesses choice read_witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists pc explicit_owned out ll lf,
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho original(wmem w)explicit_owned /\subperm explicit_owned pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context StateBound Bounds Env Vars Scope Fold Keep Run Valid.
 unfold consume_guarded_exposure in Run; destruct(nth_error views view)as[v|]eqn:Choice; [|discriminate].
 destruct(Nat.eqb(length witnesses)(view_count(guarded_resources v)))eqn:Arity; [|discriminate].
 assert(In v views)as Member by(eapply nth_error_In; exact Choice).
 pose proof(@guarded_witness_certificate pred nl rho cert check loc context v env es start id witnesses choice read_witnesses s w plan log Q final
 Model Keep Run Valid)as Guard.
 destruct(witness_fresh_properties start witnesses)as[Le WitnessBound].
 destruct(@consume_refining_arbitrary_resources_sound pred nl rho cert check loc context
 (instantiate_resource_view start witnesses(guarded_resources v))env es(witness_fresh start witnesses)id choice read_witnesses
 (State(freeze s)(guarded_witness_vc loc s start witnesses v::vcs s))w plan
 (guarded_witness_vc loc s start witnesses v::log)Q final
 Sound Policy Model Wf Context(@below_mono start _ _ Le StateBound)
 (@witnessed_resources_bounded(view_resources(guarded_resources v))start witnesses _ Le WitnessBound)
 (@below_mono start _ _ Le Env)(@below_mono start _ _ Le Vars)Scope Keep Run Valid)
 as[owned[pc[pe[out[ll[lf[Formula[Frame[Source[Sub[Extra[Sube[After[Wout Rest]]]]]]]]]]]]]].
 exists pc,pe,out,ll,lf; split.
 - destruct Frame as[po[pr[Old[Heap[D[Spo Spr]]]]]]; exists po,pr; split; [exact Old|].
   split; [apply(Fold rho v Member); eapply instantiated_guarded_view_meaning; eassumption|auto].
 - split; [exact Source|]. split; [exact Sub|].
   split; [apply(Fold rho v Member); eapply instantiated_guarded_view_meaning; eassumption|].
   split; [exact Sube|]. split; [exact After|]. split; [exact Wout|exact Rest].
Qed.
