From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions SourceArgumentCompilation MixedMatching MixedProduction MixedConsumeCPS ReadArguments ArgumentCoverage RefiningLoad
 QuantifiedResourceExposure GuardedResourceViews GuardedExposureProduction GuardedExposureConsume
 AutomaticGuardedViews.
Import ListNotations.
Set Implicit Arguments.
Definition produce_automatic_exposure check context body_env body env es start id log Q :=
 match automatic_resource_views body_env body start with
 |None=>(false,log)|Some views=>produce_guarded_exposure check context views env es start id log Q end.
Definition consume_automatic_exposure pred nl cert check loc context body_env body env es start id view witnesses choice read_witnesses s plan log Q :=
 match automatic_resource_views body_env body start with
 |None=>(false,log)|Some views=>consume_guarded_exposure pred nl cert check loc context views env es start id view witnesses choice read_witnesses s plan log Q end.
Theorem produce_automatic_exposure_sound pred nl rho check context w original body_env body views env es start id log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars body_env) ->below start(qformula_vars body) ->automatic_resource_views body_env body start=Some views ->
 formal_resource_declaration pred original body_env body ->
 Forall(fun v=>Forall storage_resource(view_resources(guarded_resources v)))views ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->
 Forall storage_resource(h(freeze context)) ->argument_locals_covered(gamma(freeze context))env es ->
 production_frame pred rho context w original ->source_argument_nl nl rho env w es id ->
 (forall next,preserves_log(Q next)) ->
 produce_automatic_exposure check context body_env body env es start id log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Context Wf State BodyEnv BodyVars Generated Declaration Shapes Env Vars Scope Private Locals Frame Source Keep Run Valid.
 unfold produce_automatic_exposure in Run; rewrite Generated in Run.
 destruct(@automatic_views_declaration pred original body_env body start views BodyEnv BodyVars Generated Declaration)as[Fold Complete].
 eapply produce_guarded_exposure_sound; [exact Sound|exact Context|exact Wf|exact State|
 exact(@automatic_views_bounded body_env body start views BodyEnv BodyVars Generated)|exact Shapes|exact Env|exact Vars|exact Scope|exact Private|
 exact Locals|exact Complete|exact Frame|exact Source|exact Keep|exact Run|exact Valid].
Qed.
Theorem consume_automatic_exposure_sound pred nl rho cert check loc context original body_env body env es start id view witnesses choice read_witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars body_env) ->below start(qformula_vars body) ->formal_resource_declaration pred original body_env body ->
 below start(terms_vars env) ->below start(arguments_vars es) ->arguments_scoped(length env)es ->preserves_log Q ->
 consume_automatic_exposure pred nl cert check loc context body_env body env es start id view witnesses choice read_witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists pc explicit_owned out ll lf,
 production_frame pred rho context w original /\source_argument_nl nl rho env w es id /\subperm pc(wperm w) /\
 heap_meaning pred rho original(wmem w)explicit_owned /\subperm explicit_owned pc /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context State BodyEnv BodyVars Declaration Env Vars Scope Keep Run Valid.
 unfold consume_automatic_exposure in Run; destruct(automatic_resource_views body_env body start)as[views|]eqn:Generated; [|discriminate].
 destruct(@automatic_views_declaration pred original body_env body start views BodyEnv BodyVars Generated Declaration)as[Fold Complete].
 eapply consume_guarded_exposure_sound; [exact Sound|exact Policy|exact Model|exact Wf|exact Context|exact State|
 exact(@automatic_views_bounded body_env body start views BodyEnv BodyVars Generated)|exact Env|exact Vars|exact Scope|exact Fold|exact Keep|exact Run|exact Valid].
Qed.
