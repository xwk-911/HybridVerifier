From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction MixedAssertions MixedProduction
 ReadArguments ArgumentCoverage RefiningLoad RefiningArguments RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadResourceSeeds AutomaticSeededSource AutomaticSeededProduction SourceAssertionWellFormed SourceExposureCoverage ExposedSourceFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem produce_exposed_source_sound pred nl rho check context w env f start logical_owned private_owned log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 source_exposure_coverage pred nl context env f start ->
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned ->
 heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->subperm private_owned(wperm w) ->
 subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 (forall next,preserves_log(Q next)) ->produce_seeded_source check context env f start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf State Env Vars Scope Coverage Source Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_exposed_compilation pred nl rho check context w env f start logical_owned private_owned
 Sound Model State Env Vars Scope Coverage Source Private SubPrivate SubSource Apart)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_seeded_source check context env f start)start(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)
 (@compile_seeded_source_bounded check context env f start)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.

Theorem well_formed_exposed_source_sound pred nl rho check context w env f start logical_owned private_owned log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 source_exposure_coverage pred nl context env f start ->
 read_source_meaning pred nl rho(map(denote rho)env)w f logical_owned ->
 heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->subperm private_owned(wperm w) ->
 subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 (forall next,preserves_log(Q next)) ->well_formed_seeded_source check context env f start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf State Env Vars Scope Coverage Source Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_exposed_compilation pred nl rho check context w env f start logical_owned private_owned
 Sound Model State Env Vars Scope Coverage Source Private SubPrivate SubSource Apart)as[owned[Formula Sub]].
 destruct(@well_formed_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_seeded_source check context env f start)start(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)
 (@compile_seeded_source_bounded check context env f start)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.

