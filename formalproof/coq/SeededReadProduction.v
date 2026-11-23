From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction MixedAssertions MixedProduction
 ReadArguments ArgumentCoverage RefiningLoad RefiningArguments RefiningContextNL
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds
 ReadSeedParameters SeededReadCaseExpansion SeededReadCompilation.
Import ListNotations.
Set Implicit Arguments.
Definition produce_seeded_case check context c start log Q :=
 produce_mixed check(clear_ordinary_context context)(compile_seeded_case check context c start)start log Q.
Lemma produce_seeded_case_keeps check context c start log Q :
 (forall next,preserves_log(Q next)) ->forall vc,In vc log ->In vc(snd(produce_seeded_case check context c start log Q)).
Proof. apply produce_mixed_keeps_log. Qed.
Theorem produce_seeded_case_sound pred nl rho check context w c start logical_owned private_owned log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(read_case_vars c) ->read_case_scoped 0 c ->Forall storage_resource(h(freeze context)) ->read_spine_storage(read_case_spine c) ->
 argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 read_case_meaning pred nl rho[]w c logical_owned ->heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->
 subperm private_owned(wperm w) ->subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 (forall next,preserves_log(Q next)) ->produce_seeded_case check context c start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf State Vars Scope PrivateShape Shape Locals Source Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_seeded_case_compiles pred nl rho check context w c start logical_owned private_owned
 Sound Model State Vars Scope PrivateShape Shape Locals Source Private SubPrivate SubSource Apart)as[owned[Formula Sub]].
 destruct(@produce_mixed_sound pred nl rho check(clear_ordinary_context context)w
 (compile_seeded_case check context c start)start(fun _=>False)owned log Q final
 Sound(clear_ordinary_context_model Model)Wf(clear_ordinary_context_bounded State)
 (@compile_seeded_case_bounded check context c start)
 ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)Formula Sub
 ltac:(intros a H F; contradiction)Keep Run Valid)
 as[rho'[next[out[pout[ll[lf Facts]]]]]].
 exists rho',next,out,pout,owned,ll,lf; exact Facts.
Qed.
