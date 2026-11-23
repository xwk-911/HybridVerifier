From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
 PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame DeclarationCPS ScopeExitCPS
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates CertifiedTaggedSourceExit.
From HybridQCP Require Import ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import NLFootprintSupport.
From HybridQCP Require Import SupportedSourceExit.
Section SupportedReturn.
Variable demand:nl_demand.
Definition return_supported_post_cps fuel canonical check table nl cert upd code loc bindings slots s expression args post n log :=
 return_cleanup_cps(recursive_read_predicates canonical table nl)check upd code loc bindings slots s expression n log
 (fun next value out ll=>consume_supported_source_exit fuel canonical table nl demand cert(fun _=>true)out(value::args)post next loc ll(fun _ remaining=>(true,remaining))).
Lemma return_supported_post_keeps fuel canonical check table nl cert upd code loc bindings slots s expression args post n log :
 forall v,In v log ->In v(snd(return_supported_post_cps fuel canonical check table nl cert upd code loc bindings slots s expression args post n log)).
Proof.
 apply return_cleanup_keeps; intros next value out ll v Member.
 apply consume_supported_source_exit_keeps; [intros st logs u InLog; exact InLog|exact Member].
Qed.
Theorem return_supported_post_sound fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho w saved :
 symcheck_sound canonical ->symcheck_sound check ->predicates_local(recursive_read_predicates canonical table nl) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars post) ->
 return_supported_post_cps fuel canonical check table nl cert upd code loc bindings slots s expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists value after owned,return_cleanup_executes rho w expression slots saved value after /\wenv after=saved /\
 subperm owned(wperm after) /\read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after)) rho(value::terms_denote rho args)after post owned.
Proof.
 intros Canonical Solver Local Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Run Valid.
 destruct(@return_cleanup_cps_sound(recursive_read_predicates canonical table nl)nl rho check upd code loc bindings slots s w expression n saved log
 (fun next value out ll=>consume_supported_source_exit fuel canonical table nl demand cert(fun _=>true)out(value::args)post next loc ll(fun _ remaining=>(true,remaining)))final
 Solver Local Update Scoped Model Wf Bound Expr Slots Bindings Env
 ltac:(intros next value out ll v Member; apply consume_supported_source_exit_keeps; [intros st logs u InLog; exact InLog|exact Member])Run Valid)
 as(rho1 & next & result & out & after & ll & lf & Agree & Le & ResultBound & Return & Model1 & Wf1 & Bound1 & Checked & Vl & Vf).
 assert(below next(terms_vars(result::args)))as Arguments.
 { cbn; apply below_app; split; [exact ResultBound|exact(@below_mono n next _ Le Args)]. }
 destruct(@supported_source_exit_reflects fuel canonical table nl demand cert(fun _=>true)out(result::args)post next loc ll(fun _ remaining=>(true,remaining))lf rho1 after
 Model1 ltac:(intros st logs v Member; exact Member)Checked Vf)as[owned[Sub Meaning]].
 exists(denote rho1 result),after,owned; split; [exact Return|]. split.
 - exact(parameters_cleanup_environment(proj2 Return)).
 - split; [exact Sub|].
   change(read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after)) rho1(denote rho1 result::terms_denote rho1 args)after post owned)in Meaning.
   rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
   apply(@read_source_agree post(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after)) rho rho1(denote rho1 result::terms_denote rho args)after owned(bounded_agreement Post Agree)),Meaning.
Qed.

End SupportedReturn.
