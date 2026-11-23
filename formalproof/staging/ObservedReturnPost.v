From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 ScopeExitCPS ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup FunctionReturnAgreement TaggedHeapPartition BorrowedAccessWrite BorrowedSourceExit.
From HybridQCP Require Import BorrowedReturnCleanup.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedReturnPost.
From HybridQCP Require Import BorrowedScopeFrame BorrowedReturnCleanupFrame.
From HybridQCP Require Import ObservedReadPartition.
From HybridQCPWork Require Import ObservedReturnCleanup.
Lemma observed_source_exit_separated fuel check table nl demand tags cert keep context env f start loc log Q final rho w owned protected :
 models(recursive_read_predicates check table nl)nl rho context w ->
 observed_access_model(recursive_read_predicates check table nl)rho w tags owned protected ->preserves_log Q ->
 consume_borrowed_source_exit fuel check table nl demand tags cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical owned /\subperm logical(wperm w) /\disjoint logical protected /\
 read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm w))rho(terms_denote rho env)w f logical.
Proof.
 intros Model[seen[Access[Apart Sub]]]Keep Run Valid.
 destruct(@borrowed_source_exit_separated fuel check table nl demand tags cert keep context env f start loc log Q final rho w owned seen Model Access Keep Run Valid)
 as[logical[Inside[Included[Separate Meaning]]]]. exists logical; split; [exact Inside|]. split; [exact Included|]. split; [intros x Own; apply Apart,Inside,Own|exact Meaning].
Qed.
Theorem return_observed_post_frame_sound demand fuel canonical check table nl checker cert upd code loc bindings slots tags s expression args post n log final rho w saved owned borrowed :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id parameters start,length parameters=read_predicate_arity(table id) ->below start(terms_vars parameters) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context parameters(read_predicate_body(table id))start) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars post) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 return_borrowed_post demand fuel canonical check table nl cert upd code loc bindings slots tags s expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists value after logical,
 return_cleanup_executes rho w expression slots saved value after /\wenv after=saved /\
 subperm logical(wperm after) /\disjoint logical borrowed /\
 (forall a,logical a ->owned a /\~In a(map fst(cleanup_slot_values rho slots))) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho(value::terms_denote rho args)after post logical /\borrowed_memory_effect w borrowed after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Shape Access Run Valid.
 destruct(@return_observed_cleanup_frame_sound fuel canonical check table nl demand checker upd code loc bindings slots tags s w expression n rho saved log
 (fun out_tags next value out ll=>consume_borrowed_source_exit fuel canonical table nl demand out_tags cert(fun _=>true)
 out(value::args)post next loc ll(fun _ remaining=>(true,remaining)))final owned borrowed
 Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Expr Slots Bindings Env Shape Access
 ltac:(intros out_tags next value out ll v Member; apply consume_borrowed_source_exit_keeps; [intros st logs u InLog; exact InLog|exact Member])Run Valid)
 as(rho1 & next & value & after & out & logs & lf & remaining & out_tags & Agree & Le & ValueBound & Return & Mout & Wout & Bout & Aout & Removed & ShapeOut & TagsBound & Checked & Vl & Vf & Effect & Saved).
 destruct(@observed_source_exit_separated fuel canonical table nl demand out_tags cert(fun _=>true)out(value::args)post next loc logs
 (fun _ remaining=>(true,remaining))lf rho1 after remaining borrowed Mout Aout ltac:(intros st ll v Member; exact Member)Checked Vf)
 as[logical[Inside[Sub[Apart Meaning]]]].
 exists(denote rho1 value),after,logical; split; [exact Return|].
 split; [exact(parameters_cleanup_environment(proj2 Return))|]. split; [exact Sub|]. split; [exact Apart|]. split.
 - intros a Own; apply Removed,Inside,Own.
 - split; [|exact Effect].
   change(read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho1(denote rho1 value::terms_denote rho1 args)after post logical)in Meaning.
   rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
   apply(@read_source_agree post(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho rho1
   (denote rho1 value::terms_denote rho args)after logical(bounded_agreement Post Agree)),Meaning.
Qed.

Theorem return_observed_post_frame_actual demand fuel canonical check table nl checker cert upd code loc bindings slots tags s expression args post n log final rho w saved owned borrowed value after :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id parameters start,length parameters=read_predicate_arity(table id) ->below start(terms_vars parameters) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context parameters(read_predicate_body(table id))start) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars post) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 return_borrowed_post demand fuel canonical check table nl cert upd code loc bindings slots tags s expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 return_cleanup_executes rho w expression slots saved value after ->
 exists logical,wenv after=saved /\
 subperm logical(wperm after) /\disjoint logical borrowed /\
 (forall a,logical a ->owned a /\~In a(map fst(cleanup_slot_values rho slots))) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho(value::terms_denote rho args)after post logical /\borrowed_memory_effect w borrowed after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Shape Access Run Valid Actual.
 destruct(@return_observed_post_frame_sound demand fuel canonical check table nl checker cert upd code loc bindings slots tags s expression args post n log final rho w saved owned borrowed
 Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Shape Access Run Valid)
 as(value1 & after1 & logical & Returned & Result).
 destruct(@return_cleanup_deterministic rho w expression slots saved value1 after1 value after Returned Actual)as[Value World].
 subst value1 after1; exists logical; exact Result.
Qed.
