From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
 PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame DeclarationCPS ScopeExitCPS
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates CertifiedTaggedSourceExit ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup
 NLFootprintSupport SupportedSourceExit ReturnSupportedPost SourceEntryWorldTransfer ReturnPermissionRestriction RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import RelatedReturnSeparation.
Theorem return_supported_post_witness demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho small full saved frame value after :
 symcheck_sound canonical ->symcheck_sound check ->predicates_local(recursive_read_predicates canonical table nl) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->nl_demand_sound nl demand ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->
 below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars post) ->
 return_supported_post_cps demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->return_cleanup_executes rho full expression slots saved value after ->
 exists small_after owned,return_cleanup_executes rho small expression slots saved value small_after /\
 frame_restricted_world frame small_after after /\subperm owned(wperm small_after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm small_after))rho(value::terms_denote rho args)small_after post owned.
Proof.
 intros Canonical Solver Local Update Scoped Demand Rel Model Wf Bound Expr Slots Bindings Env Args Post Run Valid Actual.
 destruct(@return_supported_post_sound demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho small saved
 Canonical Solver Local Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Run Valid)
 as(smallvalue & smallafter & owned & Small & Restored & Sub & Meaning).
 assert(cevaluates rho full expression smallvalue)as Eval.
 { eapply cevaluates_permission_extension; [exact(restricted_memory Rel)| |exact(restricted_environment Rel)|exact(proj1 Small)].
   intros a Own; exact(proj1(proj1(restricted_permissions Rel a)Own)). }
 assert(smallvalue=value)by(eapply cevaluates_deterministic; [exact Eval|exact(proj1 Actual)]); subst smallvalue.
 exists smallafter,owned; split; [exact Small|]. split.
 - eapply related_parameter_cleanup; [exact Rel|exact(proj2 Small)|exact(proj2 Actual)].
 - split; [exact Sub|exact Meaning].
Qed.
