From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
 PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame DeclarationCPS ScopeExitCPS
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates CertifiedTaggedSourceExit ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup
 NLFootprintSupport SupportedSourceExit ReturnSupportedPost SourceEntryWorldTransfer ReturnPermissionRestriction RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
Theorem related_parameter_cleanup frame small full slots saved small_after after :
 frame_restricted_world frame small full ->parameters_cleanup small slots saved small_after ->parameters_cleanup full slots saved after ->
 frame_restricted_world frame small_after after.
Proof.
 intros Rel Small Full; destruct Rel as[Frame Mem Env Perm].
 pose proof(parameters_cleanup_requires_live Small)as Live.
 constructor.
 - intros a Own; apply(parameters_cleanup_permissions Full a); split; [apply Frame,Own|].
   intro Member; apply in_map_iff in Member as[[address T][Equal Member]]; cbn in Equal; subst address.
   apply Forall_forall with(x:=(a,T))in Live; [|exact Member].
   exact(proj2(proj1(Perm a)(proj1 Live))Own).
 - exact(@cleanup_same_memory small slots saved small_after Small full after Mem Full).
 - rewrite(parameters_cleanup_environment Small),(parameters_cleanup_environment Full); reflexivity.
 - intro a; rewrite(parameters_cleanup_permissions Small a),(parameters_cleanup_permissions Full a),Perm; tauto.
Qed.
Theorem return_supported_post_related demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho small full saved frame value after :
 symcheck_sound canonical ->symcheck_sound check ->predicates_local(recursive_read_predicates canonical table nl) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->nl_demand_sound nl demand ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->
 below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars post) ->
 return_supported_post_cps demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->return_cleanup_executes rho full expression slots saved value after ->
 exists owned,subperm owned(wperm after) /\disjoint owned frame /\read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)after post owned.
Proof.
 intros Canonical Solver Local Update Scoped Demand Rel Model Wf Bound Expr Slots Bindings Env Args Post Run Valid Actual.
 destruct(@return_supported_post_sound demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho small saved
 Canonical Solver Local Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Run Valid)
 as(smallvalue & smallafter & owned & Small & Restored & Sub & Meaning).
 assert(cevaluates rho full expression smallvalue)as Eval.
 { eapply cevaluates_permission_extension; [exact(restricted_memory Rel)| |exact(restricted_environment Rel)|exact(proj1 Small)].
   intros a Own; exact(proj1(proj1(restricted_permissions Rel a)Own)). }
 assert(smallvalue=value)by(eapply cevaluates_deterministic; [exact Eval|exact(proj1 Actual)]); subst smallvalue.
 destruct(@related_parameter_cleanup frame small full(cleanup_slot_values rho slots)saved smallafter after Rel(proj2 Small)(proj2 Actual))as[Frame Mem EnvAfter Perm].
 exists owned; split; [intros a Own; exact(proj1(proj1(Perm a)(Sub a Own)))|]. split.
 - intros a Own Fr; exact(proj2(proj1(Perm a)(Sub a Own))Fr).
 - eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Meaning].
   split; [intros a Own; exact(proj1(proj1(Perm a)Own))|]. split; [intros a Own; apply Mem|].
   intros x Member a Binding; rewrite <-EnvAfter; exact Binding.
Qed.
