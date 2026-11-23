From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
 PredicateConsume QuantifiedSupport ProductionBinders ProductionBounds MemoryFrame DeclarationCPS ScopeExitCPS
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates CertifiedTaggedSourceExit.
From HybridQCP Require Import ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import NLFootprintSupport.
From HybridQCP Require Import SupportedSourceExit.
From HybridQCP Require Import ReturnSupportedPost SourceEntryWorldTransfer SeparatedSourceExit.
From HybridQCP Require Import ReturnPermissionRestriction.
Theorem return_supported_post_separated demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho w saved frame value after :
 symcheck_sound canonical ->symcheck_sound check ->predicates_local(recursive_read_predicates canonical table nl) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 nl_demand_sound nl demand ->
 models(recursive_read_predicates canonical table nl)nl rho s(world_without_permission w frame) ->heap_wf(freeze s) ->bounded_state n s ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 below n(terms_vars args) ->below n(read_formula_vars post) ->
 return_supported_post_cps demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 return_cleanup_executes rho w expression slots saved value after ->
 exists owned,subperm owned(wperm after) /\disjoint owned frame /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)after post owned.
Proof.
 intros Canonical Solver Local Update Scoped Demand Model Wf Bound Expr Slots Bindings Env Args Post Run Valid Actual.
 destruct(@return_supported_post_sound demand fuel canonical check table nl cert upd code loc bindings slots s expression args post n log final rho(world_without_permission w frame)saved
 Canonical Solver Local Update Scoped Model Wf Bound Expr Slots Bindings Env Args Post Run Valid)
 as(smallvalue & smallafter & owned & Small & Restored & Sub & Meaning).
 assert(cevaluates rho w expression smallvalue)as Eval.
 { eapply cevaluates_permission_extension; [| | |exact(proj1 Small)].
   - intros a; reflexivity.
   - intros a Own; exact(proj1 Own).
   - reflexivity. }
 assert(smallvalue=value)as Equal by(eapply cevaluates_deterministic; [exact Eval|exact(proj1 Actual)]); subst smallvalue.
 destruct(@cleanup_restriction_correspondence w frame(cleanup_slot_values rho slots)saved smallafter after(proj2 Small)(proj2 Actual))as[Mem[EnvEqual Perm]].
 exists owned; split.
 - intros a Own; exact(proj1(proj1(Perm a)(Sub a Own))).
 - split.
   + intros a Own Frame; exact(proj2(proj1(Perm a)(Sub a Own))Frame).
   + eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Meaning].
     split; [intros a Own; exact(proj1(proj1(Perm a)Own))|]. split.
     * intros a Own; apply Mem.
     * intros x Member a Binding; rewrite <-EnvEqual; exact Binding.
Qed.
