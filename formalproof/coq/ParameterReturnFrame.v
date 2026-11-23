From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame HybridCallBoundary
 ParameterInitialization ParameterCleanup ParameterCleanupEntry ParameterCleanupCPS
 FunctionReturnCleanup InitializedReturningEntry.
Import ListNotations.
Set Implicit Arguments.
Theorem parameter_return_protected_effect rho before bs entry addresses middle expression value after frame :
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->
 memory_agrees frame(wmem entry)(wmem middle) ->subperm frame(wperm middle) ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 protected_call_effect before frame after.
Proof.
 intros Params Caller BodyMemory BodyPermission[Eval Cleanup].
 rewrite literal_cleanup_slot_values in Cleanup.
 destruct(@parameter_cleanup_preserves_caller_frame rho before bs entry addresses middle after frame Params Cleanup Caller BodyPermission)as[Env[Permission Memory]].
 constructor; [|exact Permission|exact Env].
 intros a Own; rewrite <-(Memory a Own),<-(BodyMemory a Own).
 exact(parameters_memory Params a(Caller a Own)).
Qed.
Theorem parameter_return_releases_addresses rho before bs entry addresses middle expression value after :
 parameters_run rho before bs entry addresses ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 forall a,In a addresses ->~wperm after a.
Proof.
 intros Params[Eval Cleanup]a Member Own; rewrite literal_cleanup_slot_values in Cleanup.
 apply(parameters_cleanup_permissions Cleanup a)in Own as[_ Outside].
 apply Outside; rewrite(parameter_slots_addresses Params); exact Member.
Qed.
Theorem returned_footprint_excludes_parameters rho before bs entry addresses middle expression value after owned :
 parameters_run rho before bs entry addresses ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 subperm owned(wperm after) ->disjoint owned(fun a=>In a addresses).
Proof.
 intros Params Return Sub a Own Member.
 exact(parameter_return_releases_addresses Params Return a Member(Sub a Own)).
Qed.
