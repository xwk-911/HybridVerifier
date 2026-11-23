From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState CallPrefixSafety RecursiveSourceMachine.
Import ListNotations.
Unset Implicit Arguments.
Inductive open_recursive_configuration (E:call_machine) :=
 | OR_internal(c:recursive_configuration)
 | OR_external(fn:nat)(args:list nat)(before:world)(current:call_configuration E)(stack:list recursive_frame).
Arguments OR_internal {E} c.
Arguments OR_external {E} fn args before current stack.
Definition open_recursive_outcome E(c:open_recursive_configuration E) :=match c with
 |OR_internal c=>recursive_outcome c|OR_external _ _ _ _ _=>None end.
Inductive open_recursive_step rho functions (external_names:nat->Prop)(E:call_machine) :
 open_recursive_configuration E->open_recursive_configuration E->Prop :=
 | ORS_internal c next :recursive_step rho functions c next ->
   open_recursive_step rho functions external_names E(OR_internal c)(OR_internal next)
 | ORS_enter fn args before stack :functions fn=None ->external_names fn ->
   open_recursive_step rho functions external_names E(OR_internal(RC_dispatch fn args before,stack))
    (OR_external fn args before(call_initial E fn args before)stack)
 | ORS_external fn args before current next stack :call_outcome E current=None ->call_transition E current next ->
   open_recursive_step rho functions external_names E(OR_external fn args before current stack)
    (OR_external fn args before next stack)
 | ORS_return fn args before current stack value after :call_outcome E current=Some(value,after) ->
   open_recursive_step rho functions external_names E(OR_external fn args before current stack)
    (OR_internal(RC_value value after,stack)).
Definition open_recursive_machine rho functions external_names E :=@CallMachine(open_recursive_configuration E)
 (fun fn args before=>OR_internal(RC_dispatch fn args before,[]))
 (open_recursive_step rho functions external_names E)(open_recursive_outcome E).
Lemma open_recursive_step_pending rho functions external_names E initial next :
 open_recursive_step rho functions external_names E initial next ->open_recursive_outcome E initial=None.
Proof. intro Step; destruct Step; cbn; try reflexivity; eapply recursive_step_pending; eassumption. Qed.
Lemma open_recursive_outcome_shape E c value after :open_recursive_outcome E c=Some(value,after) ->
 c=OR_internal(RC_value value after,[]).
Proof. destruct c; cbn; [intro Done; apply recursive_outcome_shape in Done; subst; reflexivity|discriminate]. Qed.
