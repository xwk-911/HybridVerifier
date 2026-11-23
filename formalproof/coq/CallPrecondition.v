From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  ContractInstantiation ReturnCall FreshCall CallArguments TemplateCall SourceCall.
Import ListNotations.
Set Implicit Arguments.

(* Expose the actual footprint checked by consume before a call. This fact is
   needed for frame proofs; merely exporting a successful post-state loses it. *)
Theorem template_call_precondition pred nl rho cert check upd code before s loc fn args destination T n
    pre plan post w log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf (freeze s) ->
  (forall next, preserves_log (Q next)) ->
  template_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q=(true,final) ->
  log_valid pred nl final -> exists pc, subperm pc (wperm w) /\
    formula_meaning pred rho (terms_denote rho args) pre (wmem w) pc.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  set (Tail := fun residual ll=>produce_call_template check residual post (Sym n::args) (S n) ll
    (fun next returned lp=>template_return_cps pred check upd code before
      (fresh_call_event loc fn args destination T n) next returned lp Q)).
  assert (preserves_log Tail) as KeepTail.
  { intros residual ll; apply produce_instantiated_keeps_log; intros next returned lp; apply template_return_keeps_log; exact Keep. }
  destruct (@consume_instantiated_sound pred nl rho cert check s w pre args plan log Tail final
    Sound Policy Model Wf KeepTail Run Valid) as [pc [out [ll [lf [Sub [Pre Rest]]]]]].
  exists pc; auto.
Qed.
Theorem source_call_precondition pred nl rho cert check upd code loc s fn es x T pre post select n w log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (flat_map cexpr_vars es) -> below n (qformula_vars pre) ->
  (forall next, preserves_log (Q next)) ->
  exec_source_call pred cert check upd code loc s fn es x T pre post select n log Q=(true,final) ->
  log_valid pred nl final -> forall values, arguments_evaluate rho w es values ->
  exists pc, subperm pc (wperm w) /\ formula_meaning pred rho values pre (wmem w) pc.
Proof.
  intros Sound Policy Model Wf Bs Bes Bpre Keep Run Valid values Actual.
  set (K := fun argstate args next ll=>match get_local x (gamma (freeze argstate)) with
    | None => (false,ll)
    | Some dest => template_call_cps pred cert check upd code s argstate loc fn args dest T next
        pre (select argstate args next) post ll Q end).
  assert (arguments_keeps_log K) as KeepK.
  { intros argstate args next ll v H; unfold K; destruct (get_local x (gamma (freeze argstate)));
      [apply template_call_keeps_log; auto|exact H]. }
  destruct (@eval_arguments_sound es pred nl rho check s w n log K final Sound Model Wf Bs Bes KeepK Run Valid)
    as [rho1 [argstate [args [na [arglog [argfinal [A1 [Le [Bstate [Bargs [Margs [Wargs [ArgsEval [CallRun [Vl Vf]]]]]]]]]]]]]]].
  assert (values=terms_denote rho1 args) as Values by (eapply arguments_evaluate_deterministic; eauto); subst values.
  unfold K in CallRun; destruct (get_local x (gamma (freeze argstate))) as [dest|] eqn:Get; [|discriminate].
  destruct (@template_call_precondition pred nl rho1 cert check upd code s argstate loc fn args dest T na
    pre (select argstate args na) post w arglog Q argfinal Sound Policy Margs Wargs Keep CallRun Vf) as [pc [Sub Pre]].
  exists pc; split; [exact Sub|].
  apply (@formula_meaning_agree pre pred rho rho1 (terms_denote rho1 args) (wmem w) pc (bounded_agreement Bpre A1)); exact Pre.
Qed.
