From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  MemoryFrame ReturnCall ConsumeBounds CallBounds CallArguments TemplateCall.
Import ListNotations.
Set Implicit Arguments.
Definition plan_selector := state -> list term -> nat -> match_plan.
Definition selector_scoped (select : plan_selector) := forall s args n,
  bounded_state n s -> below n (terms_vars args) -> below n (plan_vars (select s args n)).
Definition exec_source_call pred cert check upd code loc s fn es x T pre post select n log Q :=
  eval_arguments check s es n log (fun argstate args next ll =>
    match get_local x (gamma (freeze argstate)) with
    | None => (false,ll)
    | Some destination => template_call_cps pred cert check upd code s argstate loc fn args destination T next
        pre (select argstate args next) post ll Q end).
Theorem exec_source_call_keeps_log pred cert check upd code loc s fn es x T pre post select n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_source_call pred cert check upd code loc s fn es x T pre post select n log Q)).
Proof.
  intros Keep; apply eval_arguments_keeps_log.
  intros argstate args next ll v H; destruct (get_local x (gamma (freeze argstate)));
    [apply template_call_keeps_log; auto|exact H].
Qed.

(* Existentially select the deterministically evaluated argument values; then
   quantify over EVERY callee result. No source-call nondeterminism is hidden
   by proving only the existence of one successful whole-call execution. *)
Theorem exec_source_call_sound pred nl rho cert check upd code loc s fn es x T pre post select n w impl log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred -> declared_contract pred impl fn pre post ->
  call_updater_sound pred nl (interpreted_call impl) upd -> call_updater_scoped upd -> selector_scoped select ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (flat_map cexpr_vars es) ->
  below n (qformula_vars pre) -> below n (qformula_vars post) -> (forall next, preserves_log (Q next)) ->
  exec_source_call pred cert check upd code loc s fn es x T pre post select n log Q = (true,final) -> log_valid pred nl final ->
  exists values address,
    arguments_evaluate rho w es values /\ wenv w x = Some address /\
    (exists v middle, impl fn values w v middle) /\
    (forall v middle, impl fn values w v middle ->
      exists rho' next out w' local_log after_log,
        agrees_below n rho rho' /\ n < next /\ concrete_write middle address T v w' /\
        models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
        Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log).
Proof.
  intros Sound Policy Local Contract Update Scope SelectScope Model Wf Bs Bes Bpre Bpost Keep Run Valid.
  set (K := fun argstate args next ll => match get_local x (gamma (freeze argstate)) with
    | None => (false,ll)
    | Some destination => template_call_cps pred cert check upd code s argstate loc fn args destination T next
        pre (select argstate args next) post ll Q end).
  assert (arguments_keeps_log K) as KeepK.
  { intros argstate args next ll v H; unfold K; destruct (get_local x (gamma (freeze argstate)));
      [apply template_call_keeps_log; auto|exact H]. }
  destruct (@eval_arguments_sound es pred nl rho check s w n log K final Sound Model Wf Bs Bes KeepK Run Valid)
    as [rho1 [argstate [args [na [arglog [argfinal [A1 [Le [Bstate [Bargs [Margs [Wargs [ArgsEval [CallRun [Vl Vf]]]]]]]]]]]]]]].
  unfold K in CallRun; destruct (get_local x (gamma (freeze argstate))) as [destination|] eqn:Get; [|discriminate].
  assert (below na (term_vars destination)) as Bdest by (eapply get_local_bounded; eauto).
  assert (wenv w x = Some (denote rho1 destination)) as Address.
  { eapply get_local_sound; [exact (proj1 (proj2 (proj2 Margs)))|exact Get]. }
  assert (models pred nl rho1 s w) as Before.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A1)); exact Model. }
  pose proof (@template_call_has_result pred nl rho1 cert check upd code s argstate loc fn args destination T na pre
    (select argstate args na) post impl w arglog Q argfinal Sound Policy Contract Margs Wargs Keep CallRun Vf) as Exists.
  exists (terms_denote rho1 args),(denote rho1 destination); split; [exact ArgsEval|]. split; [exact Address|].
  split; [exact Exists|]. intros v middle Step.
  destruct (@template_call_sound pred nl rho1 cert check upd code s argstate loc fn args destination T na pre
    (select argstate args na) post impl w v middle arglog Q argfinal Sound Policy Local Contract Update Scope Before Margs Wargs
    (@below_mono n na _ Le Bs) Bstate Bargs Bdest (@below_mono n na _ Le Bpre) (@below_mono n na _ Le Bpost)
    (SelectScope argstate args na Bstate Bargs) Keep CallRun Vf Step)
    as [rho2 [next [out [w' [ll [lf [A2 [Lt [Write [M [Wo [B [End [Vll Vlf]]]]]]]]]]]]]].
  exists rho2,next,out,w',ll,lf; split.
  - intros z Hz; rewrite A2; [apply A1; exact Hz|lia].
  - split; [lia|tauto].
Qed.
