From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  MemoryFrame ReturnCall ConsumeBounds CallBounds CallArguments TemplateCall SourceCall HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall HybridSourceCall MixedAssertions MixedInstantiation MixedTemplateCall DeclarationCPS FiniteMixedCalls AllocatorTemplate MixedSourceCall.
Import ListNotations.
Set Implicit Arguments.
Definition exec_source_allocator_call pred nl cert check keep upd code loc s fn es x T pre post allocation select n log Q :=
  eval_arguments check s es n log (fun argstate args next ll =>
    match get_local x (gamma (freeze argstate)) with
    | None => (false,ll)
    | Some destination => allocator_template_call pred nl cert check (keep argstate args) upd code s argstate loc fn args destination T next
        pre (select argstate args next) post allocation ll Q end).
Theorem exec_source_allocator_call_keeps_log pred nl cert check keep upd code loc s fn es x T pre post allocation select n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (exec_source_allocator_call pred nl cert check keep upd code loc s fn es x T pre post allocation select n log Q)).
Proof.
  intros Keep; apply eval_arguments_keeps_log.
  intros argstate args next ll v H; destruct (get_local x (gamma (freeze argstate)));
    [apply allocator_template_keeps; auto|exact H].
Qed.

(* Existentially select the deterministically evaluated argument values; then
   quantify over EVERY callee result. No source-call nondeterminism is hidden
   by proving only the existence of one successful whole-call execution. *)
Theorem exec_source_allocator_call_sound pred nl rho cert check keep upd code loc s fn es x T pre post allocation select n w impl private log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred -> finite_mixed_contract pred nl impl fn private pre post allocation -> finite_world w ->
  call_updater_sound pred nl (interpreted_call impl) upd -> call_updater_scoped upd -> selector_scoped select -> private_selector_sound pred nl keep private ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (flat_map cexpr_vars es) ->
  below n (hformula_vars pre) -> below n (hformula_vars post) -> (forall next, preserves_log (Q next)) ->
  exec_source_allocator_call pred nl cert check keep upd code loc s fn es x T pre post allocation select n log Q = (true,final) -> log_valid pred nl final ->
  exists values address,
    arguments_evaluate rho w es values /\ wenv w x = Some address /\
    (exists v middle, impl fn values w v middle) /\
    (forall v middle, impl fn values w v middle ->
      exists rho' next out w' local_log after_log,
        agrees_below n rho rho' /\ n < next /\ concrete_write middle address T v w' /\
        models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
        Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log).
Proof.
  intros Sound Policy Local Contract Fin Update Scope SelectScope Private Model Wf Bs Bes Bpre Bpost Keep Run Valid.
  set (K := fun argstate args next ll => match get_local x (gamma (freeze argstate)) with
    | None => (false,ll)
    | Some destination => allocator_template_call pred nl cert check (keep argstate args) upd code s argstate loc fn args destination T next
        pre (select argstate args next) post allocation ll Q end).
  assert (arguments_keeps_log K) as KeepK.
  { intros argstate args next ll v H; unfold K; destruct (get_local x (gamma (freeze argstate)));
      [apply allocator_template_keeps; auto|exact H]. }
  destruct (@eval_arguments_sound es pred nl rho check s w n log K final Sound Model Wf Bs Bes KeepK Run Valid)
    as [rho1 [argstate [args [na [arglog [argfinal [A1 [Le [Bstate [Bargs [Margs [Wargs [ArgsEval [CallRun [Vl Vf]]]]]]]]]]]]]]].
  unfold K in CallRun; destruct (get_local x (gamma (freeze argstate))) as [destination|] eqn:Get; [|discriminate].
  assert (below na (term_vars destination)) as Bdest by (eapply get_local_bounded; eauto).
  assert (wenv w x = Some (denote rho1 destination)) as Address.
  { eapply get_local_sound; [exact (proj1 (proj2 (proj2 Margs)))|exact Get]. }
  assert (models pred nl rho1 s w) as Before.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A1)); exact Model. }
  pose proof (@allocator_template_has_result pred nl rho1 cert check (keep argstate args) upd code s argstate loc fn args destination T na pre
    (select argstate args na) post allocation impl private w arglog Q argfinal Sound Policy Contract Fin Margs Wargs Keep CallRun Vf) as Exists.
  exists (terms_denote rho1 args),(denote rho1 destination); split; [exact ArgsEval|]. split; [exact Address|].
  split; [exact Exists|]. intros v middle Step.
  destruct (@allocator_template_sound pred nl rho1 cert check (keep argstate args) upd code s argstate loc fn args destination T na pre
    (select argstate args na) post allocation impl private w v middle arglog Q argfinal Sound Policy Local Contract Fin Update Scope (Private argstate args rho1 w na Margs Bstate Bargs) Before Margs Wargs
    (@below_mono n na _ Le Bs) Bstate Bargs Bdest (@below_mono n na _ Le Bpre) (@below_mono n na _ Le Bpost)
    (SelectScope argstate args na Bstate Bargs) Keep CallRun Vf Step)
    as [rho2 [next [out [w' [ll [lf [A2 [Lt [Write [M [Wo [B [End [Vll Vlf]]]]]]]]]]]]]].
  exists rho2,next,out,w',ll,lf; split.
  - intros z Hz; rewrite A2; [apply A1; exact Hz|lia].
  - split; [lia|tauto].
Qed.

Lemma source_allocator_none pred nl cert check keep upd code loc s fn es x T pre post select n log Q :
  exec_source_allocator_call pred nl cert check keep upd code loc s fn es x T pre post None select n log Q=
  exec_source_mixed_call pred nl cert check keep upd code loc s fn es x T pre post select n log Q.
Proof. reflexivity. Qed.
