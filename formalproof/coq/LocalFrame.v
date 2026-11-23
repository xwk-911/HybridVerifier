From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision ResourceFilter QuantifiedSupport ProductionBinders MemoryFrame ProgramExec
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopEntry.
Import ListNotations.
Set Implicit Arguments.

(* A retained private heap is an ambient footprint, not a second ownership
   copy of a resource mentioned by the invariant. For every actual invariant
   witness, require separation from the retained ordinary-heap footprint. *)
Definition local_frame_goal pred nl s invariant rho w :=
  forall pc po, subperm pc(wperm w) -> hybrid_meaning pred nl rho w invariant pc ->
    heap_meaning pred rho(h(freeze s))(wmem w)po -> disjoint pc po.
Definition check_local_frame pred nl s invariant log (Q:continuation) :=
  let '(out,ll):=addcheck s 0(local_frame_goal pred nl s invariant)log in Q out ll.
Lemma check_local_frame_keeps_log pred nl s invariant log Q : preserves_log Q -> forall v,
  In v log -> In v(snd(check_local_frame pred nl s invariant log Q)).
Proof. intros Keep v H; apply Keep; right; exact H. Qed.
Theorem check_local_frame_sound pred nl rho s w invariant log Q final :
  models pred nl rho s w -> preserves_log Q -> check_local_frame pred nl s invariant log Q=(true,final) ->
  log_valid pred nl final -> local_frame_goal pred nl s invariant rho w.
Proof.
  intros Model Keep Run Valid.
  assert(log_valid pred nl (snd(addcheck s 0(local_frame_goal pred nl s invariant)log)))as VL.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    pose proof(Keep(fst(addcheck s 0(local_frame_goal pred nl s invariant)log))
      (snd(addcheck s 0(local_frame_goal pred nl s invariant)log))v H)as Retained.
    change(check_local_frame pred nl s invariant log Q=(true,final))in Run.
    unfold check_local_frame in Run; cbn in Run,Retained; rewrite Run in Retained; exact Retained. }
  exact(@addcheck_log_requires_frozen_goal pred nl s 0(local_frame_goal pred nl s invariant)log VL rho w Model).
Qed.
Lemma local_frame_empty_valid pred nl s invariant : h(freeze s)=[] ->
  vc_valid pred nl(HVC 0(freeze s)(local_frame_goal pred nl s invariant)).
Proof. intros Empty rho w Model pc po Sub Inv Heap; rewrite Empty in Heap; intros a Hc Ho; apply(Heap a Ho). Qed.

Definition check_framed_body pred nl cert check wu cu specs code keep select s invariant guard body n log :=
  check_local_frame pred nl s invariant log(fun seed ll=>
    check_guarded_body pred nl cert check wu cu specs code keep select seed invariant guard body n ll).
Lemma check_framed_body_keeps_log pred nl cert check wu cu specs code keep select s invariant guard body n log v :
  In v log -> In v(snd(check_framed_body pred nl cert check wu cu specs code keep select s invariant guard body n log)).
Proof. apply check_local_frame_keeps_log; intros seed ll vc Member; apply check_guarded_body_keeps_log,Member. Qed.
Theorem framed_body_sound pred nl impl rho cert check wu cu specs code keep select s w invariant guard body
    value n po pc log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po -> subperm po(wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc(wperm w) ->
  cevaluates rho w guard value -> value<>0 ->
  check_framed_body pred nl cert check wu cu specs code keep select s invariant guard body n log=(true,final) ->
  log_valid pred nl final ->
  program_safe impl rho w body /\ forall after, program_runs impl rho w body after ->
    (exists value,cevaluates rho after guard value) /\
    exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Interfaces Model Wf Bs Bi Bg Bb Heap Subo Inv Subc Guard NZ Run Valid.
  assert(local_frame_goal pred nl s invariant rho w)as Frame.
  { eapply(@check_local_frame_sound pred nl rho s w invariant log
      (fun seed ll=>check_guarded_body pred nl cert check wu cu specs code keep select seed invariant guard body n ll)final).
    - exact Model.
    - intros seed ll v H; apply check_guarded_body_keeps_log,H.
    - exact Run.
    - exact Valid. }
  unfold check_framed_body,check_local_frame in Run; cbn [addcheck]in Run.
  exact(@guarded_body_sound pred nl impl rho cert check wu cu specs code keep select
    (State(freeze s)(HVC 0(freeze s)(local_frame_goal pred nl s invariant)::vcs s))w invariant guard body
    value n po pc (HVC 0(freeze s)(local_frame_goal pred nl s invariant)::log)final
    Interfaces Model Wf Bs Bi Bg Bb Heap Subo Inv Subc (Frame pc po Subc Inv Heap)Guard NZ Run Valid).
Qed.

(* A genuine residual heap already supplies the required separation from
   the footprint consumed in that same operation; no extra frame axiom. *)
Theorem residual_projection pred rho s before consumed keep :
  symbolic_models pred rho(freeze s)(transfer before consumed) ->
  exists po, heap_meaning pred rho(filter keep(h(freeze s)))(wmem before)po /\
    subperm po(wperm before) /\ disjoint consumed po.
Proof.
  intros [[p [Sub Heap]] Rest].
  destruct(@filter_heap_subperm pred rho keep(h(freeze s))(wmem before)p Heap)as[po [Included Projected]].
  exists po; split; [exact Projected|]. split.
  - intros a H; exact(proj1(Sub a(Included a H))).
  - intros a Hc Ho; exact(proj2(Sub a(Included a Ho))Hc).
Qed.
