From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval PredicateConsume
  QuantifiedAssertions MemoryFrame CallBoundary TemplateCall ProgramExec ProgramEffects StorageShape Havoc HavocShape HavocExit LoopCutpoint
  SourceExamples SourceCallExamples ProgramExecExamples ProgramEffectsExamples.
Import ListNotations.
Definition single_call_body := PCall 10 0 [] 3 0.
Definition call_iteration_effects : effect_trace := [fun _=>False;fun a=>a=1].
Lemma single_call_prefix b : b=0 \/ b=1 -> loop_effect_prefix no_pred bit_specs bit_impl (fun _=>0)
  (CAtom(ELocal 3 0)) single_call_body 1 framed_world (bit_middle b) call_iteration_effects.
Proof.
  intro Bit; change (loop_effect_prefix no_pred bit_specs bit_impl (fun _=>0) (CAtom(ELocal 3 0))
    single_call_body 1 framed_world (bit_middle b) (call_iteration_effects++[])).
  eapply LE_step with (v:=7) (w1:=bit_middle b).
  - constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
  - discriminate.
  - apply bit_call_effect,Bit.
  - constructor.
Qed.
Definition any_local (_ : resource) := true.
Definition body_seed := fst(loop_seed any_local any_local caller_state 0).
Definition exit_seed := fst(loop_exit_seed no_solver any_local caller_state 0).
Lemma empty_calls_satisfy_scope calls : Forall (observed_valid no_pred bit_specs (fun _=>0)) calls ->
  havoc_scope any_local no_pred (fun _=>0) framed_world call_iteration_effects calls (h(freeze caller_state)).
Proof.
  intros Valid r [<-|[]]; cbn.
  apply (@empty_preconditions_consume_no_storage no_pred bit_specs (fun _=>0) calls ltac:(intro fn; reflexivity) Valid).
Qed.
Theorem body_seed_represents_both_concrete_call_results b : b=0 \/ b=1 -> exists rho',
  models no_pred FreshCallExamples.result_nl rho' body_seed (bit_middle b) /\ rho' 0=b /\
  heap_wf(freeze body_seed) /\ bounded_state 1 body_seed.
Proof.
  intro Bit.
  destruct (@loop_body_seed_from_prefix no_pred FreshCallExamples.result_nl bit_specs bit_impl (fun _=>0)
    (CAtom(ELocal 3 0)) single_call_body 1 framed_world (bit_middle b) call_iteration_effects caller_state 0 any_local
    ltac:(intros id args; apply emp_local) (single_call_prefix b Bit) framed_caller_model ltac:(intros x H; contradiction))
    as [calls [Valid All]].
  destruct (All any_local (empty_calls_satisfy_scope calls Valid)) as [rho' [Agree [Le [Model [Wf Bound]]]]].
  change (models no_pred FreshCallExamples.result_nl rho' body_seed (bit_middle b)) in Model.
  pose proof (@snapshot_resource_holds no_pred FreshCallExamples.result_nl rho' (freeze body_seed) (bit_middle b)
    (Storage(Cell(Lit 1) 0 (Some(Sym 0)))) Model ltac:(left; left; reflexivity)) as H.
  pose proof (@storage_holds_cell no_pred rho' (bit_middle b) (Cell(Lit 1) 0 (Some(Sym 0))) H) as [_ [_ Value]].
  cbn in Value; exists rho'; split; [exact Model|]. split; [congruence|]. split; assumption.
Qed.
Lemma call_effects_only_touch_local a : touches call_iteration_effects a -> a=1.
Proof. intros [p [[<-|[<-|[]]] Owned]]; [contradiction|exact Owned]. Qed.
Lemma caller_symbolic_with_empty_consumption : symbolic_models no_pred (fun _=>0)
  (freeze caller_state) (transfer framed_world (fun _=>False)).
Proof.
  destruct framed_caller_model as [[p [Sub Heap]] [Opt [Env [Path NL]]]].
  split.
  - exists p; split; [intros a Own; split; [apply Sub,Own|tauto]|exact Heap].
  - split; [constructor|]. split; assumption.
Qed.
Theorem exit_seed_represents_both_concrete_call_results b : b=0 \/ b=1 -> exists rho',
  models no_pred FreshCallExamples.result_nl rho' exit_seed (bit_middle b) /\
  heap_wf(freeze exit_seed) /\ bounded_state 1 exit_seed.
Proof.
  intro Bit.
  destruct (@loop_exit_seed_from_prefix no_pred FreshCallExamples.result_nl bit_specs bit_impl (fun _=>0)
    (CAtom(ELocal 3 0)) single_call_body 1 framed_world (bit_middle b) call_iteration_effects (fun _=>False) caller_state 0 no_solver
    ltac:(intros id args; apply emp_local) no_solver_sound (single_call_prefix b Bit) caller_symbolic_with_empty_consumption
    ltac:(split; [constructor|discriminate]) ltac:(intros x H; contradiction)) as [calls [Valid All]].
  destruct (All any_local (empty_calls_satisfy_scope calls Valid)
    ltac:(intros a Own Touched; exists (Lit 1); split; [left; reflexivity|apply call_effects_only_touch_local,Touched]))
    as [rho' [Agree [Le Rest]]]; exists rho'; exact Rest.
Qed.
Example zero_return_reaches_a_real_loop_exit : cevaluates (fun _=>0) (bit_middle 0) (CAtom(ELocal 3 0)) 0.
Proof. constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity]. Qed.
Example body_and_exit_keep_different_modes :
  isHybrid(freeze body_seed)=false /\ isHybrid(freeze exit_seed)=true /\
  eta(freeze body_seed)=[] /\ eta(freeze exit_seed)=[].
Proof. repeat split; reflexivity. Qed.

(* A callee may discard precisely the ownership it was given. The ordinary
   frame contract alone therefore cannot justify retaining that local slot. *)
Definition dropped_cell_world w := World (fun a=>if Nat.eq_dec a 1 then None else wmem w a)
  (without (wperm w) 1) (wenv w).
Lemma discard_transferred_cell_is_a_valid_frame w : call_frame_effect w (fun a=>a=1) (dropped_cell_world w).
Proof.
  constructor.
  - intros a [Own Away]; cbn; destruct (Nat.eq_dec a 1); [contradiction|reflexivity].
  - intros a [Own Away]; split; assumption.
  - reflexivity.
Qed.
Theorem passed_local_is_not_automatically_preserved :
  storage_shape true framed_world 1 0 /\ ~storage_shape true (dropped_cell_world framed_world) 1 0.
Proof.
  split.
  - split; [left; reflexivity|]. split; [discriminate|exists 7; reflexivity].
  - intros [[Owned Impossible] Rest]; apply Impossible; reflexivity.
Qed.
