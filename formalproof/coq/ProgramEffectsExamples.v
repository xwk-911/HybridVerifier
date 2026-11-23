From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions MemoryFrame WriteCPS AssignmentCPS CallBoundary ReturnCall CallArguments TemplateCall SourceCall
  ProgramExec ProgramContracts ProgramEffects HavocExit SourceExamples SourceCallExamples CallBoundaryExamples ProgramExecExamples.
Import ListNotations.

(* The sentinel is OWNED and initialized. A proof about an absent/unowned
   address would not test the protected frame required by loop reconstruction. *)
Definition framed_world := World (fun a=>if Nat.eq_dec a 2 then Some(0,Some 99) else wmem caller_world a)
  (fun a=>a=1 \/ a=2) (wenv caller_world).
Lemma framed_caller_model : models no_pred FreshCallExamples.result_nl (fun _=>0) caller_state framed_world.
Proof.
  split.
  - exists (fun a=>a=1); split; [intros a H; left; exact H|].
    exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a H; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|].
    split; [constructor|]. constructor; [reflexivity|constructor].
Qed.
Definition bit_middle b := written_world framed_world 1 0 b.
Definition bit_framed_final b := written_world (bit_middle b) 1 0 (if Nat.eqb b 0 then 22 else 11).
Definition bit_effects : effect_trace := [fun _=>False;fun a=>a=1;fun a=>a=1].
Lemma bit_call_effect b : b=0 \/ b=1 -> program_effect_run no_pred bit_specs bit_impl (fun _=>0)
  framed_world (PCall 10 0 [] 3 0) (bit_middle b) [fun _=>False;fun a=>a=1].
Proof.
  intro Bit; eapply PE_call with (values:=[]) (address:=1) (result:=b) (pc:=fun _=>False) (middle:=framed_world).
  - constructor.
  - reflexivity.
  - intros a H; contradiction.
  - intros a H; contradiction.
  - split; [exact Bit|reflexivity].
  - constructor; [intros a H; reflexivity|intros a H; exact (proj1 H)|reflexivity].
  - econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Lemma bit_branch_effect b : b=0 \/ b=1 -> program_effect_run no_pred bit_specs bit_impl (fun _=>0)
  (bit_middle b) (PIf (CAtom(ELocal 3 0))
    (PAssign 11 (LocalLvalue 3) (CAtom(EValue(Lit 11))) 0)
    (PAssign 12 (LocalLvalue 3) (CAtom(EValue(Lit 22))) 0))
  (bit_framed_final b) [fun a=>a=1].
Proof.
  intros [Zero|One]; subst b.
  - eapply PE_if_false.
    + constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
    + eapply PE_assign with (a:=1) (v:=22).
      * constructor; reflexivity.
      * constructor; constructor.
      * econstructor; [left; reflexivity|discriminate|reflexivity].
  - eapply PE_if_true with (v:=1).
    + constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
    + discriminate.
    + eapply PE_assign with (a:=1) (v:=11).
      * constructor; reflexivity.
      * constructor; constructor.
      * econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Lemma bit_program_effect_trace b : b=0 \/ b=1 -> program_effect_run no_pred bit_specs bit_impl (fun _=>0)
  framed_world bit_program (bit_framed_final b) bit_effects.
Proof.
  intro Bit; apply (@PE_seq no_pred bit_specs bit_impl (fun _=>0) framed_world (bit_middle b) (bit_framed_final b)
    _ _ [fun _=>False;fun a=>a=1] [fun a=>a=1]); auto using bit_call_effect,bit_branch_effect.
Qed.
Theorem verified_nondeterministic_call_and_branch_have_frame b : b=0 \/ b=1 -> exists eff,
  program_effect_run no_pred bit_specs bit_impl (fun _=>0) framed_world bit_program (bit_framed_final b) eff /\
  effect_frame eff framed_world (bit_framed_final b).
Proof.
  intro Bit; eapply (@verified_execution_has_frame bit_program no_pred FreshCallExamples.result_nl bit_impl
    (fun _ _=>false) no_solver empty_write_updater empty_call_updater bit_specs 0 caller_state framed_world
    (fun _=>0) 0 [] (fun _=>pass_arm) bit_log (bit_framed_final b)).
  - exact bit_interfaces.
  - exact framed_caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact bit_program_executes_all_symbolic_branches.
  - exact bit_log_valid.
  - eapply effect_run_is_actual; apply bit_program_effect_trace,Bit.
Qed.
Lemma bit_effects_only_touch_return_cell a : touches bit_effects a -> a=1.
Proof.
  intros [p [Member Owned]]; cbn in Member; destruct Member as [<-|[<-|[<-|[]]]]; auto; contradiction.
Qed.
Theorem owned_sentinel_preserved_for_both_returns b : b=0 \/ b=1 ->
  wperm (bit_framed_final b) 2 /\ wmem (bit_framed_final b) 2=Some(0,Some 99).
Proof.
  intro Bit; pose proof (@effect_run_preserves_frame no_pred bit_specs bit_impl (fun _=>0) framed_world
    bit_program (bit_framed_final b) bit_effects (bit_program_effect_trace b Bit)) as Frame.
  destruct (@effects_away bit_effects framed_world (bit_framed_final b) Frame 2 ltac:(right; reflexivity)
    ltac:(intro H; pose proof (bit_effects_only_touch_return_cell 2 H); discriminate)) as [Own Memory].
  split; [exact Own|rewrite <- Memory; reflexivity].
Qed.
Theorem concrete_effects_supply_havoc_frame b : b=0 \/ b=1 ->
  havoc_frame (fun _=>0) [Lit 1] (transfer framed_world (fun _=>False)) (bit_framed_final b).
Proof.
  intro Bit; apply (@residual_effects_give_havoc_frame (fun _=>0) [Lit 1] bit_effects framed_world (bit_framed_final b) (fun _=>False)).
  - eapply effect_run_preserves_frame; apply bit_program_effect_trace,Bit.
  - intros a Own Touched; exists (Lit 1); split; [left; reflexivity|apply bit_effects_only_touch_return_cell,Touched].
Qed.

(* while (1) { skip; } has a prefix with every finite iteration count.
   Its frame theorem cannot rely on successful termination of the loop. *)
Lemma forever_skip_prefix count : loop_effect_prefix no_pred bit_specs bit_impl (fun _=>0)
  (CAtom(EValue(Lit 1))) PSkip count framed_world framed_world [].
Proof.
  induction count as [|k IH]; [constructor|].
  eapply (@LE_step no_pred bit_specs bit_impl (fun _=>0) (CAtom(EValue(Lit 1))) PSkip k
    framed_world framed_world framed_world 1 [] []).
  - constructor; constructor.
  - discriminate.
  - constructor.
  - exact IH.
Qed.
Example nonterminating_loop_prefix_preserves_owned_frame (count : nat) :
  effect_frame [] framed_world framed_world.
Proof. exact (@loop_prefix_preserves_frame no_pred bit_specs bit_impl (fun _=>0)
  (CAtom(EValue(Lit 1))) PSkip count framed_world framed_world [] (forever_skip_prefix count)). Qed.
