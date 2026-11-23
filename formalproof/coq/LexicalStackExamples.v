From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume MemoryFrame DeclarationCPS ScopeExitCPS LexicalStack SourceExamples AssignmentExamples StackExamples FreshCall.
Import ListNotations.
Definition rho_first := assign_symbol(fun _=>0)0 2.
Definition rho_nested := assign_symbol rho_first 1 3.
Definition inner := update_declaration empty_declaration_updater 0 shadowed(DeclarationEvent 2 3 0(Sym 1))
  (declare_symbolic shadowed 3 0 1).
Definition inner_world := allocated_world shadow_world 3 0 3.
Definition first_token := capture_scope 1 outer 0 0.
Definition second_token := capture_scope 2 shadowed 0 1.
Definition events := [second_token;first_token].
Definition tokens := [ScopeToken 3 0(wenv shadow_world);ScopeToken 2 0(wenv outer_world)].
Lemma outer_model : models no_pred read_nl(fun _=>0)outer outer_world.
Proof.
  split.
  - exists(fun a=>a=1); split; [intros a H; exact H|]. exists(fun a=>a=1),(fun _=>False).
    split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Lemma first_model : models no_pred read_nl rho_first shadowed shadow_world.
Proof.
  apply reattach_updated_nl; [|constructor]. eapply declaration_symbolic_sound.
  - exact no_pred_local.
  - apply fresh_preserves_full_snapshot; [intros Member; contradiction|exact outer_model].
  - split; [discriminate|]. split; [reflexivity|intro Eq; discriminate].
  - reflexivity.
Qed.
Lemma inner_model : models no_pred read_nl rho_nested inner inner_world.
Proof.
  apply reattach_updated_nl; [|constructor]. eapply declaration_symbolic_sound.
  - exact no_pred_local.
  - apply fresh_preserves_full_snapshot; [cbn; intuition discriminate|exact first_model].
  - split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
  - reflexivity.
Qed.
Lemma captured_tokens_match : scope_stack_matches rho_nested events tokens.
Proof.
  constructor.
  - split; [reflexivity|]. split; [reflexivity|]. constructor; [reflexivity|constructor].
  - constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. constructor; [reflexivity|constructor].
Qed.
Lemma captured_tokens_bounded : scope_stack_bounded 2 events.
Proof. intros z Member; cbn in Member; destruct Member as[<-|[<-|[<-|[]]]]; lia. Qed.
Definition read_outer : continuation := fun s log=>ceval Executing no_solver s(CAtom(ELocal 3 0))2 log finish_eval.
Lemma read_outer_keeps : preserves_log read_outer.
Proof. intros s log v Member; apply ceval_keeps_log; [apply finish_eval_keeps_log|exact Member]. Qed.
Definition outer_read_vc := HVC 0(freeze outer)(read_access(Lit 1)0).
Lemma outer_read_valid : vc_valid no_pred read_nl outer_read_vc.
Proof.
  intros rho w Model.
  pose proof(@snapshot_resource_holds no_pred read_nl rho(freeze outer)w(Storage(Cell(Lit 1)0(Some(Lit 7))))
    Model(or_introl(or_introl eq_refl)))as R.
  destruct(@storage_holds_cell no_pred rho w(Cell(Lit 1)0(Some(Lit 7)))R)as[Own[N Value]].
  split; [exact Own|]. split; [exact N|exists 7; exact Value].
Qed.
Example actual_lifo_cleanup Q log : leave_stack_cps no_pred no_solver empty_leave_updater 0 inner events log Q=Q outer log.
Proof. reflexivity. Qed.
Definition nested_scopes := declaration_cps empty_declaration_updater 0 1 outer 3 0 0[]
  (fun next first ll=>declaration_cps empty_declaration_updater 0 2 first 3 0 next ll
    (fun _ second ll'=>leave_stack_cps no_pred no_solver empty_leave_updater 0 second
      [capture_scope 2 first 0 next;capture_scope 1 outer 0 0]ll' read_outer)).
Example actual_nested_pipeline : nested_scopes=(true,[outer_read_vc]).
Proof. reflexivity. Qed.
Theorem nested_pipeline_vcs_valid : log_valid no_pred read_nl(snd nested_scopes).
Proof. rewrite actual_nested_pipeline; constructor; [exact outer_read_valid|constructor]. Qed.
Theorem all_actual_nested_cleanups_reach_outer_read :
  (exists after,concrete_leave_stack inner_world tokens after) /\
  forall after,concrete_leave_stack inner_world tokens after ->exists out ll,models no_pred read_nl rho_nested out after /\
    heap_wf(freeze out) /\bounded_state 2 out /\read_outer out ll=(true,[outer_read_vc]) /\log_valid no_pred read_nl ll.
Proof.
  eapply(@all_stack_exits_are_modeled events no_pred read_nl rho_nested no_solver empty_leave_updater 0 inner inner_world tokens
    2[]read_outer[outer_read_vc]).
  - exact no_solver_sound.
  - exact no_pred_local.
  - apply empty_leave_updater_sound.
  - exact empty_leave_updater_scoped.
  - exact inner_model.
  - split; [constructor|discriminate].
  - intros z Member; cbn in Member; destruct Member as[<-|[<-|[<-|[]]]]; lia.
  - exact captured_tokens_bounded.
  - exact captured_tokens_match.
  - exact read_outer_keeps.
  - reflexivity.
  - constructor; [exact outer_read_valid|constructor].
Qed.
Theorem outer_cell_survives_every_cleanup after : concrete_leave_stack inner_world tokens after ->
  wmem after 1=Some(0,Some 7) /\wperm after 1.
Proof.
  intro Actual; destruct(@stack_exit_preserves_outside_memory inner_world tokens after 1 Actual
    ltac:(cbn; intuition discriminate))as[Mem Perm].
  split; [rewrite Mem; reflexivity|apply Perm; left; left; reflexivity].
Qed.

(* Reversing the stack order releases both cells but restores x to the
   already freed first inner cell. The following read must not pass. *)
Definition wrong_events := [first_token;second_token].
Definition wrong_state := with_gamma outer[(3,Sym 0)].
Definition wrong_world := released_world(released_world inner_world 2(wenv outer_world))3(wenv shadow_world).
Definition wrong_vc := HVC 0(freeze wrong_state)(read_access(Sym 0)0).
Example wrong_order_actual_log :
  leave_stack_cps no_pred no_solver empty_leave_updater 0 inner wrong_events[]read_outer=(true,[wrong_vc]).
Proof. reflexivity. Qed.
Lemma wrong_state_has_a_concrete_model : models no_pred read_nl rho_nested wrong_state wrong_world.
Proof.
  split.
  - exists(fun a=>a=1); split.
    + intros a ->; split; [split; [left; left; reflexivity|discriminate]|discriminate].
    + exists(fun a=>a=1),(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
      * intros a F; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Theorem wrong_unwind_order_is_rejected : ~log_valid no_pred read_nl[wrong_vc].
Proof.
  intro Valid; pose proof(Forall_inv Valid rho_nested wrong_world wrong_state_has_a_concrete_model)as[_[_[v Mem]]].
  discriminate.
Qed.
Theorem wrong_order_restores_a_released_address :
  wenv wrong_world 3=Some 2 /\wmem wrong_world 2=None /\~wperm wrong_world 2.
Proof. split; [reflexivity|]. split; [reflexivity|intros[[_ Not] _]; exact(Not eq_refl)]. Qed.
Theorem nested_and_flat_cleanup_are_identical s log Q :
  leave_stack_cps no_pred no_solver empty_leave_updater 0 s events log Q=
  leave_stack_cps no_pred no_solver empty_leave_updater 0 s[second_token]log
    (fun out ll=>leave_stack_cps no_pred no_solver empty_leave_updater 0 out[first_token]ll Q).
Proof. exact(@leave_stack_append[second_token][first_token]no_pred no_solver empty_leave_updater 0 s log Q). Qed.
Theorem every_cleanup_restores_the_original_environment after : concrete_leave_stack inner_world tokens after ->
  wenv after=wenv outer_world.
Proof. intro Actual; exact(stack_final_environment Actual). Qed.
