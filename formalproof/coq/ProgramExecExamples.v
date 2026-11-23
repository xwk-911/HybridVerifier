From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ResourceProduction ProductionBinders
  MemoryFrame WriteCPS WriteBounds AssignmentCPS ReturnCall CallBounds CallArguments TemplateCall SourceCall ProgramExec
  SourceExamples CallBoundaryExamples SourceCallExamples.
Import ListNotations.
Definition returns_bit vs := match vs with [v] => v=0 \/ v=1 | _ => False end.
Definition bit_post := QAtom (QRelation returns_bit [QBound 0]).
Definition bit_impl : function_semantics := fun _ _ w v middle => (v=0 \/ v=1) /\ middle=w.
Definition bit_specs : specification_table := fun _ => FunctionSpec QEmp bit_post choose_atom.
Lemma bit_contract fn : declared_contract no_pred bit_impl fn QEmp bit_post.
Proof.
  intros rho values w pc Sub Pre; split.
  - exists 0,w; split; [left; reflexivity|reflexivity].
  - intros v middle [Bit ->]; exists (fun _ => False); split.
    + constructor; [intros a H; reflexivity|intros a H; exact (proj1 H)|reflexivity].
    + split; [split; [exact Bit|intros a H; contradiction]|].
      split; [intros a H; contradiction|intros a H; contradiction].
Qed.
Lemma bit_interfaces : program_interfaces no_pred FreshCallExamples.result_nl (fun _ _ => false) no_solver
  empty_write_updater empty_call_updater bit_specs bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - exact bit_contract.
  - intro fn; exact choose_atom_scoped.
Qed.
Definition bit_program := PSeq (PCall 10 0 [] 3 0)
  (PIf (CAtom (ELocal 3 0))
    (PAssign 11 (LocalLvalue 3) (CAtom (EValue (Lit 11))) 0)
    (PAssign 12 (LocalLvalue 3) (CAtom (EValue (Lit 22))) 0)).
Definition bit_fact := sprop_relation returns_bit [Sym 0].
Definition bit_before_return := Snapshot true [] [Storage (Cell (Lit 1) 0 (Some (Lit 7)))] [] [(3,Lit 1)] [bit_fact].
Definition bit_after_return := State (Snapshot true [] [Storage (Cell (Lit 1) 0 (Some (Sym 0)))] [] [(3,Lit 1)] [bit_fact]) [].
Definition bit_after_read := add_optimistic bit_after_return (Lit 1) 0 (Sym 1).
Definition bit_true := assume bit_after_read (truthy (Sym 1)).
Definition bit_false := assume bit_after_read (sprop_not (truthy (Sym 1))).
Definition bit_pre_vc := HVC 0 (freeze caller_state) (fun _ w => holds_in emp w).
Definition bit_return_vc := HVC 0 bit_before_return (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition bit_read_vc := HVC 0 (freeze bit_after_return) (read_access (Lit 1) 0).
Definition bit_true_vc := HVC 0 (freeze bit_true) (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition bit_false_vc := HVC 0 (freeze bit_false) (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition bit_log := [bit_false_vc;bit_false_vc;bit_true_vc;bit_true_vc;bit_read_vc;bit_return_vc;bit_return_vc;bit_pre_vc;bit_pre_vc].
Example bit_program_executes_all_symbolic_branches :
  exec_program no_pred (fun _ _ => false) no_solver empty_write_updater empty_call_updater bit_specs 0 caller_state
    bit_program 0 [] (fun _ => pass_arm) = (true,bit_log).
Proof. reflexivity. Qed.
Lemma storage_vc_from_chunk snapshot a T v : In (Storage (Cell a T (Some v))) (h snapshot) ->
  vc_valid no_pred FreshCallExamples.result_nl (HVC 0 snapshot (StorageConsume.cell_goal no_pred (Cell a T None))).
Proof.
  intros Member rho w Model.
  destruct (@snapshot_resource_holds no_pred FreshCallExamples.result_nl rho snapshot w
    (Storage (Cell a T (Some v)))) as [p [Sub H]]; [exact Model|left; exact Member|].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission (denote rho a) T (denote rho v) (wmem w) p H).
Qed.
Lemma bit_log_valid : log_valid no_pred FreshCallExamples.result_nl bit_log.
Proof.
  apply Forall_forall; intros vc Hin; cbn in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]].
  - apply (@storage_vc_from_chunk (freeze bit_false) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - apply (@storage_vc_from_chunk (freeze bit_false) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - apply (@storage_vc_from_chunk (freeze bit_true) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - apply (@storage_vc_from_chunk (freeze bit_true) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - intros rho w Model.
    pose proof (@snapshot_resource_holds no_pred FreshCallExamples.result_nl rho (freeze bit_after_return) w
      (Storage (Cell (Lit 1) 0 (Some (Sym 0)))) Model ltac:(left; left; reflexivity)) as H.
    pose proof (@storage_holds_cell no_pred rho w (Cell (Lit 1) 0 (Some (Sym 0))) H) as [Own [Nonzero Value]].
    split; [exact Own|]. split; [exact Nonzero|]. exists (rho 0); exact Value.
  - apply (@storage_vc_from_chunk bit_before_return (Lit 1) 0 (Lit 7)); left; reflexivity.
  - apply (@storage_vc_from_chunk bit_before_return (Lit 1) 0 (Lit 7)); left; reflexivity.
  - intros rho w Model; exists (fun _ => False); split; intros a H; contradiction.
  - intros rho w Model; exists (fun _ => False); split; intros a H; contradiction.
Qed.
Theorem bit_program_sound : program_result no_pred FreshCallExamples.result_nl bit_impl (fun _ => 0)
  caller_world 0 bit_program (fun _ => pass_arm).
Proof.
  eapply (@exec_program_sound bit_program no_pred FreshCallExamples.result_nl bit_impl (fun _ _ => false) no_solver
    empty_write_updater empty_call_updater bit_specs 0 caller_state caller_world (fun _ => 0) 0 []
    (fun _ => pass_arm) bit_log).
  - exact bit_interfaces.
  - exact caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact bit_program_executes_all_symbolic_branches.
  - exact bit_log_valid.
Qed.
Definition bit_zero_world := written_world caller_world 1 0 0.
Definition bit_one_world := written_world caller_world 1 0 1.
Definition bit_zero_final := written_world bit_zero_world 1 0 22.
Definition bit_one_final := written_world bit_one_world 1 0 11.
Lemma bit_zero_trace : program_runs bit_impl (fun _ => 0) caller_world bit_program bit_zero_final.
Proof.
  eapply PR_seq with (w1:=bit_zero_world).
  - eapply PR_call with (values:=[]) (address:=1) (result:=0) (middle:=caller_world).
    + constructor.
    + reflexivity.
    + split; [left; reflexivity|reflexivity].
    + econstructor; [reflexivity|discriminate|reflexivity].
  - eapply PR_if_false.
    + constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
    + apply PR_assign; exists 1,22; split; [constructor; reflexivity|].
      split; [constructor; constructor|econstructor; [reflexivity|discriminate|reflexivity]].
Qed.
Lemma bit_one_trace : program_runs bit_impl (fun _ => 0) caller_world bit_program bit_one_final.
Proof.
  eapply PR_seq with (w1:=bit_one_world).
  - eapply PR_call with (values:=[]) (address:=1) (result:=1) (middle:=caller_world).
    + constructor.
    + reflexivity.
    + split; [right; reflexivity|reflexivity].
    + econstructor; [reflexivity|discriminate|reflexivity].
  - eapply PR_if_true with (v:=1).
    + constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
    + discriminate.
    + apply PR_assign; exists 1,11; split; [constructor; reflexivity|].
      split; [constructor; constructor|econstructor; [reflexivity|discriminate|reflexivity]].
Qed.
Theorem both_nondeterministic_results_are_covered :
  program_post no_pred FreshCallExamples.result_nl (fun _ => 0) 0 bit_zero_final (fun _ => pass_arm) /\
  program_post no_pred FreshCallExamples.result_nl (fun _ => 0) 0 bit_one_final (fun _ => pass_arm).
Proof. split; apply (proj2 bit_program_sound); auto using bit_zero_trace,bit_one_trace. Qed.
Example concrete_results_are_distinct :
  wmem bit_zero_final 1=Some(0,Some 22) /\ wmem bit_one_final 1=Some(0,Some 11).
Proof. split; reflexivity. Qed.

Definition bit_bad_program := PSeq (PCall 10 0 [] 3 0)
  (PIf (CAtom (ELocal 3 0))
    (PAssign 11 (DerefLvalue (CAtom (EValue (Lit 0)))) (CAtom (EValue (Lit 11))) 0)
    (PAssign 12 (LocalLvalue 3) (CAtom (EValue (Lit 22))) 0)).
Definition bit_bad_vc := HVC 0 (freeze bit_true) (StorageConsume.cell_goal no_pred (Cell (Lit 0) 0 None)).
Definition bit_bad_log := [bit_false_vc;bit_false_vc;bit_bad_vc;bit_bad_vc;bit_read_vc;bit_return_vc;bit_return_vc;bit_pre_vc;bit_pre_vc].
Example unsafe_nondeterministic_branch_generates_obligations :
  exec_program no_pred (fun _ _ => false) no_solver empty_write_updater empty_call_updater bit_specs 0 caller_state
    bit_bad_program 0 [] (fun _ => pass_arm) = (true,bit_bad_log).
Proof. reflexivity. Qed.
Lemma reachable_true_branch_model : snapshot_models no_pred FreshCallExamples.result_nl (fun _ => 1)
  (freeze bit_true) bit_one_world.
Proof.
  split.
  - exists one_permission; split; [intros a H; exact H|].
    exists one_permission,(fun _ => False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a H; contradiction.
  - split.
    + constructor; [|constructor]. exists one_permission; split; [intros a H; exact H|].
      split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + split; [constructor; [reflexivity|constructor]|]. split; [|constructor].
      constructor; [discriminate|]. constructor; [discriminate|]. constructor; [right; reflexivity|constructor].
Qed.
Theorem one_safe_result_does_not_validate_the_call : ~log_valid no_pred FreshCallExamples.result_nl bit_bad_log.
Proof.
  intro Valid; apply Forall_forall with (x:=bit_bad_vc) in Valid; [|cbn; auto].
  destruct (Valid (fun _ => 1) bit_one_world reachable_true_branch_model) as [pc [Sub [Nonzero Rest]]].
  apply Nonzero; reflexivity.
Qed.
