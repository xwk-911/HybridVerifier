From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridWellFormed DeclarationCPS ScopeExitCPS ScopedSoundness StructuredProgram StructuredComposition FunctionVerify
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples ScopedExamples NestedLoopExamples.
Import ListNotations.
Definition pointer_parameter := Storage(Cell(Lit 1)0(Some(Lit 2))).
Definition parameter_base := State(Snapshot false[][pointer_parameter][][(3,Lit 1)][])[].
Definition object_contract value := WithNL(NLAtom 0[Lit 2])(QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit value))))).
(* The object address is already resolved here; the ambient parameter slot
   remains a separate ordinary resource. This probes the nonempty sigma0.h
   boundary, not the pending source implicit-read elaboration. *)
Definition set_object := SourceFunction(object_contract 7)(object_contract 42)
  (SProgram(PAssign 10(DerefLvalue(CAtom(EValue(Lit 2))))(CAtom(EValue(Lit 42)))0))(fun _=>false)choose_atom.
Definition object_attempt := verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 empty_loop_config
  parameter_base set_object 0[].
Definition object_log := Eval cbv in snd object_attempt.
Lemma object_actual_checks : object_attempt=(true,object_log).
Proof. vm_compute; reflexivity. Qed.
Lemma object_log_length : length object_log=6.
Proof. reflexivity. Qed.
Lemma constant_formula_valid s a v : In(Storage(Cell(Lit a)0(Some(Lit v))))(h s) ->
  vc_valid no_pred parameter_nl(HVC 0 s(hybrid_goal no_pred parameter_nl
    (WithNL(NLAtom 0[Lit a])(QAtom(QData(QFree(Lit a))0(Some(QFree(Lit v)))))))).
Proof.
  intros Member rho w Model.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit a)0(Some(Lit v))))Model(or_introl Member))as Cell.
  destruct Cell as[p[Sub Stored]]; exists p; split; [exact Sub|]. split; [|exact Stored].
  exact(@first_cell_read rho s w(Lit a)0(Lit v)Model Member).
Qed.
Ltac fixed_formula := lazymatch goal with
  |- vc_valid _ _ (HVC _ ?s _) =>let hs:=eval cbv in(h s)in
    lazymatch hs with Storage(Cell(Lit ?a)0(Some(Lit ?v)))::_ =>
      first[exact(constant_formula_valid s a v(or_introl eq_refl))|
        intros rho w M; exact(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit a)0(Some(Lit v))))M(or_introl(or_introl eq_refl)))]end end.
Lemma object_log_valid : log_valid no_pred parameter_nl object_log.
Proof.
  repeat(constructor; [first[solve[ordinary_vc]|solve[fixed_formula]]|]); constructor.
Qed.

Definition parameter_memory a := if Nat.eq_dec a 1 then Some(0,Some 2)else if Nat.eq_dec a 2 then Some(0,Some 7)else None.
Definition parameter_world := World parameter_memory(fun a=>a=1 \/a=2)(fun x=>if Nat.eq_dec x 3 then Some 1 else None).
Lemma parameter_base_heap : heap_meaning no_pred(fun _=>0)(h(freeze parameter_base))(wmem parameter_world)(fun a=>a=1).
Proof.
  exists(fun a=>a=1),(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a F; contradiction.
Qed.
Lemma parameter_base_model : models no_pred parameter_nl(fun _=>0)parameter_base parameter_world.
Proof.
  split; [exists(fun a=>a=1); split; [intros a Eq; left; exact Eq|exact parameter_base_heap]|].
  split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Lemma parameter_precondition : hybrid_meaning no_pred parameter_nl(fun _=>0)parameter_world(source_require set_object)(fun a=>a=2).
Proof.
  split.
  - split; [right; reflexivity|]. split; [discriminate|exists 7; reflexivity].
  - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Lemma parameter_world_finite : finite_world parameter_world.
Proof.
  exists 3; intros a Bound; split.
  - change(parameter_memory a=None); unfold parameter_memory; destruct(Nat.eq_dec a 1); [lia|]; destruct(Nat.eq_dec a 2); [lia|reflexivity].
  - intros[Eq|Eq]; lia.
Qed.
Local Opaque verify_function_raw exec_structured.
Theorem object_function_meets_its_contract : source_function_correct no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl
  (fun _=>0)parameter_world set_object.
Proof.
  eapply(@verify_function_raw_sound no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 empty_loop_config parameter_base set_object 0[]object_log
    parameter_world(fun a=>a=1)(fun a=>a=2)).
  - exact checked_interfaces.
  - exact I.
  - exact parameter_base_model.
  - split; [constructor|reflexivity].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact parameter_world_finite.
  - exact parameter_base_heap.
  - intros a Eq; left; exact Eq.
  - exact parameter_precondition.
  - intros a Eq; right; exact Eq.
  - intros a E2 E1; congruence.
  - exact object_actual_checks.
  - exact object_log_valid.
Qed.

Local Transparent verify_function_raw exec_structured.
Definition wrong_post := SourceFunction(source_require set_object)(object_contract 43)(source_body set_object)(source_post_keep set_object)(source_post_plan set_object).
Definition wrong_attempt := verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 empty_loop_config
  parameter_base wrong_post 0[].
Definition wrong_log := Eval cbv in snd wrong_attempt.
Lemma wrong_post_reaches_the_check : wrong_attempt=(true,wrong_log).
Proof. vm_compute; reflexivity. Qed.
Definition object_after := written_world parameter_world 2 0 42.
Lemma wrong_snapshot_has_a_concrete_model : models no_pred parameter_nl(fun _=>0)(State(antecedent(hd(HVC 0(freeze parameter_base)(fun _ _=>False))wrong_log))[])object_after.
Proof.
  split.
  - exists(fun a=>a=2); split; [intros a Eq; right; exact Eq|].
    exists(fun a=>a=2),(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split.
    + repeat constructor; discriminate.
    + constructor.
Qed.
Lemma wrong_ensure_is_not_valid : ~log_valid no_pred parameter_nl wrong_log.
Proof.
  intro Valid; pose proof(Forall_inv Valid)as First.
  destruct(First(fun _=>0)object_after wrong_snapshot_has_a_concrete_model)as[p[Sub[N[Value Foot]]]]; discriminate.
Qed.
Theorem reliable_checker_rejects_wrong_ensure checker : checker_sound no_pred parameter_nl checker ->
  verify_function no_pred parameter_nl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 empty_loop_config
    parameter_base wrong_post 0 checker=false.
Proof.
  intro Sound; unfold verify_function; change(fst wrong_attempt &&forallb checker(snd wrong_attempt)=false).
  rewrite wrong_post_reaches_the_check; cbn[fst snd andb].
  destruct(forallb checker wrong_log)eqn:Accepted; [|reflexivity].
  exfalso; apply wrong_ensure_is_not_valid; eapply accepted_log_valid; eassumption.
Qed.

Local Transparent verify_function_raw exec_structured.
Definition no_op_wrong_post := SourceFunction(object_contract 7)(object_contract 43)(SProgram PSkip)(fun _=>false)choose_atom.
Definition noop_attempt := verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 empty_loop_config
  parameter_base no_op_wrong_post 0[].
Definition noop_log := Eval cbv in snd noop_attempt.
Lemma noop_actual_log : noop_attempt=(true,noop_log).
Proof. vm_compute; reflexivity. Qed.
Lemma ensure_check_does_not_change_the_body_entry :
  h(antecedent(hd(HVC 0(freeze parameter_base)(fun _ _=>False))noop_log))=
    [Storage(Cell(Lit 2)0(Some(Lit 7)));pointer_parameter].
Proof. reflexivity. Qed.
Lemma noop_snapshot_has_a_concrete_model : models no_pred parameter_nl(fun _=>0)
  (State(antecedent(hd(HVC 0(freeze parameter_base)(fun _ _=>False))noop_log))[])parameter_world.
Proof.
  split.
  - exists(wperm parameter_world); split; [intros a Own; exact Own|].
    exists(fun a=>a=2),(fun a=>a=1); split; [intros a H2 H1; congruence|]. split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + exact parameter_base_heap.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split.
    + repeat constructor; discriminate.
    + constructor; [|constructor]. split; [right; reflexivity|]. split; [discriminate|exists 7; reflexivity].
Qed.
Theorem ensure_wellformedness_cannot_prove_a_wrong_post : ~log_valid no_pred parameter_nl noop_log.
Proof.
  intro Valid; pose proof(Forall_inv Valid)as First.
  destruct(First(fun _=>0)parameter_world noop_snapshot_has_a_concrete_model)as[p[Sub[N[Value Foot]]]]; discriminate.
Qed.
