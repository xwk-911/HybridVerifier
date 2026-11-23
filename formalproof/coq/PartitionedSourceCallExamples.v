From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval ProductionBounds
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations
 ResourceProduction CheckedArgumentExposure PartitionedTaggedSource PartitionedTaggedCall PartitionedTaggedSourceExamples
 PartitionedSourceContractExamples PartitionedSourceReturn PartitionedSourceTemplateCall PartitionedSourceCall
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples TaggedSourceConsumeExamples TaggedSourceInstantiationExamples
 ReturnCall CallBounds TemplateCall WriteCPS MemoryFrame RefiningExplicitExamples.
Import ListNotations.
Definition remember_result :call_updater :=fun _ _ event _=>[NLAtom 0[call_result event]].
Lemma remember_result_sound pred step :call_updater_sound pred recursive_source_nl step remember_result.
Proof. intros code before event after rho w middle written Model Step Write Out; constructor; [exact I|constructor]. Qed.
Lemma remember_result_scoped :call_updater_scoped remember_result.
Proof. intros code before event after n Bb Ba Args Dest Result; cbn; rewrite !app_nil_r; exact Result. Qed.
Definition source_call_state :=State(Snapshot true[]
 [Storage(Cell(Lit 1)0(Some(Lit 7)));Storage(Cell(Lit 2)1(Some(Lit 9)))][][(0,Lit 2)][])[] .
Definition source_call_attempt :=exec_partitioned_source_call 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)remember_result 0 94 source_call_state 0[CAtom(EValue(Lit 1))]0 1 parameter_data returned_cell
 (fun _ _ _=>select_private)17[]
 (fun next out ll=>(state_boundb next out && Nat.eqb(length(eta(freeze out)))1,ll)).
Definition source_call_log :=Eval cbv in snd source_call_attempt.
Example source_call_runs :source_call_attempt=(true,source_call_log).
Proof. reflexivity. Qed.
From HybridQCP Require Import StorageConsume Consolidate MixedMatching SourceExposureCoverage ExposedSourceFootprint.
Lemma call_destination_check loc snap :In(Storage(Cell(Lit 2)1(Some(Lit 9))))(h snap) ->
 vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (HVC loc snap(cell_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)(Cell(Lit 2)1 None))).
Proof.
 intros Member rho w Model.
 destruct(@snapshot_resource_holds(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl rho snap w
 (Storage(Cell(Lit 2)1(Some(Lit 9))))Model(or_introl Member))as[p[Sub Cell]].
 exists p; split; [exact Sub|eapply initialized_implies_permission; exact Cell].
Qed.
Lemma source_call_certificate :vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 (partitioned_source_certificate(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 no_solver select_private source_call_state[Lit 1]parameter_data 18 94).
Proof.
 intros rho w Model.
 destruct(proj1 Model)as[total[Sub[logical[private[D[J[Cell Private]]]]]]].
 assert(subperm logical(wperm w))as SubLogical by(intros x Own; apply Sub,J; left; exact Own).
 assert(subperm private(wperm w))as SubPrivate by(intros x Own; apply Sub,J; right; exact Own).
 assert(read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho[1]w parameter_data logical)as Source.
 { exists[1;7]; split; [repeat constructor|exact Cell]. }
 destruct(@source_exposed_compilation(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho no_solver(selected_private_context select_private source_call_state)w[Lit 1]parameter_data 18 logical private no_solver_sound
 (selected_private_context_model select_private Model)
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
 ltac:(repeat constructor)
 ltac:(apply storage_source_exposure_coverage; [repeat constructor|]; repeat constructor; intros resolved E; inversion E; cbn; exact I)
 Source Private SubPrivate SubLogical D)as[owned[Formula Included]].
 exists owned; auto.
Qed.
Theorem source_call_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_call_log.
Proof.
 constructor; [apply call_destination_check; cbn; auto|].
 constructor; [apply call_destination_check; cbn; auto|].
 constructor.
 - intros rho w Model.
   change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
   (State(antecedent(nth 2 source_call_log(HVC 0(freeze source_call_state)(fun _ _=>True))))[])[]
   [BValue(QFree(Lit 1));BValue(QFree(Lit 8))]rho w).
   apply storage_arguments_exposure; [repeat constructor|repeat constructor; intros resolved E; inversion E; cbn; exact I].
 - constructor; [intros rho w Model; constructor|].
   constructor; [intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other]; exists pc; split; [intros x Own; apply Sub,J; left; exact Own|exact Cell]|].
   constructor.
   + intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other].
     exists pc; split; [intros x Own; apply Sub,J; left; exact Own|].
     exists pc,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
     split; [exact Cell|]; split; [constructor|intros x F; contradiction].
   + constructor.
     * intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other].
       exists pc; split; [intros x Own; apply Sub,J; left; exact Own|].
       exists pc,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
       split; [exact Cell|]; split; [constructor|intros x F; contradiction].
     * constructor.
       -- intros rho w Model.
          change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
          (add_resources(selected_private_context select_private source_call_state)[Storage(Cell(Sym 18)0(Some(Sym 19)))])[]
          [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
          apply storage_arguments_exposure; [repeat constructor|repeat constructor; intros resolved E; inversion E; cbn; exact I].
       -- constructor; [exact source_call_certificate|constructor].
Qed.
Definition source_call_output :=Eval cbv in antecedent(hd(HVC 95(freeze source_call_state)(fun _ _=>True))
 (snd(exec_partitioned_source_call 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)remember_result 0 94 source_call_state 0[CAtom(EValue(Lit 1))]0 1 parameter_data returned_cell
 (fun _ _ _=>select_private)17[](fun _ out ll=>(true,HVC 95(freeze out)(fun _ _=>True)::ll))))).
Example source_call_actual_write_and_update :
 h source_call_output=[Storage(Cell(Lit 2)1(Some(Sym 17)))] /\eta source_call_output=[NLAtom 0[Sym 17]].
Proof. split; reflexivity. Qed.
Definition source_call_world :=World(wmem explicit_world)(wperm explicit_world)(fun x=>if Nat.eq_dec x 0 then Some 2 else None).
Definition source_call_middle :=World(wmem returned_world)(wperm explicit_world)(wenv source_call_world).
Lemma source_call_initial_model pred nl rho :models pred nl rho source_call_state source_call_world.
Proof.
 pose proof(caller_cells_model pred nl rho)as[Heap[Cache[Env[Path NL]]]].
 split; [exact Heap|]; split; [exact Cache|]; split; [constructor; [reflexivity|constructor]|]; split; constructor.
Qed.
Example source_call_concrete_write :concrete_write source_call_middle 2 1 11(written_world source_call_middle 2 1 11).
Proof. econstructor; [right; reflexivity|discriminate|reflexivity]. Qed.
Example source_call_missing_destination :exec_partitioned_source_call 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)remember_result 0 94 caller_cells 0[CAtom(EValue(Lit 1))]0 1 parameter_data returned_cell
 (fun _ _ _=>select_private)17[](fun _ _ ll=>(true,ll))=(false,[]).
Proof. reflexivity. Qed.
Definition source_call_valuation x :=if Nat.eq_dec x 17 then 11 else if Nat.eq_dec x 18 then 1 else if Nat.eq_dec x 19 then 1 else 8.
Theorem source_call_output_model :snapshot_models
 (recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_call_valuation source_call_output
 (written_world source_call_middle 2 1 11).
Proof.
 split.
 - exists(fun a=>a=2); split; [intros a Own; right; exact Own|].
   exists(fun a=>a=2),(fun _=>False); split; [intros a Own F; contradiction|]; split; [intro a; tauto|].
   split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
 - split; [constructor|]; split; [constructor; [reflexivity|constructor]|]; split.
   + vm_compute; repeat constructor; discriminate.
   + constructor; [exact I|constructor].
Qed.
