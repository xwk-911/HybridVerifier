From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions BoundReadExpressions
 ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations ResourceProduction CheckedArgumentExposure
 TaggedSourceProduction SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples RefiningExplicitExamples.
From HybridQCP Require Import TaggedSourceConsumeExamples TaggedSourceProductionExamples ProductionBounds WellFormedCPS
 PartitionedSourceProgram ProgramExec WriteCPS ReturnCall MixedVerify.
From HybridQCP Require Import TaggedSourceWellFormed PartitionedSourceFunction.
Import ListNotations.
Definition source_wf_attempt :=well_formed_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[]source_consume_data 17 96[]
 (fun next out ll=>(state_boundb next out && Nat.eqb(length(h(freeze out)))2,ll)).
Definition source_wf_log :=Eval cbv in snd source_wf_attempt.
Example source_wf_runs :source_wf_attempt=(true,source_wf_log).
Proof. reflexivity. Qed.
Example source_wf_checks_both_productions :length source_wf_log=2.
Proof. reflexivity. Qed.
Theorem source_wf_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_wf_log.
Proof.
 constructor.
 - intros rho w Model.
   change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
   (State(antecedent(hd(HVC 0(freeze recursive_source_context)(fun _ _=>True))source_wf_log))[])[]
   [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
   apply storage_arguments_exposure; [repeat constructor|repeat constructor; intros resolved E; inversion E; cbn; exact I].
 - constructor; [|constructor]. intros rho w Model.
   change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
   (State(antecedent(nth 1 source_wf_log(HVC 0(freeze recursive_source_context)(fun _ _=>True))))[])[]
   [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
   apply storage_arguments_exposure; [repeat constructor|repeat constructor; intros resolved E; inversion E; cbn; exact I].
Qed.
Definition source_wf_snapshot :=Eval cbv in antecedent(hd(HVC 97(freeze recursive_source_context)(fun _ _=>True))
 (snd(well_formed_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[]source_consume_data 17 96[](fun _ out ll=>(true,HVC 97(freeze out)(fun _ _=>True)::ll))))).
Example source_wf_restarts_resources :length(h source_wf_snapshot)=2 /\length(pi source_wf_snapshot)=4.
Proof. split; reflexivity. Qed.
Definition source_wf_ensure_base :=mixed_ensure_check_base recursive_source_context(State source_wf_snapshot[]).
Example source_wf_ensure_base_restricts_resources :isHybrid(freeze source_wf_ensure_base)=false /\eta(freeze source_wf_ensure_base)=[] /\
 hopt(freeze source_wf_ensure_base)=[] /\h(freeze source_wf_ensure_base)=h(freeze recursive_source_context) /\
 pi(freeze source_wf_ensure_base)=pi source_wf_snapshot.
Proof. repeat split; reflexivity. Qed.
Definition wf_emp :=ReadAtom ReadEmp[].
Definition source_wf_function :=PartitionedSourceFunction source_consume_data wf_emp PSkip.
Definition unused_source_specs :partitioned_specification_table :=fun _=>PartitionedFunctionSpec wf_emp wf_emp(fun _ _ _ _=>false)(fun _=>true)(fun _ _ _=>False).
Definition source_wf_function_attempt :=verify_partitioned_function_raw 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)empty_write_updater empty_call_updater unused_source_specs 0 recursive_source_context source_wf_function 17[].
Example source_wf_function_runs :fst source_wf_function_attempt=true.
Proof. reflexivity. Qed.
Definition source_wf_function_log :=Eval cbv in snd source_wf_function_attempt.
Theorem source_wf_function_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_wf_function_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor.
 - intros rho w Model; exists(fun _=>False); split; [intros x F; contradiction|]; split; [constructor|intros x F; contradiction].
 - constructor.
   + intros rho w Model; exists(fun _=>False); split; [intros x F; contradiction|]; split; [constructor|intros x F; contradiction].
   + constructor.
     * intros rho w Model.
       change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
       (State(antecedent(nth 3 source_wf_function_log(HVC 0(freeze recursive_source_context)(fun _ _=>True))))[])[][]rho w).
       apply storage_arguments_exposure; repeat constructor.
     * constructor.
       -- intros rho w Model; exists(fun _=>False); split; [intros x F; contradiction|]; left; left.
          exists(fun _=>False),(fun _=>False); split; [intros x F; contradiction|]; split; [intro x; tauto|]; split.
          ++ split; [repeat split; constructor|intros x F; contradiction].
          ++ split; [constructor|intros x F; contradiction].
       -- constructor.
          ++ intros rho w Model.
             change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
             (State(antecedent(nth 5 source_wf_function_log(HVC 0(freeze recursive_source_context)(fun _ _=>True))))[])[][]rho w).
             apply storage_arguments_exposure; repeat constructor.
          ++ constructor.
             ** intros rho w Model.
                change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
                (State(antecedent(nth 6 source_wf_function_log(HVC 0(freeze recursive_source_context)(fun _ _=>True))))[])[][]rho w).
                apply storage_arguments_exposure; repeat constructor.
             ** constructor.
                --- intros rho w Model.
                    change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
                    (State(antecedent(nth 7 source_wf_function_log(HVC 0(freeze recursive_source_context)(fun _ _=>True))))[])[]
                    [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
                    apply storage_arguments_exposure; [repeat constructor|repeat constructor; intros resolved E; inversion E; cbn; exact I].
                --- constructor; [|constructor]. intros rho w Model.
                    change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
                    (State(antecedent(nth 8 source_wf_function_log(HVC 0(freeze recursive_source_context)(fun _ _=>True))))[])[]
                    [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
                    apply storage_arguments_exposure; [repeat constructor|repeat constructor; intros resolved E; inversion E; cbn; exact I].
Qed.
From HybridQCP Require Import CertifiedTaggedSourceExamples.
Definition source_wf_valuation x :=if Nat.eq_dec x 17 then 1 else if Nat.eq_dec x 18 then 7 else if Nat.eq_dec x 19 then 1 else 7.
Theorem source_wf_snapshot_inhabited :snapshot_models(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 source_wf_valuation source_wf_snapshot explicit_world.
Proof.
 pose proof(original_context_model(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_wf_valuation)
 as[Heap[Cache[Env[Path NL]]]].
 split.
 - exists(fun a=>a=1 \/a=2); split; [intros a Own; exact Own|].
   exists(fun a=>a=2),(fun a=>a=1); split; [intros a A B; congruence|]; split; [intro a; tauto|]; split.
   + split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
   + exists(fun a=>a=1),(fun _=>False); split; [intros a A F; contradiction|]; split; [intro a; tauto|]; split.
     * split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
     * intros a F; contradiction.
 - split; [exact Cache|]; split; [exact Env|]; split; [vm_compute; repeat constructor|constructor].
Qed.
Definition malformed_source_ensure :=ReadAtom ReadEmp[BValue(QBound 0)].
Definition malformed_source_function :=PartitionedSourceFunction source_consume_data malformed_source_ensure PSkip.
Example source_wf_missing_ensure_binding_rejected :fst(verify_partitioned_function_raw 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)empty_write_updater empty_call_updater unused_source_specs 0 recursive_source_context malformed_source_function 17[])=false.
Proof. reflexivity. Qed.
