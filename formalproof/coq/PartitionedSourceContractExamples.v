From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions BoundReadExpressions
 ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations ResourceProduction CheckedArgumentExposure
 PartitionedTaggedSource PartitionedTaggedCall PartitionedTaggedSourceExamples PartitionedSourceContractCall
 TaggedSourceConsumeExamples SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples
 RefiningExplicitExamples HybridCallBoundary ProductionBounds.
Import ListNotations.
Definition returned_cell :=ReadAtom(ReadData 0)[BValue(QFree(Lit 1));BValue(QFree(Lit 8))].
Definition source_contract_attempt :=partitioned_source_contract_call 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)select_private caller_cells[]source_consume_data[]returned_cell 17 88[]
 (fun next out ll=>(state_boundb next out && Nat.leb 17 next && Nat.eqb(length(h(freeze out)))2,ll)).
Definition source_contract_log :=Eval cbv in snd source_contract_attempt.
Example source_contract_runs :source_contract_attempt=(true,source_contract_log).
Proof. reflexivity. Qed.
Example source_contract_log_tail :tl source_contract_log=partitioned_data_log.
Proof. reflexivity. Qed.
Theorem source_contract_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_contract_log.
Proof.
 constructor; [intros rho w Model|exact partitioned_data_log_valid].
 change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
 (State(antecedent(hd(HVC 0(freeze caller_cells)(fun _ _=>True))source_contract_log))[])[]
 [BValue(QFree(Lit 1));BValue(QFree(Lit 8))]rho w).
 apply storage_arguments_exposure.
 - repeat constructor.
 - repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Definition returned_world :=World(fun a=>if Nat.eq_dec a 1 then Some(0,Some 8)else wmem explicit_world a)
 (wperm explicit_world)(wenv explicit_world).
Lemma selected_private_address pred rho private :
 heap_meaning pred rho(h(freeze(selected_private_context select_private caller_cells)))(wmem explicit_world)private ->
 forall a,private a ->a=2.
Proof.
 intros[pc[rest[D[J[Cell Empty]]]]]a Own; apply J in Own as[Own|Own];
 [apply(proj2(proj2 Cell)),Own|exfalso; exact(Empty a Own)].
Qed.
Theorem concrete_source_contract rho logical private :
 read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl rho[]explicit_world source_consume_data logical ->
 heap_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)rho
 (h(freeze(selected_private_context select_private caller_cells)))(wmem explicit_world)private ->disjoint logical private ->
 protected_call_effect explicit_world private returned_world /\exists returned,
 read_source_meaning(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl rho[]returned_world returned_cell returned /\
 subperm returned(wperm returned_world) /\disjoint returned private.
Proof.
 intros Source Private Apart; pose proof(@selected_private_address _ _ _ Private)as Address.
 split.
 - constructor.
   + intros a Own; rewrite(Address a Own); reflexivity.
   + intros a Own; right; apply Address,Own.
   + reflexivity.
 - exists(fun a=>a=1); split.
   + exists[1;8]; split; [repeat constructor|]. split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
   + split; [intros a Own; left; exact Own|intros a One Own; pose proof(Address a Own); congruence].
Qed.
Example source_contract_changes_returned_cell :wmem explicit_world 1=Some(0,Some 7) /\wmem returned_world 1=Some(0,Some 8).
Proof. split; reflexivity. Qed.
