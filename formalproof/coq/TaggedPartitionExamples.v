From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume StorageConsume
 TaggedHeapPartition TaggedPredicateUnfold TaggedPredicatePreparation SourceExamples AutomaticPredicateExposureExamples.
Import ListNotations.
Definition alternating_partition_tags :tagged_resources :=
 [(false,Storage(Cell(Lit 2)1(Some(Lit 9))));(true,Predicate 0[Sym 0]);(false,Predicate 0[Lit 3])].
Definition alternating_partition_state :=State(Snapshot true[](map snd alternating_partition_tags)
 [Storage(Cell(Lit 2)1(Some(Lit 9)))][][])[] .
Definition is_private_marker r :=match r with
 |Storage(Cell(Lit 2)1(Some(Lit 9)))=>true|_=>false end.
Definition alternating_partition_check (next:nat) tags out (log:list hybrid_vc) :=
 (forallb is_storage(h(freeze out)) && Nat.eqb(length tags)(length(h(freeze out))) &&
 existsb is_private_marker(partition_side false tags) && negb(existsb is_private_marker(partition_side true tags)) &&
 Nat.eqb(length(hopt(freeze out)))1,log).
Example alternating_partition_shape :map snd alternating_partition_tags=h(freeze alternating_partition_state).
Proof. reflexivity. Qed.
Definition alternating_partition_run :=unfold_tagged_predicates 4 no_solver nested_exposure_table alternating_partition_state
 alternating_partition_tags 17[]alternating_partition_check.
Example alternating_partition_runs :alternating_partition_run=(true,[]).
Proof. reflexivity. Qed.
Theorem alternating_partition_log_valid pred nl :log_valid pred nl(snd alternating_partition_run).
Proof. constructor. Qed.
Example private_unfold_inherits_private_tag :replace_tagged_resource 2 false[Storage(Cell(Sym 20)0(Some(Sym 21)))]alternating_partition_tags=
 [(false,Storage(Cell(Sym 20)0(Some(Sym 21))));(false,Storage(Cell(Lit 2)1(Some(Lit 9))));(true,Predicate 0[Sym 0])].
Proof. reflexivity. Qed.
