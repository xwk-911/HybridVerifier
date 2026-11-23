From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceCases ReadCaseArguments
 ReadResourceSeeds ReadSeedParameters Expand ControlExpansion AliasLoad RefiningLoad
 FreshSymbolRelocation ReadCaseRelocation ReadSeedRelocation ResourceRelocationMeaning ReadLoadCandidateRelocation.
Import ListNotations.
Definition relocation_seed_case := ReadSourceCase
 (ReadJoin (ReadLeaf (ReadData 0) [BValue(QFree(Sym 0));BValue(QFree(Lit 7))])
   (ReadLeaf (ReadUndef 0) [BValue(QFree(Sym 1))]))
 [ReadNLCondition 0 [BValue(QFree(Sym 0))];ReadGuardCondition (BValue(QFree(Sym 1))) true].
Definition relocation_seed_resources := [Storage(Cell(Sym 2)0(Some(Sym 3)));Storage(Cell(Sym 4)0 None)].
Example relocation_seed_original :prepare_read_seed relocation_seed_case 2=Some relocation_seed_resources.
Proof. reflexivity. Qed.
Example relocation_seed_shifted :
 prepare_read_seed (relocate_case 2 8 relocation_seed_case) 10=
 Some[Storage(Cell(Sym 10)0(Some(Sym 11)));Storage(Cell(Sym 12)0 None)].
Proof. reflexivity. Qed.
Example relocation_seed_reserves_condition_arguments :
 read_seed_parameters relocation_seed_case 2=[Sym 2;Sym 3;Sym 4;Sym 5;Sym 6] /\
 read_seed_next (relocate_case 2 8 relocation_seed_case) 10=15.
Proof. split; reflexivity. Qed.
Example relocation_seed_keeps_predicates :
 read_atom_seed (ReadPredicate 3) (map (relocate_value 2 8) [Sym 1;Sym 2])=
 Some[Predicate 3 [Sym 1;Sym 10]].
Proof. reflexivity. Qed.
Theorem relocation_seed_exact_footprint pred rho m p :
 heap_meaning pred (relocation_valuation 2 8 rho)
 [Storage(Cell(Sym 10)0(Some(Sym 11)));Storage(Cell(Sym 12)0 None)] m p <->
 heap_meaning pred rho relocation_seed_resources m p.
Proof. exact (relocated_heap_same_footprint relocation_seed_resources 2 8 pred rho m p). Qed.
Definition relocation_candidate_heap :=
 [Storage(Cell(Sym 0)0(Some(Lit 7)));Predicate 3[Sym 1];Storage(Cell(Sym 2)0 None);Storage(Cell(Sym 3)1 None)].
Example relocation_unknown_candidate_preserves_other_resources :
 unknown_load_candidates (map (relocate_resource 2 8) relocation_candidate_heap) 0 (Sym 12)=
 [(Sym 10,[Storage(Cell(Sym 0)0(Some(Lit 7)));Predicate 3[Sym 1];
   Storage(Cell(Sym 10)0(Some(Sym 12)));Storage(Cell(Sym 11)1 None)])].
Proof. reflexivity. Qed.
Example relocation_alias_candidate_preserves_guard :
 alias_candidates (map (relocate_resource 2 8) relocation_candidate_heap) (Sym 10) 0 12=
 [PathExpansion (Expansion (Lit 7) 12 []) [alias_guard (Sym 10) (Sym 0)]].
Proof. reflexivity. Qed.
Example relocation_missing_seed_argument_rejected :
 read_atom_seed (ReadData 0) [Sym 2]=None /\
 read_atom_seed (ReadData 0) (map (relocate_value 2 8) [Sym 2])=None.
Proof. split; reflexivity. Qed.
