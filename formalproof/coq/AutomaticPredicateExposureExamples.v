From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 ReadAddressExposure CheckedAddressExposure IndexedSymbolicUnfold AutomaticPredicateExposure
 SourceExamples RefiningLoadExamples RefiningExplicitExamples RefiningPredicateExamples ExposedFootprintExamples
 SupportedDeclarationExamples CheckedExposureExamples.
Import ListNotations.
Example first_predicate_skips_storage :first_predicate_index(h(freeze unfolding_cached_state))=Some 1.
Proof. reflexivity. Qed.
Definition nested_exposure_table id :=ReadPredicateDeclaration id 1
 (if Nat.eqb id 0 then ReadAtom(ReadPredicate 1)[BValue(QBound 0)]else owned_nl_body).
Definition nested_exposure_run :=expose_predicates 2 no_solver nested_exposure_table unfolding_cached_state 17[Sym 0]73[]
 (fun _ out ll=>(Nat.eqb(length(hopt(freeze out)))1,ll)).
Example nested_exposure_runs :fst nested_exposure_run=true.
Proof. reflexivity. Qed.
Example zero_budget_still_checks :expose_predicates 0 no_solver owned_nl_table opaque_only_state 0[Lit 1]72[](fun _ _ ll=>(true,ll))=
 (true,hidden_exposure_log).
Proof. reflexivity. Qed.
Theorem zero_budget_hidden_log_invalid :~log_valid opaque_pred nine_nl
 (snd(expose_predicates 0 no_solver owned_nl_table opaque_only_state 0[Lit 1]72[](fun _ _ ll=>(true,ll)))).
Proof. exact hidden_exposure_log_invalid. Qed.
Definition storage_exposure_state :=State(Snapshot true[][Storage(Cell(Sym 0)1(Some(Lit 9)))][][][])[] .
Definition storage_exposure_log :=[HVC 74(freeze storage_exposure_state)(storage_exposure_goal storage_exposure_state[Sym 0])].
Example no_predicate_stops_before_budget :expose_predicates 100 no_solver owned_nl_table storage_exposure_state 1[Sym 0]74[]
 (fun _ _ ll=>(true,ll))=(true,storage_exposure_log).
Proof. reflexivity. Qed.
Theorem no_predicate_exposure_log_valid pred nl :log_valid pred nl storage_exposure_log.
Proof.
 constructor; [|constructor]; intros rho w Model; constructor; [|constructor].
 exists(Sym 0),1,(Some(Lit 9)); split; [left; reflexivity|reflexivity].
Qed.
Theorem nested_exposure_log_valid pred nl :log_valid pred nl(snd nested_exposure_run).
Proof.
 unfold log_valid,nested_exposure_run.
 cbv -[vc_valid storage_exposure_goal].
 repeat apply Forall_cons; try apply Forall_nil.
 all: intros rho w Model; destruct Model as[Heap[Cache[Env[Path NL]]]].
 all: cbn in Path; repeat rewrite Forall_cons_iff in Path.
 all: repeat match goal with H:_ /\ _ |- _=>destruct H end; try contradiction.
 all: clear Heap Cache Env NL.
 all: cbn in *; repeat match goal with H:_ /\ _ |- _=>destruct H end; try contradiction.
 all: unfold storage_exposure_goal,trace_addresses_visible; cbn.
 constructor; [|constructor].
 exists(Sym 20),0,(Some(Sym 19)); split; [left; reflexivity|cbn; congruence].
Qed.
