From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 ReadAddressExposure CheckedAddressExposure IndexedSymbolicUnfold SourceExamples RefiningLoadExamples
 RefiningExplicitExamples RefiningPredicateExamples ExposedFootprintExamples SupportedDeclarationExamples.
Import ListNotations.
Definition mixed_exposure_state :=State(Snapshot true[]
 [Predicate 0[];Storage(Cell(Sym 0)1(Some(Lit 9)))]
 [Storage(Cell(Lit 1)0(Some(Lit 7)))][][])[] .
Definition mixed_exposure_log :=[HVC 71(freeze mixed_exposure_state)(storage_exposure_goal mixed_exposure_state[Sym 0])].
Example mixed_exposure_runs :check_storage_exposure mixed_exposure_state[Sym 0]71[](fun _ ll=>(true,ll))=(true,mixed_exposure_log).
Proof. reflexivity. Qed.
Theorem mixed_exposure_log_valid pred nl :log_valid pred nl mixed_exposure_log.
Proof.
 constructor; [|constructor]. intros rho w Model; constructor; [|constructor].
 exists(Sym 0),1,(Some(Lit 9)); split; [right; left; reflexivity|reflexivity].
Qed.
Example exposure_does_not_require_all_storage :~storage_only(h(freeze mixed_exposure_state)).
Proof. intro All; inversion All; contradiction. Qed.
Definition hidden_exposure_log :=[HVC 72(freeze opaque_only_state)(storage_exposure_goal opaque_only_state[Lit 1])].
Example hidden_exposure_raw_runs :check_storage_exposure opaque_only_state[Lit 1]72[](fun _ ll=>(true,ll))=(true,hidden_exposure_log).
Proof. reflexivity. Qed.
Theorem hidden_exposure_log_invalid :~log_valid opaque_pred nine_nl hidden_exposure_log.
Proof.
 intro Valid; inversion Valid as[|vc rest First Tail]; subst.
 specialize(First(fun _=>0)explicit_world(opaque_only_model(fun _=>0))).
 inversion First as[|a rest Visible Tail']; subst.
 destruct Visible as[b[T[c[[Impossible|[]]Equal]]]]; discriminate Impossible.
Qed.
Definition unfolding_cached_state :=State(Snapshot true[]
 [Storage(Cell(Lit 2)1(Some(Lit 9)));Predicate 0[Sym 0]]
 [Storage(Cell(Lit 1)0(Some(Lit 7)))][][])[] .
Example unfold_keeps_nonempty_cache :unfold_symbolic_predicate_at no_solver owned_nl_table unfolding_cached_state 1 17[]
 (fun _ out ll=>(Nat.eqb(length(hopt(freeze out)))1,ll))=(true,[]).
Proof. reflexivity. Qed.
