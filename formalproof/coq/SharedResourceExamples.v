From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume ResourceProduction QuantifiedSupport QuantifiedAssertions ProductionBinders
  MixedAssertions MixedProduction MixedReadExpansion MixedArgumentExpansion BoundReadExpressions ReadArguments
  ArgumentCoverage InitializedLoadCoverage SourceArgumentCompilation SharedResourceCompilation
  SourceExamples MixedProductionExamples MixedReadExamples MixedArgumentExamples.
Import ListNotations.
Set Implicit Arguments.
Definition explicit_seven := [Storage(Cell(Lit 1)0(Some(Lit 7)))].
Definition shared_seven := compile_resource_arguments no_solver mixed_base explicit_seven [] two_reads 0 0.
Example reads_reuse_explicit_resource :
  expand_arguments no_solver(add_resources mixed_base explicit_seven)[]two_reads 0=
    [ArgumentPath[Lit 7;Lit 7]0[][]].
Proof. reflexivity. Qed.
Lemma explicit_seven_frame rho : production_frame no_pred rho mixed_base w_entry explicit_seven.
Proof.
  exists(fun _=>False),(fun a=>a=1); split; [intros x F; contradiction|]. split.
  - exists(fun a=>a=1),(fun _=>False); split; [intros x H F; contradiction|].
    split; [intro x; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro x; reflexivity].
    + intros x F; contradiction.
  - split; [intros x H F; contradiction|]. split; [intros x F; contradiction|intros x H; exact H].
Qed.
Lemma shared_seven_source rho : source_argument_nl same_sevens rho [] w_entry two_reads 0.
Proof.
  exists[7;7]; split; [|reflexivity]. constructor.
  - eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
  - constructor; [|constructor].
    eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
Qed.
Lemma two_reads_locals : argument_locals_covered [] [] two_reads.
Proof. repeat constructor; intros resolved Res; inversion Res; exact I. Qed.
Theorem source_constructs_shared_seven rho : exists pc po,
  mixed_meaning no_pred same_sevens rho [] w_entry shared_seven pc /\subperm pc(wperm w_entry) /\
  heap_meaning no_pred rho(h(freeze mixed_base))(wmem w_entry)po /\subperm po(wperm w_entry) /\disjoint pc po.
Proof.
  apply(@source_resource_arguments_compile no_pred same_sevens rho no_solver mixed_base w_entry explicit_seven [] two_reads 0 0).
  - exact no_solver_sound.
  - apply mixed_base_model.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - repeat constructor.
  - constructor.
  - repeat constructor.
  - exact two_reads_locals.
  - apply explicit_seven_frame.
  - apply shared_seven_source.
Qed.
(* A continuation checks the actual produced state contains one cell. *)
Example shared_seven_produces_one_cell :
  produce_mixed no_solver mixed_base shared_seven 0[]
    (fun _ out log=>(Nat.eqb(length(h(freeze out)))1,log))=(true,[]).
Proof. reflexivity. Qed.
Theorem shared_source_produces_model rho : exists rho' next out pout po pc ll lf,
  agrees_below 0 rho rho' /\0<=next /\bounded_state next out /\models no_pred same_sevens rho' out w_entry /\
  heap_wf(freeze out) /\heap_meaning no_pred rho'(h(freeze out))(wmem w_entry)pout /\joins po pc pout /\
  (Nat.eqb(length(h(freeze out)))1,ll)=(true,lf) /\log_valid no_pred same_sevens ll /\log_valid no_pred same_sevens lf.
Proof.
  apply(@produce_source_resource_arguments_sound no_pred same_sevens rho no_solver mixed_base w_entry
    explicit_seven [] two_reads 0 0[](fun _ out log=>(Nat.eqb(length(h(freeze out)))1,log))[]).
  - exact no_solver_sound.
  - apply mixed_base_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - repeat constructor.
  - constructor.
  - repeat constructor.
  - exact two_reads_locals.
  - apply explicit_seven_frame.
  - apply shared_seven_source.
  - intros next out log v H; exact H.
  - exact shared_seven_produces_one_cell.
  - constructor.
Qed.

(* Expanding the suffix against the old context would duplicate the cell. *)
Definition independently_expanded_seven :=
  HSep(HPhi(quote_read_body explicit_seven []))two_read_formula.
Example independent_expansion_duplicates_cell :
  expand_arguments no_solver mixed_base [] two_reads 0=
    [ArgumentPath[Sym 0;Sym 0]1[Storage(Cell(Lit 1)0(Some(Sym 0)))][]].
Proof. reflexivity. Qed.
Example independent_expansion_fails_one_cell_check :
  produce_mixed no_solver mixed_base independently_expanded_seven 0[]
    (fun _ out log=>(Nat.eqb(length(h(freeze out)))1,log))=(false,[]).
Proof. reflexivity. Qed.
