From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
  PredicateConsume QuantifiedSupport ProductionBinders Expand BoundReadExpressions ReadArguments MixedAssertions
  MixedArgumentExpansion InitializedLoadCoverage AliasExprCoverage AliasControlCoverage ArgumentCoverage SourceArgumentCompilation
  SourceExamples MixedProductionExamples MixedReadExamples MixedArgumentExamples AliasExpansionExamples ParameterVerify.
Import ListNotations.
Set Implicit Arguments.

Lemma alias_source_scoped : arguments_scoped 0 alias_reads.
Proof. repeat constructor. Qed.
Lemma alias_source_bounded : below 2(arguments_vars alias_reads).
Proof. cbn; intros x[<-|[<-|[]]]; lia. Qed.
Lemma alias_source_locals : argument_locals_covered[][]alias_reads.
Proof.
  constructor.
  - intros resolved Res; inversion Res; exact I.
  - constructor; [|constructor]; intros resolved Res; inversion Res; exact I.
Qed.
Lemma alias_source_nl : source_argument_nl(fun _ _ _=>True)alias_rho[]w_entry alias_reads 0.
Proof. exists[7;7]; split; [exact alias_source_readable|exact I]. Qed.
Theorem alias_source_constructs_compilation : exists pc po,
  mixed_meaning no_pred(fun _ _ _=>True)alias_rho[]w_entry
    (compile_arguments_nl no_solver mixed_base[]alias_reads 2 0)pc /\subperm pc(wperm w_entry) /\
  heap_meaning no_pred alias_rho(h(freeze mixed_base))(wmem w_entry)po /\subperm po(wperm w_entry) /\disjoint pc po.
Proof.
  apply(@source_arguments_compile no_pred(fun _ _ _=>True)alias_rho no_solver mixed_base w_entry[]alias_reads 2 0).
  - exact no_solver_sound.
  - apply mixed_base_model.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact alias_source_bounded.
  - exact alias_source_scoped.
  - constructor.
  - exact alias_source_locals.
  - exact alias_source_nl.
Qed.
Example alias_produce_actual_run :
  produce_arguments_nl no_solver mixed_base[]alias_reads 2 0 mixed_base 2[](fun _ _ ll=>(true,ll))=(true,[]).
Proof. reflexivity. Qed.
Theorem alias_source_requires_produces_model : exists rho' next out pout po pc ll lf,
  agrees_below 2 alias_rho rho' /\2<=next /\bounded_state next out /\
  models no_pred(fun _ _ _=>True)rho' out w_entry /\heap_wf(freeze out) /\
  heap_meaning no_pred rho'(h(freeze out))(wmem w_entry)pout /\joins po pc pout /\
  (true,ll)=(true,lf) /\log_valid no_pred(fun _ _ _=>True)ll /\log_valid no_pred(fun _ _ _=>True)lf.
Proof.
  apply(@produce_source_arguments_sound no_pred(fun _ _ _=>True)alias_rho no_solver mixed_base w_entry[]alias_reads 2 0[]
    (fun _ _ ll=>(true,ll))[]).
  - exact no_solver_sound.
  - apply mixed_base_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact alias_source_bounded.
  - exact alias_source_scoped.
  - constructor.
  - exact alias_source_locals.
  - exact alias_source_nl.
  - intros next out ll v H; exact H.
  - exact alias_produce_actual_run.
  - constructor.
Qed.

Lemma conditional_source_nl rho : source_argument_nl same_sevens rho[]w_entry conditional_arguments 0.
Proof.
  exists[7;7]; split; [|reflexivity]. constructor.
  - eapply BE_false; [constructor; reflexivity|].
    eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
  - constructor; [|constructor].
    eapply BE_read with(p:=1); [constructor; reflexivity|reflexivity|discriminate|reflexivity].
Qed.
Theorem source_short_circuit_constructs_compilation rho : exists pc po,
  mixed_meaning no_pred same_sevens rho[]w_entry
    (compile_arguments_nl no_solver mixed_base[]conditional_arguments 0 0)pc /\subperm pc(wperm w_entry) /\
  heap_meaning no_pred rho(h(freeze mixed_base))(wmem w_entry)po /\subperm po(wperm w_entry) /\disjoint pc po.
Proof.
  apply(@source_arguments_compile no_pred same_sevens rho no_solver mixed_base w_entry[]conditional_arguments 0 0).
  - exact no_solver_sound.
  - apply mixed_base_model.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - repeat constructor.
  - constructor.
  - constructor.
    + intros resolved Res; inversion Res; repeat split; exact I.
    + constructor; [|constructor]; intros resolved Res; inversion Res; exact I.
  - apply conditional_source_nl.
Qed.
Example parameter_shape_is_derived bindings origin : initialized_heap(h(freeze(parameter_entry bindings origin))).
Proof. apply parameter_entry_initialized. Qed.
