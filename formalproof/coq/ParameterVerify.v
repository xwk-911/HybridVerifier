From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
  PredicateConsume ProductionBinders MemoryFrame BoundExpression DeclarationCPS ParameterInitialization
  MixedAssertions MixedTree MixedTreeSoundness MixedVerify AllocatingProgram AllocatingTree AllocatingVerify.
Import ListNotations.
Set Implicit Arguments.

Definition parameter_entry bs n := initialize_parameters parameter_context bs n.
Lemma parameter_entry_setup pred nl rho before bs n entry addresses pc :
  predicates_local pred -> below n(parameter_vars bs) -> parameters_run rho before bs entry addresses ->
  subperm pc(wperm before) ->
  exists rho' po, agrees_below n rho rho' /\ models pred nl rho'(parameter_entry bs n)entry /\
    heap_wf(freeze(parameter_entry bs n)) /\ bounded_state(n+length bs)(parameter_entry bs n) /\
    heap_meaning pred rho'(h(freeze(parameter_entry bs n)))(wmem entry)po /\
    subperm po(wperm entry) /\ disjoint pc po.
Proof.
  intros Local Vars Actual Subc.
  destruct(@initialize_parameters_sound pred nl rho parameter_context before bs n entry addresses(fun _=>False)
    Local(parameter_context_models pred nl rho before)
    ltac:(split; [constructor|intros _; reflexivity])ltac:(intros z Member; contradiction)Vars Actual
    ltac:(intros z Impossible; contradiction)ltac:(intros z Impossible; contradiction))
    as[rho'[po[Agree[Model[Wf[Bound[Heap[Sub Join]]]]]]]].
  exists rho',po; split; [exact Agree|]. split; [exact Model|]. split; [exact Wf|].
  split; [exact Bound|]. split; [exact Heap|]. split; [exact Sub|].
  destruct(parameters_fresh Actual)as[Separate _]. intros z InPre InHeap.
  apply(Separate z); [apply(Join z)in InHeap; tauto|apply Subc,InPre].
Qed.

Lemma initialized_function_correct_rebase specs pred nl impl rho rho' n w f :
  agrees_below n rho rho' -> below n(mixed_source_function_vars specs f) ->
  mixed_source_function_correct pred nl impl rho' w f ->
  mixed_source_function_correct pred nl impl rho w f.
Proof.
  intros Agree Vars[Safe All]. unfold mixed_source_function_vars in Vars.
  apply below_app in Vars as[Bpre Vars]; apply below_app in Vars as[Bpost Bbody].
  split.
  - eapply(@mixed_tree_safe_agree(mixed_source_body f)specs impl rho' rho).
    + intros z Member; apply Agree,Bbody,Member.
    + exact Safe.
  - intros after Actual.
    assert(mixed_tree_runs impl rho' w(mixed_source_body f)after)as Actual'.
    { eapply(@mixed_tree_runs_agree specs impl rho rho'); [exact Actual|exact(bounded_agreement Bbody Agree)]. }
    destruct(All after Actual')as[Fin[p[Sub Post]]]. split; [exact Fin|]. exists p; split; [exact Sub|].
    apply(@mixed_meaning_agree(mixed_source_ensure f)pred nl rho rho'[]after p(bounded_agreement Bpost Agree)); exact Post.
Qed.

(* Require is interpreted at the actual callee entry, after parameter stores
   have been initialized. Arbitrary NL is NOT assumed invariant under memory
   allocation. Its transferred footprint uses pre-existing caller resources;
   fresh parameter cells are ambient, reusable local storage. *)
Theorem verify_initialized_parameters_sound pred nl specs allocations impl rho cert check wu cu du lu code config
    f bs n checker before entry addresses pc :
  allocating_tree_interfaces pred nl cert check wu cu du lu specs allocations impl -> checker_sound pred nl checker ->
  mixed_tree_resources pred nl specs impl check config(mixed_source_body f) ->
  below n(parameter_vars bs) ->below n(mixed_source_function_vars specs f) ->finite_world before ->
  parameters_run rho before bs entry addresses ->
  mixed_meaning pred nl rho[]entry(mixed_source_require f)pc ->subperm pc(wperm before) ->
  allocating_verify_function pred nl cert check wu cu du lu specs allocations code config(parameter_entry bs n)
    f(n+length bs)checker=true ->
  mixed_source_function_correct pred nl impl rho entry f.
Proof.
  intros Interfaces Checker Resources Bparams Bfunction Fin Actual Pre Sub Accepted.
  destruct(@parameter_entry_setup pred nl rho before bs n entry addresses pc
    (allocating_program_predicates(allocating_tree_base_interfaces Interfaces))Bparams Actual Sub)
    as[rho'[po[Agree[Model[Wf[Bound[Heap[Subo Separate]]]]]]]].
  apply(@initialized_function_correct_rebase specs pred nl impl rho rho' n entry f Agree Bfunction).
  apply(@allocating_verify_function_sound pred nl specs allocations impl rho' cert check wu cu du lu code config
    (parameter_entry bs n)f(n+length bs)checker entry po pc Interfaces Checker Resources Model Wf Bound).
  - exact(@below_mono n(n+length bs)_ ltac:(lia)Bfunction).
  - eapply parameters_finite; eassumption.
  - exact Heap.
  - exact Subo.
  - apply(@mixed_meaning_agree(mixed_source_require f)pred nl rho rho'[]entry pc).
    + apply bounded_agreement with(n:=n); [apply below_app in Bfunction; exact(proj1 Bfunction)|exact Agree].
    + exact Pre.
  - intros z Own; apply(parameters_permissions Actual z); left; apply Sub,Own.
  - exact Separate.
  - exact Accepted.
Qed.
