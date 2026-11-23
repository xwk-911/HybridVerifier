From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  QuantifiedAssertions ConsumeBounds ProductionBounds DeclarationCPS TemplateCall CallBoundary HybridCallBoundary
  MixedAssertions MixedContractKinds MixedProduction MixedConsumeCPS MixedConsumeTagged MixedCallBoundary
  ObjectAllocation AllocationFacts FreshContract MixedAllocationCall MixedTemplateCall.
Import ListNotations.
Set Implicit Arguments.

(* Allocation cannot promise progress on an arbitrary infinitely full world.
   The finite-world premise belongs to concrete call progress, not to NL. *)
Definition allocator_effect (allocation:option(list nat)) before value after :=
  match allocation with None=>True
  |Some types=>nullable_fresh_contract before after value(length types)end.
(* The option is contract-lowering metadata, not an independent allocator
   registry. A nullable contract has Fresh on every nonnull return branch.
   Exact concrete_allocate is a proved special case, not a trusted oracle. *)
Lemma concrete_allocate_allocator_effect before types value after :
 concrete_allocate before types value after ->allocator_effect(Some types)before value after.
Proof. intro A; right; apply concrete_allocate_has_fresh_contract,A. Qed.
Definition finite_mixed_contract pred nl(impl:function_semantics)fn
    (private:list nat->world->permission)pre post allocation :=
  forall rho values w pc kind,finite_world w ->subperm pc(wperm w) ->
    mixed_kind_meaning pred nl rho values w pre kind pc ->
    (exists v middle,impl fn values w v middle) /\
    (forall v middle,impl fn values w v middle ->exists pp,
      mixed_call_effect kind w pc(private values w)middle /\
      mixed_meaning pred nl rho(v::values)middle post pp /\subperm pp(wperm middle) /\
      mixed_return_disjoint kind w pc(private values w)pp /\allocator_effect allocation w v middle).
Lemma old_contract_is_finite pred nl impl fn private pre post :
  mixed_declared_contract pred nl impl fn private pre post ->
  finite_mixed_contract pred nl impl fn private pre post None.
Proof.
  intros Contract rho values w pc kind Fin Sub Pre; destruct(Contract rho values w pc kind Sub Pre)as[Exists All].
  split; [exact Exists|]. intros v middle Step; destruct(All v middle Step)as[pp H]; exists pp; cbn; tauto.
Qed.
Definition call_allocation_facts (allocation:option(list nat)) s result := match allocation with
  | None=>[] |Some types=>nullable_allocation_facts result(length types)(storage_regions(h(freeze s)++hopt(freeze s)))end.
Lemma call_allocation_facts_bounded allocation s result n : bounded_state n s ->below n(term_vars result) ->
  below n(flat_map prop_vars(call_allocation_facts allocation s result)).
Proof.
  intros Bs Br; destruct allocation; [|intros x H; contradiction].
  apply nullable_facts_bounded; [exact Br|].
  apply allocation_facts_bounded; [exact Br|apply storage_regions_bounded].
  rewrite flat_map_app; apply below_app; split; [apply bound_h,Bs|apply bound_hopt,Bs].
Qed.
Theorem call_allocation_facts_true pred rho allocation s before after result :
  symbolic_models pred rho(freeze s)before ->allocator_effect allocation before(denote rho result)after ->
  Forall(fun P=>prop_meaning P rho)(call_allocation_facts allocation s result).
Proof.
  intros Model Effect; destruct allocation as[types|]; [|constructor].
  eapply nullable_fresh_contract_facts; [exact Effect|].
  eapply heap_regions_certified; exact Model.
Qed.

(* Read the consumed precondition from the actual CPS run. This does not
   assume the postcondition or the newly added allocation facts. *)
Theorem mixed_fact_call_entry pred nl rho cert check keep loc s w pre plan post n facts log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  (forall next,preserves_log(Q next)) ->
  mixed_fact_call pred nl cert check keep loc s pre plan post n facts log Q=(true,final) ->log_valid pred nl final ->
  exists pc kind,subperm pc(wperm w) /\mixed_kind_meaning pred nl rho[]w pre kind pc.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  set(Tail:=fun residual ll=>produce_mixed check(assume_facts(call_post_boundary residual)facts)post n ll Q).
  assert(preserves_log Tail)as KT by(intros residual ll; apply produce_mixed_keeps_log,Keep).
  change(consume_mixed pred nl cert check keep loc s pre plan log Tail=(true,final))in Run.
  rewrite <-consume_mixed_tag_forgetting in Run.
  destruct(@consume_mixed_tagged_sound pred nl rho cert check keep loc s w pre plan log(fun _=>Tail)final
    Sound Policy Model Wf ltac:(intro; exact KT)Run Valid)
    as[pc[kind[out[ll[lf[Sub[Pre Rest]]]]]]].
  exists pc,kind; auto.
Qed.

(* Demonstrates why the previous all-world progress contract is too strong
   for a genuine fresh allocator, without weakening safety on finite worlds. *)
Definition full_world := World(fun _=>Some(0,None))(fun _=>True)(fun _=>None).
Theorem no_allocation_in_full_world types base after : types<>[] ->
  ~concrete_allocate full_world types base after.
Proof.
  intros Nonempty Step; inversion Step as[w ts r Ne[N Fresh]]; subst.
  destruct types as[|T ts]; [contradiction|].
  destruct(Fresh base ltac:(unfold slot_region; cbn; lia))as[Absent _]; discriminate.
Qed.
