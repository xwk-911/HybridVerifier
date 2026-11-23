From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  ResourceFilter StorageConsume ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBounds
  MemoryFrame DeclarationCPS SourceExamples MixedAssertions MixedMatching MixedConsumeCPS MixedProduction
  MixedAllocationCall ObjectAllocation AllocationFacts.
Import ListNotations.
Set Implicit Arguments.

(* n.next is cached, then alloc(Node) returns two differently typed fresh
   slots. The caller's old cache is not declared separating from its H. *)
Definition old_next := Storage(Cell(Lit 1)0(Some(Lit 7))).
Definition allocation_entry := State(Snapshot true [] [] [old_next] [] []) [].
Definition result_next := Storage(Cell(Sym 0)0 None).
Definition result_value := Storage(Cell(Binary Nat.add(Sym 0)(Lit 1))1 None).
Definition allocated_post := HPhi(QSep(QAtom(QData(QFree(Sym 0))0 None))
  (QAtom(QData(QFree(Binary Nat.add(Sym 0)(Lit 1)))1 None))).
Definition allocated_facts := allocation_facts(Sym 0)2[AllocationRegion(Lit 1)(Some 1)].
Definition allocation_pre_log := Eval cbv in snd(consume_mixed no_pred read_nl(fun _ _=>false)no_solver(fun _=>false)60
  allocation_entry(HPhi QEmp)PlanAtom[]pass_arm).
Definition allocation_out := produce_chunk(produce_chunk
  (assume_facts(State(freeze allocation_entry)allocation_pre_log)allocated_facts)result_next)result_value.
Example allocation_exact_cps Q :
  mixed_allocation_call no_pred read_nl(fun _ _=>false)no_solver(fun _=>false)60 allocation_entry
    (HPhi QEmp)PlanAtom allocated_post 1(Sym 0)[0;1][]Q = Q 1 allocation_out allocation_pre_log.
Proof. reflexivity. Qed.
Example allocation_heap_and_cache : h(freeze allocation_out)=[result_value;result_next] /\
  hopt(freeze allocation_out)=[old_next] /\pi(freeze allocation_out)=allocated_facts.
Proof. repeat split; reflexivity. Qed.
Lemma allocation_entry_model rho : models no_pred read_nl rho allocation_entry w_entry.
Proof.
  split; [exists(fun _=>False); split; intros a F; contradiction|]. split.
  - constructor; [|constructor]. exists(fun a=>a=1); split; [intros a H; exact H|].
    change(data_at 1 0 7(wmem w_entry)(fun a=>a=1)); split; [lia|]. split; [reflexivity|intro a; reflexivity].
  - repeat constructor.
Qed.
Lemma allocation_pre_checks_valid : log_valid no_pred read_nl allocation_pre_log.
Proof.
  constructor.
  - intros rho w M; exists(fun _=>False); split; intros a F; contradiction.
  - constructor; [|constructor]. intros rho w M; exists(fun _=>False); split; intros a F; contradiction.
Qed.
Lemma example_allocates base : 2<=base ->concrete_allocate w_entry[0;1]base(object_world w_entry base[0;1]).
Proof.
  intro B; constructor; [discriminate|]. split; [lia|]. intros a[Lo Hi]; cbn.
  unfold m_entry; destruct(Nat.eq_dec a 1); [lia|]. split; [reflexivity|lia].
Qed.
Lemma allocated_post_true rho base : rho 0=base ->base<>0 ->
  mixed_meaning no_pred read_nl rho[](object_world w_entry base[0;1])allocated_post(slot_region base 2).
Proof.
  intros R Nonzero; cbn; rewrite R.
  exists(fun a=>a=base),(fun a=>a=base+1); split; [intros a A B; lia|]. split.
  - unfold joins,slot_region; intro a; lia.
  - split.
    + split; [exact Nonzero|]. split; [exists None; change(object_memory(wmem w_entry)base[0;1]base=Some(0,None)); replace base with(base+0)at 2 by lia; apply object_memory_slot; reflexivity|intro a; reflexivity].
    + split; [lia|]. split; [exists None; change(object_memory(wmem w_entry)base[0;1](base+1)=Some(1,None)); apply object_memory_slot; reflexivity|intro a; reflexivity].
Qed.
Theorem allocation_cps_covers_every_fresh_result base : 2<=base ->
  exists rho' next out ll lf,
    agrees_below 1(fun _=>base)rho' /\1<=next /\bounded_state next out /\
    models no_pred read_nl rho' out(object_world w_entry base[0;1]) /\heap_wf(freeze out) /\
    pass_arm out ll=(true,lf) /\log_valid no_pred read_nl ll /\log_valid no_pred read_nl lf.
Proof.
  intro B; eapply(@mixed_allocation_call_sound no_pred read_nl(fun _=>base)(fun _ _=>false)no_solver(fun _=>false)60
    allocation_entry w_entry(object_world w_entry base[0;1])(HPhi QEmp)PlanAtom allocated_post 1(fun _=>False)
    (Sym 0)[0;1][](fun _=>pass_arm)allocation_pre_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - intros id args; apply emp_local.
  - intros r p Bad; discriminate.
  - intros a F; contradiction.
  - apply allocation_entry_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; cbn in H; destruct H as[<-|[<-|[]]]; lia.
  - intros x H; cbn in H; destruct H as[<-|[]]; lia.
  - apply example_allocates,B.
  - exists(slot_region base 2); split; [apply allocated_post_true; [reflexivity|lia]|intros a H; exact H].
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact allocation_pre_checks_valid.
Qed.

(* These are exactly the two disequalities requested by hybrid heap-rem-acc
   when writing n.next. Both follow from the added fresh-region facts. *)
Theorem allocation_facts_justify_retaining_both_fields rho :
  Forall(fun P=>prop_meaning P rho)allocated_facts ->
  denote rho(Sym 0)<>1 /\denote rho(Binary Nat.add(Sym 0)(Lit 1))<>1.
Proof.
  intros Facts; inversion Facts as[|P ps Nonzero Rest]; subst.
  inversion Rest as[|P' ps' Apart Empty]; subst; cbn in *; lia.
Qed.
Example optimistic_write_removal_retains_allocated_fields check :
  check allocated_facts(sprop_not(sprop_eq(Binary Nat.add(Sym 0)(Lit 1))(Lit 1)))=true ->
  check allocated_facts(sprop_not(sprop_eq(Sym 0)(Lit 1)))=true ->
  check allocated_facts(sprop_not(sprop_eq(Lit 1)(Lit 1)))=false ->
  h(freeze(removed_storage allocation_out check(Cell(Lit 1)0 None)))=[result_value;result_next] /\
  hopt(freeze(removed_storage allocation_out check(Cell(Lit 1)0 None)))=[].
Proof.
  intros V N Self; unfold removed_storage,rem_access,allocation_out; cbn [freeze h hopt isHybrid pi].
  change(fst(rem_access true check allocated_facts(Cell(Lit 1)0 None)[result_value;result_next])=[result_value;result_next] /\
    fst(rem_access true check allocated_facts(Cell(Lit 1)0 None)[old_next])=[]).
  unfold rem_access; destruct(select_resource(storage_match check allocated_facts(Cell(Lit 1)0 None))[result_value;result_next]);
    destruct(select_resource(storage_match check allocated_facts(Cell(Lit 1)0 None))[old_next]);
    cbn [fst filter keep_access keep_access_original is_storage result_value result_next old_next address contents ctype];
    unfold keep_access,keep_access_original; cbn [result_value result_next old_next address];
    rewrite V,N,Self; split; reflexivity.
Qed.
