From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  QuantifiedSupport ProductionBounds ObjectAllocation.
Import ListNotations.
Set Implicit Arguments.

(* A source region needs an allocated-object interpretation. Stored pointer
   values and arbitrary predicate parameters do not provide one by themselves.
   Known extents here count logical slots; C bytes require a layout refinement. *)
Record allocation_region := AllocationRegion { region_base:term; region_width:option nat }.
Definition region_certified rho w r :=
  denote rho(region_base r)=0 \/
  match region_width r with
  | Some width=>0<width /\ live_region w(denote rho(region_base r))width
  | None=>exists c,wmem w(denote rho(region_base r))=Some c
  end.
Definition region_fact (fresh:term) (size:nat) (r:allocation_region) : sprop.
Proof.
  refine(@MkSProp (term_vars fresh++term_vars(region_base r))
    (fun rho=>match region_width r with
     | Some width=>denote rho(region_base r)=0 \/ denote rho fresh+size<=denote rho(region_base r) \/
        denote rho(region_base r)+width<=denote rho fresh
     | None=>denote rho fresh<>denote rho(region_base r)end)_).
  intros rho rho' Agree.
  assert(denote rho fresh=denote rho' fresh)as F by(apply term_agree; intros x H; apply Agree,in_or_app; auto).
  assert(denote rho(region_base r)=denote rho'(region_base r))as B by(apply term_agree; intros x H; apply Agree,in_or_app; auto).
  rewrite F,B; reflexivity.
Defined.
Definition allocation_facts fresh size rs :=
  sprop_not(sprop_eq fresh(Lit 0))::map(region_fact fresh size)rs.
Theorem allocation_facts_true rho before fresh size rs :
  object_fresh before(denote rho fresh)size ->0<size ->Forall(region_certified rho before)rs ->
  Forall(fun P=>prop_meaning P rho)(allocation_facts fresh size rs).
Proof.
  intros Fresh Pos Cert; constructor; [exact(proj1 Fresh)|].
  rewrite Forall_map; apply Forall_forall; intros r Member.
  apply Forall_forall with(x:=r)in Cert; [|exact Member].
  unfold region_certified in Cert; unfold region_fact; cbn.
  destruct(region_width r)as[width|].
  - destruct Cert as[Null|[Width Live]]; [auto|].
    right; eapply fresh_apart_live_region; eauto.
  - destruct Cert as[Null|Live].
    + rewrite Null; exact(proj1 Fresh).
    + eapply fresh_not_allocated; eauto.
Qed.
Definition storage_regions hs := flat_map(fun r=>match r with
  | Storage c=>[AllocationRegion(address c)(Some 1)] | Predicate _ _=>[]end)hs.
Lemma resource_storage_region pred rho w c : holds_in(resource_meaning pred rho(Storage c))w ->
  region_certified rho w(AllocationRegion(address c)(Some 1)).
Proof.
  intros[p[Sub H]]; right; split; [lia|]. intros a Range.
  unfold slot_region in Range; cbn in *; assert(a=denote rho(address c))by lia; subst a.
  destruct c as[a T[v|]]; cbn in *.
  - destruct H as[N[Mem Own]]; eexists; exact Mem.
  - destruct H as[N[[v Mem] Own]]; eexists; exact Mem.
Qed.
Lemma heap_resource_members pred rho hs m p : heap_meaning pred rho hs m p ->
  forall r,In r hs ->exists pr,subperm pr p /\resource_meaning pred rho r m pr.
Proof.
  revert p; induction hs as[|r hs IH]; intros p H q Member; [contradiction|].
  destruct H as[pr[ph[D[J[R H]]]]]; destruct Member as[<-|Member].
  - exists pr; split; [intros a Own; apply J; auto|exact R].
  - destruct(IH ph H q Member)as[pq[Sub Q]]; exists pq; split; [intros a Own; apply J; right; apply Sub,Own|exact Q].
Qed.
Theorem heap_regions_certified pred rho s w : symbolic_models pred rho s w ->
  Forall(region_certified rho w)(storage_regions(h s++hopt s)).
Proof.
  intros[Heap[Opt Rest]]; apply Forall_forall; intros reg Member.
  unfold storage_regions in Member; apply in_flat_map in Member as[r[Member Reg]].
  destruct r as[c|id args]; [|contradiction]. destruct Reg as[<-|[]]; apply resource_storage_region with(pred:=pred).
  apply in_app_iff in Member as[H|O].
  - destruct Heap as[p[Sub Heap]]. destruct(@heap_resource_members pred rho(h s)(wmem w)p Heap(Storage c)H)as[pc[Subc Cell]].
    exists pc; split; [intros a Own; apply Sub,Subc,Own|exact Cell].
  - apply Forall_forall with(x:=Storage c)in Opt; assumption.
Qed.
Theorem storage_allocation_facts_true pred rho s before fresh types : symbolic_models pred rho s before ->
  concrete_allocate before types(denote rho fresh)(object_world before(denote rho fresh)types) ->
  Forall(fun P=>prop_meaning P rho)(allocation_facts fresh(length types)(storage_regions(h s++hopt s))).
Proof.
  intros Model Allocate; inversion Allocate as [w ts base Nonempty Fresh]; subst.
  apply (@allocation_facts_true rho before fresh (length types)); [exact Fresh|destruct types; cbn in *; [contradiction|lia]|].
  eapply heap_regions_certified; eauto.
Qed.
Fixpoint assume_facts s ps := match ps with []=>s | P::rest=>assume(assume_facts s rest)P end.
Lemma assume_facts_models pred nl rho s w ps : models pred nl rho s w ->
  Forall(fun P=>prop_meaning P rho)ps ->models pred nl rho(assume_facts s ps)w.
Proof. intros Model Facts; induction Facts; cbn; [exact Model|apply assume_models; split; assumption]. Qed.
Lemma assume_facts_heaps s ps :
  h(freeze(assume_facts s ps))=h(freeze s) /\hopt(freeze(assume_facts s ps))=hopt(freeze s) /\
  isHybrid(freeze(assume_facts s ps))=isHybrid(freeze s).
Proof. induction ps; cbn; [auto|exact IHps]. Qed.
Lemma assume_facts_wf s ps : heap_wf(freeze s) ->heap_wf(freeze(assume_facts s ps)).
Proof. intro W; destruct(assume_facts_heaps s ps)as[H[O B]]; unfold heap_wf; rewrite O,B; exact W. Qed.
Lemma assume_facts_bounded n s ps : bounded_state n s ->below n(flat_map prop_vars ps) ->bounded_state n(assume_facts s ps).
Proof.
  intros Bound; induction ps as[|P ps IH]; cbn; intro Facts; [exact Bound|].
  apply below_app in Facts as[Pbound Rest]; apply assume_bounded; auto.
Qed.
Lemma allocation_facts_bounded n fresh size rs : below n(term_vars fresh) ->
  below n(flat_map(fun r=>term_vars(region_base r))rs) ->below n(flat_map prop_vars(allocation_facts fresh size rs)).
Proof.
  intros Fresh Regions; cbn; rewrite app_nil_r; apply below_app; split; [exact Fresh|].
  induction rs as[|r rs IH]; cbn in *; [intros x H; contradiction|].
  apply below_app in Regions as[Base Rest]; apply below_app; split; [apply below_app; auto|apply IH; exact Rest].
Qed.

(* A real counterexample to inferring liveness from a stored pointer's VALUE.
   Address 1 is allocated; its value 2 need not designate an allocated object.
   Fresh allocation at 2 is therefore allowed by the current concrete model. *)
Definition pointer_value_world := World (fun a=>if Nat.eq_dec a 1 then Some(0,Some 2)else None)
  (fun a=>a=1)(fun _=>None).
Theorem stored_pointer_value_is_not_a_live_region :
  data_at 1 0 2(wmem pointer_value_world)(wperm pointer_value_world) /\
  concrete_allocate pointer_value_world[0]2(object_world pointer_value_world 2[0]) /\
  ~prop_meaning(region_fact(Lit 2)1(AllocationRegion(Lit 2)(Some 1)))(fun _=>0).
Proof.
  split.
  - repeat split; cbn; auto; lia.
  - split.
    + constructor; [discriminate|]. split; [lia|]. intros a Range.
      unfold slot_region in Range; cbn in Range; assert(a=2)by lia; subst a; cbn; split; [reflexivity|lia].
    + cbn; lia.
Qed.
