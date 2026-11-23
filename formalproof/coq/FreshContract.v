From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ObjectAllocation AllocationFacts ProductionBounds EvalModes.
Import ListNotations.
Set Implicit Arguments.

(* A two-state allocation EFFECT, not a one-world heap predicate. Extents
   count logical slots; byte layout remains a separate refinement interface.
   Fresh preserves the old allocation domain, but does not fix contents or
   supply ownership. Ordinary spatial postconditions still supply permission. *)
Definition allocation_domain_extends before after :=
 (forall a c,wmem before a=Some c ->exists d,wmem after a=Some d) /\
 subperm(wperm before)(wperm after).
Definition fresh_contract before after base width :=
 0<width /\object_fresh before base width /\live_region after base width /\
 allocation_domain_extends before after.
Definition nullable_fresh_contract before after base width :=base=0 \/fresh_contract before after base width.
Lemma allocation_domain_refl w :allocation_domain_extends w w.
Proof. split; [intros a c H; eauto|intros a H; exact H]. Qed.
Lemma allocation_domain_trans a b c :allocation_domain_extends a b ->
 allocation_domain_extends b c ->allocation_domain_extends a c.
Proof.
 intros[AB PB][BC PC]; split.
 - intros x v H; destruct(AB x v H)as[u U]; eapply BC; exact U.
 - intros x H; apply PC,PB,H.
Qed.
Theorem concrete_allocate_has_fresh_contract before types base after :
 concrete_allocate before types base after ->fresh_contract before after base(length types).
Proof.
 intros A; inversion A as[w ts b Ne Fresh]; subst; split.
 - destruct types; cbn in *; [contradiction|lia].
 - split; [exact Fresh|]. split.
   + intros a[Lo Hi]; assert(a-base<length types)by lia.
     destruct(nth_error types(a-base))as[T|]eqn:E.
     * exists(T,None); cbn; replace a with(base+(a-base))by lia; apply object_memory_slot,E.
     * apply nth_error_None in E; lia.
   + split.
     * intros a c H; assert(~slot_region base(length types)a)as Outside.
       { intro New; destruct Fresh as[N F]; destruct(F a New)as[Absent _]; congruence. }
       exists c; cbn; rewrite object_memory_outside; assumption.
     * intros a H; left; exact H.
Qed.
(* Backend certificate operations: rebase a new effect over a monotone prefix,
   retain an old one over a later monotone call; otherwise forget it. *)
Theorem fresh_contract_rebase entry before after base width :
 allocation_domain_extends entry before ->fresh_contract before after base width ->
 fresh_contract entry after base width.
Proof.
 intros[Mem Perm][Pos[[N Absent][Live Ext]]]; split; [exact Pos|]. split.
 - split; [exact N|]. intros a Range; destruct(Absent a Range)as[NoMem NoPerm]; split.
   + destruct(wmem entry a)as[c|]eqn:E; [|reflexivity].
     destruct(Mem a c E)as[d D]; congruence.
   + intros H; apply NoPerm,Perm,H.
 - split; [exact Live|]. eapply allocation_domain_trans; [split; eassumption|exact Ext].
Qed.
Theorem fresh_contract_survives_extension entry before after base width :
 fresh_contract entry before base width ->allocation_domain_extends before after ->
 fresh_contract entry after base width.
Proof.
 intros[Pos[Absent[Live Old]]][Mem Perm]; split; [exact Pos|]. split; [exact Absent|]. split.
 - intros a Range; destruct(Live a Range)as[c H]; eapply Mem; exact H.
 - eapply allocation_domain_trans; [exact Old|split; eassumption].
Qed.
Theorem fresh_contract_facts rho before after base width regions :
 fresh_contract before after(denote rho base)width ->Forall(region_certified rho before)regions ->
 Forall(fun P=>prop_meaning P rho)(allocation_facts base width regions).
Proof. intros[Pos[Fresh Rest]] Cert; eapply allocation_facts_true; eassumption. Qed.

(* Retain guards before source alternatives are split. The null branch yields
   neither nonnull nor separation. Positive Fresh leaves need no such guard. *)
Definition nullable_fact (base:term) (P:sprop) :sprop.
Proof.
 refine(@MkSProp(term_vars base++prop_vars P)
   (fun rho=>denote rho base=0 \/prop_meaning P rho) _).
 intros rho rho' Agree.
 assert(denote rho base=denote rho' base)as Base.
 { apply term_agree; intros x H; apply Agree,in_or_app; auto. }
 assert(prop_meaning P rho <->prop_meaning P rho')as Stable.
 { apply prop_stable; intros x H; apply Agree,in_or_app; auto. }
 rewrite Base,Stable; reflexivity.
Defined.
Definition nullable_allocation_facts base width regions :=map(nullable_fact base)(allocation_facts base width regions).
Lemma nullable_facts_bounded n base ps :below n(term_vars base) ->
 below n(flat_map prop_vars ps) ->below n(flat_map prop_vars(map(nullable_fact base)ps)).
Proof.
 intros Base Bound; induction ps as[|P ps IH]; cbn in *; [exact Bound|].
 apply below_app in Bound as[Head Tail]; apply below_app; split.
 - apply below_app; auto.
 - apply IH,Tail.
Qed.
Theorem nullable_fresh_contract_facts rho before after base width regions :
 nullable_fresh_contract before after(denote rho base)width ->Forall(region_certified rho before)regions ->
 Forall(fun P=>prop_meaning P rho)(nullable_allocation_facts base width regions).
Proof.
 intros[Null|Fresh] Regions; unfold nullable_allocation_facts; rewrite Forall_map.
 - apply Forall_forall; intros P Member; cbn; left; exact Null.
 - pose proof(@fresh_contract_facts rho before after base width regions Fresh Regions)as Facts.
   eapply Forall_impl; [|exact Facts]; cbn; auto.
Qed.
Theorem null_branch_adds_no_nonnull rho width regions :
 Forall(fun P=>prop_meaning P rho)(nullable_allocation_facts(Lit 0)width regions).
Proof. unfold nullable_allocation_facts; rewrite Forall_map; apply Forall_forall; cbn; auto. Qed.
Theorem nonnull_branch_recovers_all_facts rho base width regions :denote rho base<>0 ->
 Forall(fun P=>prop_meaning P rho)(nullable_allocation_facts base width regions) ->
 Forall(fun P=>prop_meaning P rho)(allocation_facts base width regions).
Proof.
 intros N H; unfold nullable_allocation_facts in H; rewrite Forall_map in H.
 eapply Forall_impl; [|exact H]; cbn; intros P[Null|Fact]; [contradiction|exact Fact].
Qed.
Theorem live_old_base_cannot_be_fresh w after base width :
 (exists c,wmem w base=Some c) ->~fresh_contract w after base width.
Proof. intros Live[Pos[Fresh Rest]]; exact(fresh_not_allocated Fresh Pos Live eq_refl). Qed.
