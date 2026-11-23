From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ProductionBinders QuantifiedSupport
 Expressions PredicateConsume ResourceProduction Expand ControlExpansion AliasLoad RefiningLoad RefiningExpressions RefiningHeapOrigin
 ExactLoadFootprint ExpressionReadFootprint.
Import ListNotations.
Set Implicit Arguments.
Definition storage_address_visible rho hs a :=exists b T contents,In(Storage(Cell b T contents))hs /\denote rho b=a.
Definition trace_addresses_visible rho hs reads :=Forall(storage_address_visible rho hs)reads.
Definition trace_addresses_exposed rho hs (old:permission) reads :=forall a,In a reads ->old a ->storage_address_visible rho hs a.
Lemma trace_exposure_app rho hs old a b :trace_addresses_exposed rho hs old(a++b) <->
 trace_addresses_exposed rho hs old a /\trace_addresses_exposed rho hs old b.
Proof. unfold trace_addresses_exposed; setoid_rewrite in_app_iff; firstorder. Qed.
Lemma refined_storage_member old new b T contents :Forall2 resource_refines old new ->In(Storage(Cell b T contents))old ->
 exists contents',In(Storage(Cell b T contents'))new.
Proof.
 intro Ref; induction Ref; cbn; intro Member; [contradiction|]. destruct Member as[Eq|Member].
 - subst x; inversion H; subst; eexists; left; reflexivity.
 - destruct(IHRef Member)as[c In]; exists c; right; exact In.
Qed.
Lemma visible_refined_heap rho old new a :extends_refined_heap old new ->storage_address_visible rho old a ->storage_address_visible rho new a.
Proof.
 intros[delta[base[-> Ref]]][b[T[c[Member Value]]]].
 destruct(@refined_storage_member old base b T c Ref Member)as[c' In].
 exists b,T,c'; split; [apply in_or_app; right; exact In|exact Value].
Qed.
Lemma visible_address_agree rho rho' hs a n :below n(flat_map resource_vars hs) ->agrees_below n rho rho' ->
 storage_address_visible rho hs a ->storage_address_visible rho' hs a.
Proof.
 intros Bound Agree[b[T[c[Member Value]]]].
 pose proof(@below_flat_member resource resource_vars n hs _ Bound Member)as Vars.
 cbn in Vars; apply below_app in Vars as[Address Rest].
 exists b,T,c; split; [exact Member|rewrite (@term_below_agree n rho rho' b Address Agree); exact Value].
Qed.
Lemma visible_address_preserved rho rho' hs out a n :below n(flat_map resource_vars hs) ->agrees_below n rho rho' ->
 extends_refined_heap hs out ->storage_address_visible rho hs a ->storage_address_visible rho' out a.
Proof. intros; eapply visible_refined_heap; [eassumption|eapply visible_address_agree; eassumption]. Qed.
Lemma trace_visibility_preserved rho rho' hs out reads n :below n(flat_map resource_vars hs) ->agrees_below n rho rho' ->
 extends_refined_heap hs out ->trace_addresses_visible rho hs reads ->trace_addresses_visible rho' out reads.
Proof.
 intros Bound Agree Origin Visible; eapply Forall_impl; [|exact Visible].
 intros a V; eapply visible_address_preserved; eassumption.
Qed.
Theorem trace_exposure_after_reads rho rho' hs out old consumed remaining n :
 below n(flat_map resource_vars hs) ->agrees_below n rho rho' ->extends_refined_heap hs out ->
 trace_addresses_exposed rho hs old remaining ->trace_addresses_visible rho' out consumed ->
 trace_addresses_exposed rho' out(trace_footprint old consumed)remaining.
Proof.
 intros Bound Agree Origin Exposed Seen a Read[Before|Earlier].
 - eapply visible_address_preserved; [exact Bound|exact Agree|exact Origin|apply Exposed; assumption].
 - apply Forall_forall with(x:=a)in Seen; assumption.
Qed.
Lemma trace_exposure_load rho hs old a :trace_addresses_exposed rho hs old[denote rho a] ->load_address_exposed rho hs old a.
Proof.
 intro Exposed; destruct(storage_address_dec rho(denote rho a)hs)as[Visible|Absent].
 - left; exact Visible.
 - right; intro Own; destruct(Exposed(denote rho a)ltac:(left; reflexivity)Own)as[b[T[c[Member Eq]]]]; eapply Absent; eassumption.
Qed.
Theorem refining_load_address_visible pred nl rho check s w a T n path :
 symcheck_sound check ->In path(expand_refining_load check s a T n) ->refining_holds rho path ->
 models pred nl rho(refining_state path)w ->storage_address_visible rho(h(freeze(refining_state path)))(denote rho a).
Proof.
 intros Sound Member Tests Model; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[p[<- Member]]; unfold expand_alias_load in Member.
   destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:Lookup.
   + destruct Member as[<-|[]].
     destruct(@expand_lookup_witness check(pi(freeze s))a T(h(freeze s))v Lookup)as[b[In Eq]].
     change(storage_address_visible rho(h(freeze s))(denote rho a)).
     exists b,T,(Some v); split; [exact In|]. symmetry.
     destruct Eq as[Base|Checked]; [apply base_same_sound,Base|].
     apply(Sound _ _ Checked rho); exact(proj1(proj2(proj2(proj2 Model)))).
   + apply in_app_iff in Member as[Reuse|[<-|[]]].
     * destruct(@alias_candidate_witness _ a T n p Reuse)as[b[v[In ->]]].
       inversion Tests as[|t rest Guard Tail]; subst; apply alias_guard_holds in Guard.
       exists b,T,(Some v); split; [exact In|symmetry; exact Guard].
     * exists a,T,(Some(Sym n)); split; [left; reflexivity|reflexivity].
 - apply in_map_iff in New as[[b hs][<- Member]].
   inversion Tests as[|t rest Guard Tail]; subst; apply alias_guard_holds in Guard.
   exists b,T,(Some(Sym n)); split; [eapply unknown_candidate_contains; exact Member|symmetry; exact Guard].
Qed.
Lemma refining_load_trace_visible pred nl rho rho' check s w a T n path :
 symcheck_sound check ->below n(term_vars a) ->agrees_below n rho rho' ->
 In path(expand_refining_load check s a T n) ->refining_holds rho' path ->models pred nl rho'(refining_state path)w ->
 trace_addresses_visible rho'(h(freeze(refining_state path)))[denote rho a].
Proof.
 intros Sound Vars Agree Member Tests Model; rewrite <-(@term_below_agree n rho rho' a Vars Agree).
 constructor; [eapply refining_load_address_visible; eassumption|constructor].
Qed.
Lemma refined_predicate_member old new id args :Forall2 resource_refines old new ->In(Predicate id args)old ->In(Predicate id args)new.
Proof.
 intro Ref; induction Ref; cbn; intro Member; [contradiction|]. destruct Member as[Eq|Member].
 - subst x; inversion H; subst; left; reflexivity.
 - right; apply IHRef,Member.
Qed.
Theorem refined_heap_keeps_predicate old out id args :extends_refined_heap old out ->In(Predicate id args)old ->In(Predicate id args)out.
Proof.
 intros[delta[base[-> Ref]]]Member; apply in_or_app; right; eapply refined_predicate_member; eassumption.
Qed.
