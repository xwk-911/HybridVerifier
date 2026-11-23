From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions PredicateConsume
  ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad.
Import ListNotations.
Set Implicit Arguments.

(* This is the shape established by initialized parameter stores and by each
   implicit read delta. It is not a restriction on all source assertions. *)
Definition initialized_resource r := match r with Storage(Cell _ _ (Some _))=>True|_=>False end.
Definition initialized_heap hs := Forall initialized_resource hs.
Lemma initialized_heap_owns_cell pred rho hs m po address :
  initialized_heap hs ->heap_meaning pred rho hs m po ->po address ->
  exists b T v,In(Storage(Cell b T(Some v)))hs /\denote rho b=address /\m address=Some(T,Some(denote rho v)).
Proof.
  intros Shape; revert po; induction Shape as[|r hs R Rs IH]; intros po Heap Own; [exact(False_ind _ (Heap address Own))|].
  destruct Heap as[pr[ph[D[J[Cell Rest]]]]]; apply J in Own as[Own|Own].
  - destruct r as[[b T[v|]]|id ts]; cbn in R; try contradiction.
    destruct Cell as[NZ[Value Foot]]; exists b,T,v; split; [left; reflexivity|].
    apply Foot in Own; subst address; auto.
  - destruct(IH ph Rest Own)as[b[T[v[Member Facts]]]]; exists b,T,v; split; [right; exact Member|exact Facts].
Qed.
Lemma initialized_address_dec rho address hs :
  (exists b T v,In(Storage(Cell b T(Some v)))hs /\denote rho b=address) \/
  (forall b T v,In(Storage(Cell b T(Some v)))hs ->denote rho b<>address).
Proof.
  induction hs as[|r hs IH].
  - right; intros b T v Member; contradiction.
  - destruct IH as[[b[T[v[Member Equal]]]]|Absent].
    + left; exists b,T,v; split; [right; exact Member|exact Equal].
    + destruct r as[[b T[v|]]|id ts].
      * destruct(Nat.eq_dec(denote rho b)address)as[Equal|Different].
        -- left; exists b,T,v; split; [left; reflexivity|exact Equal].
        -- right; intros c U u[Eq|Member]; [inversion Eq; subst; exact Different|exact(Absent c U u Member)].
      * right; intros c U u[Eq|Member]; [discriminate|exact(Absent c U u Member)].
      * right; intros c U u[Eq|Member]; [discriminate|exact(Absent c U u Member)].
Qed.
Lemma alias_load_delta_initialized check s a T n p :
  In p(expand_alias_load check s a T n) ->initialized_heap(expanded_delta(path_out p)).
Proof.
  unfold expand_alias_load; destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]; intro Member.
  - destruct Member as[<-|[]]; constructor.
  - apply in_app_iff in Member as[Reuse|[<-|[]]].
    + destruct(@alias_candidate_witness _ a T n p Reuse)as[b[v[In ->]]]; constructor.
    + constructor; [exact I|constructor].
Qed.
Lemma alias_load_keeps_initialized check s a T n p :
  initialized_heap(h(freeze s)) ->In p(expand_alias_load check s a T n) ->
  initialized_heap(h(freeze(expanded_state s(path_out p)))).
Proof. intros Old Member; apply Forall_app; split; [eapply alias_load_delta_initialized; eassumption|exact Old]. Qed.

(* Every concrete read is either a represented initialized cell or is outside
   this ordinary footprint. Both cases are constructed, without classical
   choice and without assuming any compiled formula to be satisfiable. *)
Theorem initialized_load_coverage pred nl rho check s w a T n value po :
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(term_vars a) ->
  initialized_heap(h(freeze s)) ->heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  wperm w(denote rho a) ->denote rho a<>0 ->wmem w(denote rho a)=Some(T,Some value) ->
  exists rho' p pc,agrees_below n rho rho' /\In p(expand_alias_load check s a T n) /\path_holds rho' p /\
    heap_meaning pred rho'(expanded_delta(path_out p))(wmem w)pc /\subperm pc(wperm w) /\disjoint pc po /\
    models pred nl rho'(expanded_state s(path_out p))w /\denote rho'(expanded_value(path_out p))=value.
Proof.
  intros Sound Model State Address Shape Heap Subo Own NZ Memory.
  destruct(initialized_address_dec rho(denote rho a)(h(freeze s)))as[[b[U[v[Member Equal]]]]|Absent].
  - pose proof(@storage_holds_cell pred rho w(Cell b U(Some v))
      (@snapshot_resource_holds pred nl rho(freeze s)w(Storage(Cell b U(Some v)))Model(or_introl Member)))as[Own'[NZ' Value]].
    cbn in Value; unfold addr in Value; cbn in Value; rewrite Equal in Value.
    assert(U=T /\denote rho v=value)as[-> V]by(split; congruence).
    destruct(@expand_alias_load_cached_complete pred nl rho check s w a b T v n Sound Model Member(eq_sym Equal))
      as[p[In[Tests[Same[Next Val]]]]].
    assert(expanded_delta(path_out p)=[])as Empty.
    { unfold expanded_state,add_resources,with_heaps in Same.
      pose proof(f_equal(fun st=>length(h(freeze st)))Same)as Length; cbn in Length; rewrite length_app in Length.
      destruct(expanded_delta(path_out p)); [reflexivity|cbn in Length; lia]. }
    exists rho,p,(fun _=>False); split; [intros x Lt; reflexivity|]. split; [exact In|]. split; [exact Tests|].
    split; [rewrite Empty; intros x F; contradiction|]. split; [intros x F; contradiction|].
    split; [intros x F; contradiction|]. split; [rewrite Same; exact Model|congruence].
  - assert(~po(denote rho a))as Separate.
    { intro In; destruct(@initialized_heap_owns_cell pred rho(h(freeze s))(wmem w)po(denote rho a)Shape Heap In)
        as[b[U[v[Member[Eq Value]]]]]; exact(Absent b U v Member Eq). }
    assert(expand_lookup check(pi(freeze s))a T(h(freeze s))=None)as Lookup.
    { destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:L; [|reflexivity].
      destruct(@expand_lookup_witness check(pi(freeze s))a T(h(freeze s))v L)as[b[Member[Base|Checked]]].
      - exfalso; apply(Absent b T v Member); symmetry; apply base_same_sound,Base.
      - exfalso; apply(Absent b T v Member); symmetry.
        exact(Sound _ _ Checked rho(proj1(proj2(proj2(proj2 Model))))). }
    exact(@expand_alias_load_fresh_complete pred nl rho check s w a T n value po Model State Address Heap Subo Lookup Own NZ Memory Separate).
Qed.
