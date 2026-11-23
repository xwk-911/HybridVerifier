From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 Consolidate PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad RefiningLoad
 GuardedResourceViews.
Import ListNotations.
Set Implicit Arguments.
Definition load_footprint (old:permission) address :permission :=fun x=>old x \/ x=address.
Definition load_address_exposed rho hs old a :=
 (exists b U contents, In(Storage(Cell b U contents))hs /\ denote rho b=denote rho a) \/
 ~old (denote rho a).

Theorem represented_load_exact pred nl rho check s w a b U contents T n value old :
 symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n(term_vars a) ->
 In(Storage(Cell b U contents))(h(freeze s)) -> denote rho b=denote rho a ->
 heap_meaning pred rho(h(freeze s))(wmem w)old ->
 wmem w(denote rho a)=Some(T,Some value) ->
 exists rho' path, agrees_below n rho rho' /\ In path(expand_refining_load check s a T n) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests path) /\
 models pred nl rho'(refining_state path)w /\ denote rho'(refining_value path)=value /\
 heap_meaning pred rho'(h(freeze(refining_state path)))(wmem w)old.
Proof.
 intros Sound Model Bound Address Member Equal Heap Read.
 pose proof (@storage_holds_cell pred rho w (Cell b U contents)
   (@snapshot_resource_holds pred nl rho (freeze s) w (Storage(Cell b U contents)) Model (or_introl Member))) as Stored.
 destruct Stored as[_ [_ Stored]]; destruct contents as[v|]; cbn in Stored; unfold addr in Stored; cbn in Stored; rewrite Equal in Stored.
 - assert (U=T /\ denote rho v=value) as[-> Val] by (split; congruence).
   destruct (@expand_alias_load_cached_complete pred nl rho check s w a b T v n Sound Model Member (eq_sym Equal))
     as[path[In[Tests[Same[Next Value]]]]].
   exists rho,(old_load_path s path); split; [intros x Lt; reflexivity|]. split.
   + apply in_or_app; left; apply in_map,In.
   + split; [exact Tests|]. cbn; rewrite Same; split; [exact Model|]. split; [congruence|].
     change (heap_meaning pred rho (h(freeze(expanded_state s(path_out path))))(wmem w)old).
     rewrite Same; exact Heap.
 - destruct Stored as[u Stored]; assert(U=T)by congruence; subst U.
   destruct (@unknown_load_coverage pred nl rho s w a b T n value old Model Bound Address Member (eq_sym Equal) Heap Read)
     as[rho'[hs[Agree[In[Tests[Refined[Out Value]]]]]]].
   exists rho',(unknown_load_path s a n(b,hs)); split; [exact Agree|]. split.
   + apply in_or_app; right; apply in_map,In.
   + auto.
Qed.

Theorem outside_load_exact pred nl rho check s w a T n value old :
 symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n(term_vars a) ->
 heap_meaning pred rho(h(freeze s))(wmem w)old -> subperm old(wperm w) ->
 wperm w(denote rho a) -> denote rho a<>0 -> wmem w(denote rho a)=Some(T,Some value) ->
 ~old(denote rho a) ->
 exists rho' path, agrees_below n rho rho' /\ In path(expand_refining_load check s a T n) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests path) /\
 models pred nl rho'(refining_state path)w /\ denote rho'(refining_value path)=value /\
 heap_meaning pred rho'(h(freeze(refining_state path)))(wmem w)(load_footprint old (denote rho a)).
Proof.
 intros Sound Model Bound Address Heap Sub Own NZ Read Outside.
 assert(expand_lookup check(pi(freeze s))a T(h(freeze s))=None)as Lookup.
 { destruct (expand_lookup check(pi(freeze s))a T(h(freeze s))) as[v|]eqn:L; [|reflexivity].
   destruct (@expand_lookup_witness check(pi(freeze s))a T(h(freeze s))v L) as[b[Member Equal]].
   assert(denote rho a=denote rho b)as Eq.
   { destruct Equal as[Base|Checked]; [apply base_same_sound,Base|].
     exact(Sound _ _ Checked rho (proj1(proj2(proj2(proj2 Model))))). }
   exfalso; apply Outside; rewrite Eq; exact (@Consolidate.heap_storage_footprint pred rho (h(freeze s))(Cell b T(Some v))(wmem w)old Heap Member). }
 destruct (@expand_alias_load_fresh_complete pred nl rho check s w a T n value old
   Model Bound Address Heap Sub Lookup Own NZ Read Outside)
   as[rho'[path[pc[Agree[In[Tests[Delta[Subc[Apart[Out Value]]]]]]]]]].
 assert(denote rho' a=denote rho a)as Addr by (apply (@term_below_agree n rho rho' a Address Agree)).
 assert(heap_meaning pred rho'(h(freeze s))(wmem w)old)as Old.
 { apply (@heap_agree pred rho rho' (h(freeze s))(bounded_agreement(bound_h Bound)Agree)),Heap. }
 assert(forall x,pc x <-> x=denote rho a)as Foot.
 { unfold expand_alias_load in In; rewrite Lookup in In; apply in_app_iff in In as[Reuse|[Eq|[]]].
   - destruct (@alias_candidate_witness _ a T n path Reuse)as[b[v[Member Eq]]]; subst path.
     inversion Tests as[|t ts Eq Rest]; subst; apply alias_guard_holds in Eq.
     exfalso; apply Outside; rewrite <-Addr,Eq; exact (@Consolidate.heap_storage_footprint pred rho' (h(freeze s))(Cell b T(Some v))(wmem w)old Old Member).
   - subst path; cbn in Delta; destruct Delta as[pr[pe[D[J[Cell Empty]]]]].
     destruct Cell as[_ [_ Cell]]; intro x; rewrite (J x),(Cell x),Addr.
     split; [intros[H|H]; [exact H|exfalso; apply(Empty x),H]|intro H; left; exact H]. }
 destruct (@heap_join pred rho' (expanded_delta(path_out path)) (h(freeze s)) (wmem w)pc old Delta Old Apart)
   as[whole[Combined Join]].
 exists rho',(old_load_path s path); split; [exact Agree|]. split.
 - apply in_or_app; left; apply in_map,In.
 - split; [exact Tests|]. split; [exact Out|]. split; [exact Value|].
   eapply heap_footprint_equivalent; [|exact Combined].
   intro x; rewrite (Join x),(Foot x); unfold load_footprint; tauto.
Qed.

Theorem exposed_load_exact pred nl rho check s w a T n value old :
 symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n(term_vars a) ->
 heap_meaning pred rho(h(freeze s))(wmem w)old -> subperm old(wperm w) ->
 wperm w(denote rho a) -> denote rho a<>0 -> wmem w(denote rho a)=Some(T,Some value) ->
 load_address_exposed rho (h(freeze s)) old a ->
 exists rho' path, agrees_below n rho rho' /\ In path(expand_refining_load check s a T n) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests path) /\
 models pred nl rho'(refining_state path)w /\ denote rho'(refining_value path)=value /\
 heap_meaning pred rho'(h(freeze(refining_state path)))(wmem w)(load_footprint old (denote rho a)).
Proof.
 intros Sound Model Bound Address Heap Sub Own NZ Read Exposed.
 destruct Exposed as[[b[U[contents[Member Equal]]]]|Outside].
 - destruct (@represented_load_exact pred nl rho check s w a b U contents T n value old
     Sound Model Bound Address Member Equal Heap Read)as[rho'[path[Agree[In[Tests[Out[Value Result]]]]]]].
   exists rho',path; split; [exact Agree|]. split; [exact In|].
   split; [exact Tests|]. split; [exact Out|]. split; [exact Value|].
   eapply heap_footprint_equivalent; [|exact Result].
   assert(old(denote rho a))as Owned by (rewrite <-Equal; exact (@Consolidate.heap_storage_footprint pred rho (h(freeze s))(Cell b U contents)(wmem w)old Heap Member)).
   intro x; unfold load_footprint; split; [auto|intros [H|Eq]; [exact H|subst x; exact Owned]; assumption].
 - eapply outside_load_exact; eassumption.
Qed.
Theorem storage_load_exact pred nl rho check s w a T n value old :
 symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n(term_vars a) ->
 Forall storage_resource(h(freeze s)) -> heap_meaning pred rho(h(freeze s))(wmem w)old -> subperm old(wperm w) ->
 wperm w(denote rho a) -> denote rho a<>0 -> wmem w(denote rho a)=Some(T,Some value) ->
 exists rho' path, agrees_below n rho rho' /\ In path(expand_refining_load check s a T n) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests path) /\
 models pred nl rho'(refining_state path)w /\ denote rho'(refining_value path)=value /\
 heap_meaning pred rho'(h(freeze(refining_state path)))(wmem w)(load_footprint old (denote rho a)).
Proof.
 intros Sound Model Bound Address Shape Heap Sub Own NZ Read.
 eapply exposed_load_exact; try eassumption.
 destruct (storage_address_dec rho (denote rho a) (h(freeze s))) as[Present|Absent]; [left; exact Present|right].
 intro Owned; destruct (@storage_heap_owns_cell pred rho (h(freeze s))(wmem w)old (denote rho a) Shape Heap Owned)
 as[b[U[contents[Member Equal]]]]; exact(Absent b U contents Member Equal).
Qed.

Definition exact_load_run pred nl rho check s w a T n value old :=
 exists rho' path, agrees_below n rho rho' /\ In path(expand_refining_load check s a T n) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests path) /\
 models pred nl rho'(refining_state path)w /\ denote rho'(refining_value path)=value /\
 heap_meaning pred rho'(h(freeze(refining_state path)))(wmem w)(load_footprint old (denote rho a)).
Theorem exact_load_checker_and_origin_independent pred nl rho check1 check2 s w a T n1 n2 value old :
 symcheck_sound check1 -> symcheck_sound check2 -> models pred nl rho s w ->
 bounded_state n1 s -> bounded_state n2 s -> below n1(term_vars a) -> below n2(term_vars a) ->
 heap_meaning pred rho(h(freeze s))(wmem w)old -> subperm old(wperm w) ->
 wperm w(denote rho a) -> denote rho a<>0 -> wmem w(denote rho a)=Some(T,Some value) ->
 load_address_exposed rho (h(freeze s)) old a ->
 exact_load_run pred nl rho check1 s w a T n1 value old /\
 exact_load_run pred nl rho check2 s w a T n2 value old.
Proof. intros; split; unfold exact_load_run; eapply exposed_load_exact; eassumption. Qed.

Lemma load_footprint_existing old address :old address -> forall x,load_footprint old address x <-> old x.
Proof. intros Owned x; unfold load_footprint; split; [intros [H|Eq]; [exact H|subst x; exact Owned]|auto]. Qed.
Lemma load_footprint_repeat old address x :
 load_footprint (load_footprint old address) address x <-> load_footprint old address x.
Proof. unfold load_footprint; tauto. Qed.
Lemma load_footprint_order old a b x :
 load_footprint (load_footprint old a) b x <-> load_footprint (load_footprint old b) a x.
Proof. unfold load_footprint; tauto. Qed.
