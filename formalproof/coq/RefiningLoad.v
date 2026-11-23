From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 PredicateConsume ResourceProduction ProductionBinders Expand ControlExpansion AliasLoad InitializedLoadCoverage.
Import ListNotations.
Set Implicit Arguments.

(* Enumerate replacements, never append another owner of the same cell. *)
Fixpoint unknown_load_candidates (hs:list resource) (T:nat) (v:term)
 : list(term*list resource) := match hs with
 |[]=>[]
 |r::rest=>
   (match r with Storage(Cell b U None)=>
     if Nat.eqb T U then [(b,Storage(Cell b U(Some v))::rest)] else []
    |_=>[] end) ++
   map(fun entry=>(fst entry,r::snd entry))(unknown_load_candidates rest T v)
 end.
Lemma unknown_candidate_witness hs T v b out :
 In(b,out)(unknown_load_candidates hs T v) ->
 exists prefix suffix,hs=prefix++Storage(Cell b T None)::suffix /\
 out=prefix++Storage(Cell b T(Some v))::suffix.
Proof.
 revert out; induction hs as[|r rest IH]; intros out Member; cbn in Member; [contradiction|].
 apply in_app_iff in Member as[Head|Tail].
 - destruct r as[[a U[u|]]|id args]; try contradiction.
   destruct(Nat.eqb T U)eqn:Ty; [|contradiction].
   apply Nat.eqb_eq in Ty; subst U. destruct Head as[Eq|[]]; inversion Eq; subst.
   exists [],rest; auto.
 - apply in_map_iff in Tail as[[a hs'][Eq Member]]; cbn in Eq; inversion Eq; subst.
   destruct(IH hs' Member)as[prefix[suffix[Old New]]].
   exists(r::prefix),suffix; cbn; split; congruence.
Qed.
Lemma unknown_candidate_member prefix suffix b T v :
 In(b,prefix++Storage(Cell b T(Some v))::suffix)
   (unknown_load_candidates(prefix++Storage(Cell b T None)::suffix)T v).
Proof.
 induction prefix as[|r prefix IH]; cbn.
 - rewrite Nat.eqb_refl; left; reflexivity.
 - apply in_or_app; right. change(In((fun entry:term*list resource=>(fst entry,r::snd entry))
    (b,prefix++Storage(Cell b T(Some v))::suffix))
    (map(fun entry:term*list resource=>(fst entry,r::snd entry))
     (unknown_load_candidates(prefix++Storage(Cell b T None)::suffix)T v))).
   apply in_map,IH.
Qed.
Lemma heap_replace_resource pred rho prefix suffix old new m po :
 (forall p,resource_meaning pred rho old m p ->resource_meaning pred rho new m p) ->
 heap_meaning pred rho(prefix++old::suffix)m po ->heap_meaning pred rho(prefix++new::suffix)m po.
Proof.
 intros Replace; revert po; induction prefix as[|r prefix IH]; intros po Heap; cbn in *;
 destruct Heap as[pr[ph[D[J[R H]]]]].
 all: exists pr,ph; split; [exact D|]; split; [exact J|]; split.
 - apply Replace,R.
 - exact H.
 - exact R.
 - apply IH,H.
Qed.
Lemma unknown_candidate_refine pred rho hs T v b out m po :
 In(b,out)(unknown_load_candidates hs T v) ->
 m(denote rho b)=Some(T,Some(denote rho v)) ->
 heap_meaning pred rho hs m po ->heap_meaning pred rho out m po.
Proof.
 intros Member Read Heap; destruct(@unknown_candidate_witness hs T v b out Member)as[pre[post[-> ->]]].
 eapply heap_replace_resource; [|exact Heap].
 intros p[N[Old Foot]]; split; [exact N|]. split; assumption.
Qed.
Lemma unknown_candidate_forget pred rho hs T v b out m po :
 In(b,out)(unknown_load_candidates hs T v) ->
 heap_meaning pred rho out m po ->heap_meaning pred rho hs m po.
Proof.
 intros Member Heap; destruct(@unknown_candidate_witness hs T v b out Member)as[pre[post[-> ->]]].
 eapply heap_replace_resource; [|exact Heap].
 intros p[N[Read Foot]]; split; [exact N|]. split; [exists(Some(denote rho v)); exact Read|exact Foot].
Qed.
Lemma unknown_candidate_contains hs T v b out :
 In(b,out)(unknown_load_candidates hs T v) ->In(Storage(Cell b T(Some v)))out.
Proof.
 intro Member; destruct(@unknown_candidate_witness hs T v b out Member)as[pre[post[Old ->]]].
 apply in_or_app; right; left; reflexivity.
Qed.
Record refining_load_path := RefiningLoadPath {
 refining_state:state; refining_value:term; refining_next:nat; refining_tests:list term }.
Definition old_load_path s p := RefiningLoadPath(expanded_state s(path_out p))
 (expanded_value(path_out p))(expanded_next(path_out p))(path_tests p).
Definition unknown_load_path s a n (entry:term*list resource) :=
 RefiningLoadPath(with_heaps s(snd entry)(hopt(freeze s)))(Sym n)(S n)[alias_guard a(fst entry)].
Definition expand_refining_load check s a T n :=
 map(old_load_path s)(expand_alias_load check s a T n) ++
 map(unknown_load_path s a n)(unknown_load_candidates(h(freeze s))T(Sym n)).
Theorem refining_load_correct pred nl rho check s w a T n p :
 symcheck_sound check ->In p(expand_refining_load check s a T n) ->
 Forall(fun t=>denote rho t<>0)(refining_tests p) ->models pred nl rho(refining_state p)w ->
 models_cell rho(wmem w)(wperm w)(Cell a T(Some(refining_value p))).
Proof.
 intros Sound Member Tests Model; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]]; eapply expand_alias_load_correct; eassumption.
 - apply in_map_iff in New as[[b hs][<- Member]]; cbn in Tests,Model|-*.
   inversion Tests as[|t ts Equal Rest]; subst; apply alias_guard_holds in Equal.
   pose proof(@storage_holds_cell pred rho w(Cell b T(Some(Sym n)))
    (@snapshot_resource_holds pred nl rho(freeze(with_heaps s hs(hopt(freeze s))))w
      (Storage(Cell b T(Some(Sym n))))Model(or_introl(@unknown_candidate_contains _ T(Sym n)b hs Member))))as Cell.
   unfold models_cell,addr in *; cbn in *; rewrite Equal; exact Cell.
Qed.

Theorem unknown_load_coverage pred nl rho s w a b T n value po :
 models pred nl rho s w ->bounded_state n s ->below n(term_vars a) ->
 In(Storage(Cell b T None))(h(freeze s)) ->denote rho a=denote rho b ->
 heap_meaning pred rho(h(freeze s))(wmem w)po ->
 wmem w(denote rho a)=Some(T,Some value) ->
 exists rho' hs,agrees_below n rho rho' /\
 In(b,hs)(unknown_load_candidates(h(freeze s))T(Sym n)) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests(unknown_load_path s a n(b,hs))) /\
 heap_meaning pred rho' hs(wmem w)po /\models pred nl rho'(refining_state(unknown_load_path s a n(b,hs)))w /\
 denote rho'(refining_value(unknown_load_path s a n(b,hs)))=value.
Proof.
 intros Model Bound Address Member Equal Heap Read.
 apply in_split in Member as[pre[post Eq]].
 set(rho':=assign_symbol rho n value).
 assert(agrees_below n rho rho')as Agree.
 { intros x Lt; unfold rho',assign_symbol; destruct(Nat.eq_dec x n); subst; [lia|reflexivity]. }
 assert(denote rho' a=denote rho a)as Addr by exact(@term_below_agree n rho rho' a Address Agree).
 assert(below n(term_vars b))as Bb.
 { pose proof(bound_h Bound)as H; rewrite Eq,flat_map_app in H; apply below_app in H as[_ H].
   cbn in H; apply below_app in H as[H _]; rewrite app_nil_r in H; exact H. }
 assert(denote rho' b=denote rho b)as Base by exact(@term_below_agree n rho rho' b Bb Agree).
 assert(rho' n=value)as Value by(unfold rho',assign_symbol; destruct(Nat.eq_dec n n); congruence).
 set(hs:=pre++Storage(Cell b T(Some(Sym n)))::post).
 assert(In(b,hs)(unknown_load_candidates(h(freeze s))T(Sym n)))as Candidate.
 { rewrite Eq; apply unknown_candidate_member. }
 assert(heap_meaning pred rho' hs(wmem w)po)as Refined.
 { eapply unknown_candidate_refine; [exact Candidate|cbn; rewrite Base,Value,<-Equal; exact Read|].
   apply(@heap_agree pred rho rho'(h(freeze s))(bounded_agreement(bound_h Bound)Agree)); exact Heap. }
 assert(models pred nl rho' s w)as Old.
 { apply(@snapshot_agree pred nl rho rho'(freeze s)w(bounded_agreement Bound Agree)); exact Model. }
 exists rho',hs; split; [exact Agree|]. split; [exact Candidate|]. split.
 - constructor; [apply alias_guard_holds; cbn; congruence|constructor].
 - split; [exact Refined|]. split; [|exact Value].
   destruct Old as[OldHeap Rest]; split; [|exact Rest].
   destruct Model as[[p[Sub H]]Other].
   exists p; split; [exact Sub|].
   eapply unknown_candidate_refine; [exact Candidate|cbn; rewrite Base,Value,<-Equal; exact Read|].
   apply(@heap_agree pred rho rho'(h(freeze s))(bounded_agreement(bound_h Bound)Agree)); exact H.
Qed.

Definition storage_resource r := match r with Storage _=>True|Predicate _ _=>False end.
Lemma storage_heap_owns_cell pred rho hs m po a :
 Forall storage_resource hs ->heap_meaning pred rho hs m po ->po a ->
 exists b T v,In(Storage(Cell b T v))hs /\denote rho b=a.
Proof.
 intros Shape; revert po; induction Shape as[|r hs R Rs IH]; intros po Heap Own.
 - exact(False_ind _ (Heap a Own)).
 - destruct Heap as[pr[ph[D[J[Cell Rest]]]]]; apply J in Own as[Own|Own].
   + destruct r as[[b T v]|id args]; [|contradiction].
     exists b,T,v; split; [left; reflexivity|].
     destruct v; destruct Cell as[N[V Foot]]; symmetry; apply Foot,Own.
   + destruct(IH ph Rest Own)as[b[T[v[Member Equal]]]]; exists b,T,v; split; [right; exact Member|exact Equal].
Qed.
Lemma storage_address_dec rho a hs :
 (exists b T v,In(Storage(Cell b T v))hs /\denote rho b=a) \/
 (forall b T v,In(Storage(Cell b T v))hs ->denote rho b<>a).
Proof.
 induction hs as[|r hs IH].
 - right; intros b T v Member; contradiction.
 - destruct IH as[[b[T[v[Member Equal]]]]|Absent].
   + left; exists b,T,v; split; [right; exact Member|exact Equal].
   + destruct r as[[b T v]|id args].
     * destruct(Nat.eq_dec(denote rho b)a)as[Equal|Different].
       -- left; exists b,T,v; split; [left; reflexivity|exact Equal].
       -- right; intros c U u[Eq|Member]; [inversion Eq; subst; exact Different|exact(Absent c U u Member)].
     * right; intros c U u[Eq|Member]; [discriminate|exact(Absent c U u Member)].
Qed.
Theorem storage_load_coverage pred nl rho check s w a T n value po :
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(term_vars a) ->
 Forall storage_resource(h(freeze s)) ->heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 wperm w(denote rho a) ->denote rho a<>0 ->wmem w(denote rho a)=Some(T,Some value) ->
 exists rho' p,agrees_below n rho rho' /\In p(expand_refining_load check s a T n) /\
 Forall(fun t=>denote rho' t<>0)(refining_tests p) /\models pred nl rho'(refining_state p)w /\
 denote rho'(refining_value p)=value.
Proof.
 intros Sound Model Bound Address Shape Heap Sub Own NZ Read.
 destruct(storage_address_dec rho(denote rho a)(h(freeze s)))as[[b[U[v[Member Equal]]]]|Absent].
 - pose proof(@storage_holds_cell pred rho w(Cell b U v)
    (@snapshot_resource_holds pred nl rho(freeze s)w(Storage(Cell b U v))Model(or_introl Member)))as[_[_ Stored]].
   destruct v as[v|]; cbn in Stored; unfold addr in Stored; cbn in Stored; rewrite Equal in Stored.
   + assert(U=T /\denote rho v=value)as[-> Value]by(split; congruence).
     destruct(@expand_alias_load_cached_complete pred nl rho check s w a b T v n Sound Model Member(eq_sym Equal))
      as[p[In[Tests[Same[Next Val]]]]].
     exists rho,(old_load_path s p); split; [intros x Lt; reflexivity|]. split.
     * apply in_or_app; left; apply in_map,In.
     * split; [exact Tests|]. split; [cbn; rewrite Same; exact Model|cbn; congruence].
   + destruct Stored as[u Stored]; assert(U=T)by congruence; subst U.
     destruct(@unknown_load_coverage pred nl rho s w a b T n value po Model Bound Address Member(eq_sym Equal)Heap Read)
      as[rho'[hs[Agree[In[Tests[Refined[Out Value]]]]]]].
     exists rho',(unknown_load_path s a n(b,hs)); split; [exact Agree|]. split.
     * apply in_or_app; right; apply in_map,In.
     * auto.
 - assert(~po(denote rho a))as Separate.
   { intro In; destruct(@storage_heap_owns_cell pred rho(h(freeze s))(wmem w)po(denote rho a)Shape Heap In)
      as[b[U[v[Member Equal]]]]; exact(Absent b U v Member Equal). }
   assert(expand_lookup check(pi(freeze s))a T(h(freeze s))=None)as Lookup.
   { destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:L; [|reflexivity].
     destruct(@expand_lookup_witness check(pi(freeze s))a T(h(freeze s))v L)as[b[Member[Base|Checked]]].
     - exfalso; apply(Absent b T(Some v)Member); symmetry; apply base_same_sound,Base.
     - exfalso; apply(Absent b T(Some v)Member); symmetry.
       exact(Sound _ _ Checked rho(proj1(proj2(proj2(proj2 Model))))). }
   destruct(@expand_alias_load_fresh_complete pred nl rho check s w a T n value po
    Model Bound Address Heap Sub Lookup Own NZ Read Separate)as[rho'[p[pc[Agree[In[Tests[Delta[Subc[Sep[Out Value]]]]]]]]]].
   exists rho',(old_load_path s p); split; [exact Agree|]. split.
   + apply in_or_app; left; apply in_map,In.
   + auto.
Qed.

Lemma unknown_candidate_vars hs T v b out x :
 In(b,out)(unknown_load_candidates hs T v) ->
 In x(flat_map resource_vars out) ->In x(flat_map resource_vars hs) \/In x(term_vars v).
Proof.
 intros Member Vars; destruct(@unknown_candidate_witness hs T v b out Member)as[pre[post[-> Eq]]].
 rewrite Eq in Vars; rewrite !flat_map_app in *; cbn in *.
 repeat rewrite in_app_iff in *; tauto.
Qed.
Theorem refining_load_bounded check s a T n p :
 bounded_state n s ->below n(term_vars a) ->In p(expand_refining_load check s a T n) ->
 n<=refining_next p /\bounded_state(refining_next p)(refining_state p) /\
 below(refining_next p)(term_vars(refining_value p)) /\below(refining_next p)(terms_vars(refining_tests p)).
Proof.
 intros Bound Address Member; apply in_app_iff in Member as[Old|New].
 - apply in_map_iff in Old as[q[<- Member]]; exact(@expand_alias_load_bounded check s a T n q Bound Address Member).
 - apply in_map_iff in New as[[b hs][<- Member]]; cbn; split; [lia|]. split.
   + unfold bounded_state,snapshot_vars; cbn; apply below_app; split.
     * intros x Vars; destruct(@unknown_candidate_vars _ T(Sym n)b hs x Member Vars)as[Old|Fresh].
       -- pose proof(bound_h Bound x Old); lia.
       -- cbn in Fresh; destruct Fresh as[<-|[]]; lia.
     * intros x Vars; assert(x<n)by(apply Bound; unfold snapshot_vars; apply in_or_app; right; exact Vars); lia.
   + split; [intros x[<-|[]]; lia|].
     unfold terms_vars; cbn; rewrite app_nil_r; apply below_app; split.
     * eapply below_mono with(n:=n); [lia|exact Address].
     * destruct(@unknown_candidate_witness _ T(Sym n)b hs Member)as[pre[post[Eq Out]]].
       assert(In(Storage(Cell b T None))(h(freeze s)))as InOld by(rewrite Eq; apply in_or_app; right; left; reflexivity).
       pose proof(@below_flat_member resource resource_vars n(h(freeze s))_(bound_h Bound)InOld)as Bb.
       cbn in Bb; rewrite app_nil_r in Bb; eapply below_mono with(n:=n); [lia|exact Bb].
Qed.
