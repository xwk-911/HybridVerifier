From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
  PredicateConsume ResourceProduction ProductionBinders ProductionBounds Expand ControlExpansion FreshReadGuards.
Import ListNotations.
Set Implicit Arguments.

(* Unknown equality is a path split, not evidence of disjoint addresses.
   Each reuse alternative carries the equality needed to justify it. *)
Definition alias_guard a b := Binary(fun x y=>if Nat.eqb x y then 1 else 0)a b.
Lemma alias_guard_holds rho a b : denote rho(alias_guard a b)<>0 <->denote rho a=denote rho b.
Proof. unfold alias_guard; cbn; destruct(Nat.eqb(denote rho a)(denote rho b))eqn:E;
  [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; split; intros; try lia; assumption. Qed.
Fixpoint alias_candidates hs a T n := match hs with
  | []=>[]
  | Storage(Cell b U(Some v))::rest=>
      if Nat.eqb T U then PathExpansion(Expansion v n[])[alias_guard a b]::alias_candidates rest a T n
      else alias_candidates rest a T n
  | _::rest=>alias_candidates rest a T n end.
Definition expand_alias_load check s a T n := match expand_lookup check(pi(freeze s))a T(h(freeze s))with
  | Some v=>[PathExpansion(Expansion v n[])[]]
  | None=>alias_candidates(h(freeze s))a T n++[PathExpansion(Expansion(Sym n)(S n)[Storage(Cell a T(Some(Sym n)))])(fresh_guards(h(freeze s))a)] end.
Lemma alias_candidate_witness hs a T n p : In p(alias_candidates hs a T n) ->
  exists b v,In(Storage(Cell b T(Some v)))hs /\p=PathExpansion(Expansion v n[])[alias_guard a b].
Proof.
  induction hs as[|r hs IH]; cbn; intro Member; [contradiction|].
  destruct r as[[b U[v|]]|id ts]; cbn in Member.
  - destruct(Nat.eqb T U)eqn:Ty.
    + apply Nat.eqb_eq in Ty; subst U; destruct Member as[<-|Member].
      * exists b,v; auto.
      * destruct(IH Member)as[c[u[In Eq]]]; exists c,u; auto.
    + destruct(IH Member)as[c[u[In Eq]]]; exists c,u; auto.
  - destruct(IH Member)as[c[u[In Eq]]]; exists c,u; auto.
  - destruct(IH Member)as[c[u[In Eq]]]; exists c,u; auto.
Qed.
Lemma alias_candidate_member hs a b T v n : In(Storage(Cell b T(Some v)))hs ->
  In(PathExpansion(Expansion v n[])[alias_guard a b])(alias_candidates hs a T n).
Proof.
  induction hs as[|r hs IH]; cbn; intro Member; [contradiction|]. destruct Member as[->|Member].
  - rewrite Nat.eqb_refl; left; reflexivity.
  - destruct r as[[c U[u|]]|id ts]; cbn; try(apply IH; exact Member).
    destruct(Nat.eqb T U); [right|]; apply IH; exact Member.
Qed.
Lemma alias_candidate_correct pred nl rho s w a T n p :
  In p(alias_candidates(h(freeze s))a T n) ->path_holds rho p ->
  models pred nl rho(expanded_state s(path_out p))w ->
  models_cell rho(wmem w)(wperm w)(Cell a T(Some(expanded_value(path_out p)))).
Proof.
  intros Member Tests Model; destruct(@alias_candidate_witness _ a T n p Member)as[b[v[In ->]]].
  unfold expanded_state in Model; cbn in Model; rewrite add_resources_nil in Model.
  inversion Tests as[|t ts Guard Rest]; subst; apply alias_guard_holds in Guard.
  pose proof(@storage_holds_cell pred rho w(Cell b T(Some v))
    (@snapshot_resource_holds pred nl rho(freeze s)w(Storage(Cell b T(Some v)))Model(or_introl In)))as Cell.
  unfold models_cell,addr in *; cbn in *; rewrite Guard; exact Cell.
Qed.
Theorem expand_alias_load_correct pred nl rho check s w a T n p :
  symcheck_sound check ->In p(expand_alias_load check s a T n) ->path_holds rho p ->
  models pred nl rho(expanded_state s(path_out p))w ->
  models_cell rho(wmem w)(wperm w)(Cell a T(Some(expanded_value(path_out p)))).
Proof.
  intros Sound Member Tests Model; unfold expand_alias_load in Member.
  destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:Lookup.
  - destruct Member as[<-|[]]; unfold expanded_state in Model; cbn in Model; rewrite add_resources_nil in Model.
    eapply expand_lookup_sound; eassumption.
  - apply in_app_iff in Member as[Reuse|[<-|[]]]; [eapply alias_candidate_correct; eassumption|].
    apply(@storage_holds_cell pred rho w(Cell a T(Some(Sym n)))).
    eapply snapshot_resource_holds; [exact Model|left; cbn; auto].
Qed.
Theorem expand_alias_load_bounded check s a T n p :
  bounded_state n s ->below n(term_vars a) ->In p(expand_alias_load check s a T n) ->
  n<=expanded_next(path_out p) /\bounded_state(expanded_next(path_out p))(expanded_state s(path_out p)) /\
  path_bounded(expanded_next(path_out p))p.
Proof.
  intros State Address Member; unfold expand_alias_load in Member.
  destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:Lookup.
  - destruct Member as[<-|[]]; cbn; split; [lia|]. split.
    + unfold expanded_state; cbn; rewrite add_resources_nil; exact State.
    + split; [eapply expand_lookup_bounded; eassumption|intros x H; contradiction].
  - apply in_app_iff in Member as[Reuse|[<-|[]]].
    + destruct(@alias_candidate_witness _ a T n p Reuse)as[b[v[In ->]]].
      pose proof(@below_flat_member resource resource_vars n(h(freeze s))_(bound_h State)In)as Bound.
      cbn in Bound; apply below_app in Bound as[Bb Bv].
      cbn; split; [lia|]. split.
      * unfold expanded_state; cbn; rewrite add_resources_nil; exact State.
      * split; [exact Bv|]. unfold alias_guard; cbn; rewrite app_nil_r; apply below_app; auto.
    + pose proof(@expand_load_bounded check s a T n State Address)as Bound.
      unfold expand_load in Bound; rewrite Lookup in Bound; destruct Bound as[Le[Bs Bv]].
      split; [exact Le|]. split; [exact Bs|]. split; [exact Bv|].
      apply fresh_guards_bounded.
      * apply(@below_mono n(S n)); [lia|apply bound_h; exact State].
      * apply(@below_mono n(S n)); [lia|exact Address].
Qed.

(* Every concretely matching initialized cached cell has an available branch,
   even when the symbolic solver cannot prove the address equality. *)
Theorem expand_alias_load_cached_complete pred nl rho check s w a b T value n :
  symcheck_sound check ->models pred nl rho s w ->
  In(Storage(Cell b T(Some value)))(h(freeze s)) ->denote rho a=denote rho b ->
  exists p,In p(expand_alias_load check s a T n) /\path_holds rho p /\
    expanded_state s(path_out p)=s /\expanded_next(path_out p)=n /\
    denote rho(expanded_value(path_out p))=denote rho value.
Proof.
  intros Sound Model Member Equal; unfold expand_alias_load.
  destruct(expand_lookup check(pi(freeze s))a T(h(freeze s)))as[v|]eqn:Lookup.
  - pose proof(@expand_lookup_sound pred nl rho check s w a T v Sound Model Lookup)as[Own[NZ Value]].
    pose proof(@storage_holds_cell pred rho w(Cell b T(Some value))
      (@snapshot_resource_holds pred nl rho(freeze s)w(Storage(Cell b T(Some value)))Model(or_introl Member)))as[Own'[NZ' Value']].
    exists(PathExpansion(Expansion v n[])[]); split; [left; reflexivity|]. split; [constructor|].
    split; [unfold expanded_state; cbn; apply add_resources_nil|]. split; [reflexivity|].
    cbn in Value,Value'; unfold addr in Value,Value'; cbn in Value,Value'; rewrite Equal in Value; cbn; congruence.
  - exists(PathExpansion(Expansion value n[])[alias_guard a b]); split.
    + apply in_or_app; left; apply alias_candidate_member,Member.
    + split; [constructor; [apply alias_guard_holds,Equal|constructor]|].
      split; [unfold expanded_state; cbn; apply add_resources_nil|]. split; reflexivity.
Qed.

(* The other case constructs a fresh branch from an actually readable cell
   outside the old ordinary footprint; no compiled formula is assumed. *)
Theorem expand_alias_load_fresh_complete pred nl rho check s w a T n value po :
  models pred nl rho s w ->bounded_state n s ->below n(term_vars a) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  expand_lookup check(pi(freeze s))a T(h(freeze s))=None ->
  wperm w(denote rho a) ->denote rho a<>0 ->wmem w(denote rho a)=Some(T,Some value) ->~po(denote rho a) ->
  exists rho' p pc,agrees_below n rho rho' /\In p(expand_alias_load check s a T n) /\path_holds rho' p /\
    heap_meaning pred rho'(expanded_delta(path_out p))(wmem w)pc /\subperm pc(wperm w) /\disjoint pc po /\
    models pred nl rho'(expanded_state s(path_out p))w /\denote rho'(expanded_value(path_out p))=value.
Proof.
  intros Model State Address Heap Subo Lookup Own NZ Memory Separate.
  set(rho':=assign_symbol rho n value).
  assert(agrees_below n rho rho')as Agree.
  { intros x Lt; unfold rho',assign_symbol; destruct(Nat.eq_dec x n); subst; [lia|reflexivity]. }
  assert(denote rho' a=denote rho a)as Addr by exact(@term_below_agree n rho rho' a Address Agree).
  assert(rho' n=value)as Val by(unfold rho',assign_symbol; destruct(Nat.eq_dec n n); congruence).
  assert(models pred nl rho' s w)as Old.
  { apply(@snapshot_agree pred nl rho rho'(freeze s)w(bounded_agreement State Agree)); exact Model. }
  assert(heap_meaning pred rho'(h(freeze s))(wmem w)po)as OldHeap.
  { apply(@heap_agree pred rho rho'(h(freeze s))(bounded_agreement(bound_h State)Agree)); exact Heap. }
  set(pc:=fun x=>x=denote rho a).
  assert(heap_meaning pred rho'[Storage(Cell a T(Some(Sym n)))](wmem w)pc)as Delta.
  { exists pc,(fun _=>False); split; [intros x H F; contradiction|]. split; [intro x; tauto|].
    split; [|intros x F; contradiction]. cbn; rewrite Addr,Val; split; [exact NZ|]. split; [exact Memory|intro x; reflexivity]. }
  assert(subperm pc(wperm w))as Sub by(intros x ->; exact Own).
  assert(disjoint pc po)as Disj by(intros x ->; exact Separate).
  assert(Forall(fun t=>denote rho' t<>0)(fresh_guards(h(freeze s))a))as Guards.
  { apply(@fresh_guards_from_heap pred rho'(h(freeze s))(wmem w)po a OldHeap).
    rewrite Addr; exact Separate. }
  exists rho',(PathExpansion(Expansion(Sym n)(S n)[Storage(Cell a T(Some(Sym n)))])(fresh_guards(h(freeze s))a)),pc.
  split; [exact Agree|]. split; [unfold expand_alias_load; rewrite Lookup; apply in_or_app; right; left; reflexivity|].
  split; [exact Guards|]. split; [exact Delta|]. split; [exact Sub|]. split; [exact Disj|]. split; [|exact Val].
  apply produce_resources_sound; [exact Old|]. exists po,pc; tauto.
Qed.
