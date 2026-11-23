From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
  Expand ExpandProduce.
Import ListNotations.
Set Implicit Arguments.

(* Freeze one elaboration result as a quantified SL formula. Fresh read values
   are bound, never asserted as unbound constants. Both consumers and producers
   can use this SAME formula even when their current heaps differ. Selecting
   the canonical source/local context is a separate front-end obligation. *)
Fixpoint close_term start t := match t with
  | Lit v=>QFree(Lit v)
  | Sym x=>if Nat.ltb x start then QFree(Sym x) else QBound(x-start)
  | Unary op a=>QUnary op (close_term start a)
  | Binary op a b=>QBinary op (close_term start a) (close_term start b) end.
Definition env_valuation start (rho : valuation) (env : list nat) : valuation :=
  fun x=>if Nat.ltb x start then rho x else nth (x-start) env 0.
Lemma env_valuation_agrees start rho env : agrees_below start rho (env_valuation start rho env).
Proof. intros x H; unfold env_valuation; apply Nat.ltb_lt in H; rewrite H; reflexivity. Qed.
Lemma close_term_correct t : forall start rho env,
  below (start+length env)(term_vars t) ->
  eval_qterm rho env (close_term start t)=Some(denote(env_valuation start rho env)t).
Proof.
  induction t as [v|x|op a IH|op a IHa b IHb]; intros start rho env Bound; cbn in Bound |- *.
  - reflexivity.
  - change (eval_qterm rho env (if Nat.ltb x start then QFree(Sym x) else QBound(x-start)) =
      Some(env_valuation start rho env x)).
    unfold env_valuation; destruct (Nat.ltb x start) eqn:E; [reflexivity|].
    apply Nat.ltb_ge in E; apply nth_error_nth'; specialize(Bound x (or_introl eq_refl)); lia.
  - rewrite (IH start rho env Bound); reflexivity.
  - apply below_app in Bound as [Ba Bb]; rewrite (IHa start rho env Ba),(IHb start rho env Bb); reflexivity.
Qed.
Lemma close_terms_correct ts : forall start rho env,
  below(start+length env)(terms_vars ts) ->
  eval_qterms rho env (map(close_term start)ts)=Some(terms_denote(env_valuation start rho env)ts).
Proof.
  induction ts as [|t ts IH]; intros start rho env Bound; cbn in Bound |- *; [reflexivity|].
  apply below_app in Bound as [Bt Bs]; rewrite (close_term_correct t start rho env Bt),(IH start rho env Bs); reflexivity.
Qed.
Definition close_resource start r := match r with
  | Storage(Cell a T v)=>QAtom(QData(close_term start a) T (option_map(close_term start)v))
  | Predicate id ts=>QAtom(QPredicate id (map(close_term start)ts)) end.
Lemma close_resource_correct start pred rho env r m p :
  below(start+length env)(resource_vars r) ->
  formula_meaning pred rho env (close_resource start r) m p <->
  resource_meaning pred (env_valuation start rho env) r m p.
Proof.
  destruct r as [[a T [v|]]|id ts]; intro Bound; cbn in Bound |- *.
  - apply below_app in Bound as [Ba Bv]; rewrite (close_term_correct a start rho env Ba),(close_term_correct v start rho env Bv); reflexivity.
  - rewrite app_nil_r in Bound; rewrite (close_term_correct a start rho env Bound); reflexivity.
  - rewrite (close_terms_correct ts start rho env Bound); reflexivity.
Qed.
Definition nonzero_values vs := match vs with [v]=>v<>0 | _=>False end.
Fixpoint close_body start rs value := match rs with
  | []=>QAtom(QRelation nonzero_values [close_term start value])
  | r::rs=>QSep(close_resource start r)(close_body start rs value) end.
Lemma close_body_correct rs : forall start value pred rho env m p,
  below(start+length env)(flat_map resource_vars rs++term_vars value) ->
  formula_meaning pred rho env (close_body start rs value) m p <->
  heap_meaning pred (env_valuation start rho env) rs m p /\ denote(env_valuation start rho env)value<>0.
Proof.
  induction rs as [|r rs IH]; intros start value pred rho env m p Bound; cbn in Bound |- *.
  - rewrite (close_term_correct value start rho env Bound); cbn; unfold pure,emp; tauto.
  - rewrite <- app_assoc in Bound; apply below_app in Bound as [Br Btail].
    unfold sep; setoid_rewrite (close_resource_correct start pred rho env r m _ Br).
    setoid_rewrite (IH start value pred rho env m _ Btail).
    split.
    + intros [pr [ph [D [J [R [H V]]]]]]; split; [exists pr,ph; tauto|exact V].
    + intros [[pr [ph [D [J [R H]]]]] V]; exists pr,ph; tauto.
Qed.
Fixpoint bind_exists count f := match count with 0=>f | S count=>QExists(bind_exists count f) end.
Lemma bind_exists_elim count : forall pred rho tail f m p,
  formula_meaning pred rho tail (bind_exists count f) m p ->
  exists env, length env=count /\ formula_meaning pred rho (env++tail) f m p.
Proof.
  induction count as [|count IH]; intros pred rho tail f m p Meaning.
  - exists []; auto.
  - destruct Meaning as [v Meaning]; destruct (IH pred rho (v::tail) f m p Meaning) as [env [Len H]].
    exists (env++[v]); split; [rewrite length_app; cbn; lia|]. rewrite <- app_assoc; exact H.
Qed.
Lemma bind_exists_intro env : forall pred rho tail f m p,
  formula_meaning pred rho (env++tail) f m p ->
  formula_meaning pred rho tail (bind_exists(length env)f) m p.
Proof.
  induction env using rev_ind; intros pred rho tail f m p Meaning.
  - exact Meaning.
  - rewrite length_app; cbn; rewrite Nat.add_1_r; exists x.
    apply (IHenv pred rho (x::tail) f m p); rewrite <- app_assoc in Meaning; exact Meaning.
Qed.
Lemma bind_exists_meaning count pred rho f m p :
  formula_meaning pred rho [] (bind_exists count f) m p <->
  exists env, length env=count /\ formula_meaning pred rho env f m p.
Proof.
  split.
  - intro H; destruct (@bind_exists_elim count pred rho [] f m p H) as [env [L E]]; rewrite app_nil_r in E; exists env; auto.
  - intros [env [<- E]]; apply bind_exists_intro; rewrite app_nil_r; exact E.
Qed.
Lemma env_from_valuation start count rho rho' : agrees_below start rho rho' ->
  forall x, x<start+count -> env_valuation start rho (map rho'(seq start count)) x=rho' x.
Proof.
  intros Agree x Bound; unfold env_valuation; destruct (Nat.ltb x start) eqn:Less.
  - apply Nat.ltb_lt in Less; symmetry; apply Agree,Less.
  - apply Nat.ltb_ge in Less.
    assert (x-start<count) as Index by lia.
    assert (nth_error (map rho'(seq start count)) (x-start)=Some(rho' x)) as Value.
    { rewrite nth_error_map,nth_error_seq; apply Nat.ltb_lt in Index; rewrite Index; cbn.
      replace (start+(x-start)) with x by lia; reflexivity. }
    rewrite nth_error_nth' with (d:=0) in Value; [congruence|rewrite length_map,length_seq; exact Index].
Qed.
Definition closed_expansion start out := bind_exists(expanded_next out-start)
  (close_body start (expanded_delta out)(expanded_value out)).
Theorem closed_expansion_meaning pred rho start out m p :
  start<=expanded_next out ->
  below(expanded_next out)(flat_map resource_vars(expanded_delta out)++term_vars(expanded_value out)) ->
  formula_meaning pred rho [] (closed_expansion start out) m p <-> expanded_pure_meaning pred rho start out m p.
Proof.
  intros Le Bound; unfold closed_expansion; rewrite bind_exists_meaning; split.
  - intros [env [Len Meaning]].
    assert (start+length env=expanded_next out) as Size by lia.
    apply (close_body_correct (expanded_delta out) start (expanded_value out) pred rho env m p) in Meaning;
      [|rewrite Size; exact Bound].
    exists (env_valuation start rho env); split; [apply env_valuation_agrees|exact Meaning].
  - intros [rho' [Agree [Heap Truth]]]; exists (map rho'(seq start (expanded_next out-start))).
    split; [rewrite length_map,length_seq; reflexivity|].
    assert (start+length(map rho'(seq start(expanded_next out-start)))=expanded_next out) as Size.
    { rewrite length_map,length_seq; lia. }
    apply (close_body_correct (expanded_delta out) start (expanded_value out) pred rho _ m p);
      [rewrite Size; exact Bound|].
    assert (forall x, In x (flat_map resource_vars(expanded_delta out)++term_vars(expanded_value out)) ->
      env_valuation start rho (map rho'(seq start(expanded_next out-start))) x=rho' x) as A.
    { intros x H; apply env_from_valuation; [exact Agree|specialize(Bound x H); lia]. }
    split.
    + apply (@heap_agree pred _ rho' (expanded_delta out)); [intros x H; apply A,in_or_app; left; exact H|exact Heap].
    + rewrite (@term_agree _ rho' (expanded_value out)); [exact Truth|intros x H; apply A,in_or_app; right; exact H].
Qed.
