From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
  PredicateConsume ResourceProduction ProductionBounds.
Import ListNotations.
Set Implicit Arguments.

(* QCP elaboration for straight expressions. Ordinary storage is reused;
   a missing initialized value creates a fresh ordinary resource, never a
   permission justified merely by isHybrid or by an optimistic cache. *)
Definition base_same a b := match a,b with
  | Lit x,Lit y | Sym x,Sym y => Nat.eqb x y | _,_ => false end.
Lemma base_same_sound rho a b : base_same a b = true -> denote rho a = denote rho b.
Proof. destruct a,b; cbn; try discriminate; intro H; apply Nat.eqb_eq in H; subst; reflexivity. Qed.
Fixpoint expand_lookup (check : symcheck) ps a T hs : option term := match hs with
  | [] => None
  | Storage (Cell b U (Some v))::rest =>
      if Nat.eqb T U && (base_same a b || check ps (sprop_eq a b)) then Some v
      else expand_lookup check ps a T rest
  | _::rest => expand_lookup check ps a T rest end.
Lemma expand_lookup_witness check ps a T hs v : expand_lookup check ps a T hs = Some v ->
  exists b, In (Storage (Cell b T (Some v))) hs /\
    (base_same a b = true \/ check ps (sprop_eq a b) = true).
Proof.
  induction hs as [|r hs IH]; cbn; intro H; [discriminate|].
  destruct r as [[b U [t|]]|id ts]; cbn in H.
  - destruct (Nat.eqb T U && (base_same a b || check ps (sprop_eq a b))) eqn:C.
    + apply andb_true_iff in C as [Ty C]; apply Nat.eqb_eq in Ty; subst U.
      inversion H; subst; exists b; split; [auto|apply orb_true_iff; exact C].
    + destruct (IH H) as [d [D Eq]]; exists d; auto.
  - destruct (IH H) as [d [D Eq]]; exists d; auto.
  - destruct (IH H) as [d [D Eq]]; exists d; auto.
Qed.
Lemma expand_lookup_sound pred nl rho check s w a T v :
  symcheck_sound check -> models pred nl rho s w ->
  expand_lookup check (pi (freeze s)) a T (h (freeze s)) = Some v ->
  models_cell rho (wmem w) (wperm w) (Cell a T (Some v)).
Proof.
  intros Sound Model Found; destruct (@expand_lookup_witness check (pi (freeze s)) a T (h (freeze s)) v Found)
    as [b [Member Eq]].
  pose proof (@snapshot_resource_holds pred nl rho (freeze s) w _ Model (or_introl Member)) as Resource.
  pose proof (@storage_holds_cell pred rho w _ Resource) as Cell.
  assert (denote rho a = denote rho b) as Equal.
  { destruct Eq as [Base|Checked]; [apply base_same_sound; exact Base|].
    exact (Sound _ _ Checked rho (proj1 (proj2 (proj2 (proj2 Model))))). }
  unfold models_cell,addr in *; cbn in *; rewrite Equal; exact Cell.
Qed.
Lemma expand_lookup_bounded n check s a T v : bounded_state n s ->
  expand_lookup check (pi (freeze s)) a T (h (freeze s)) = Some v -> below n (term_vars v).
Proof.
  intros B Found; destruct (@expand_lookup_witness check (pi (freeze s)) a T (h (freeze s)) v Found)
    as [b [Member _]].
  pose proof (@below_flat_member resource resource_vars n (h (freeze s)) _ (bound_h B) Member) as R.
  cbn in R; apply below_app in R; tauto.
Qed.
Record expansion := Expansion { expanded_value : term; expanded_next : nat;
  expanded_delta : list resource }.
Definition expanded_state s a := add_resources s (expanded_delta a).
Definition expand_load check s a T n :=
  match expand_lookup check (pi (freeze s)) a T (h (freeze s)) with
  | Some v => Expansion v n []
  | None => Expansion (Sym n) (S n) [Storage (Cell a T (Some (Sym n)))] end.
Fixpoint expand_expr check s e n : option expansion := match e with
  | EValue t => Some (Expansion t n [])
  | ELocal x T => match get_local x (gamma (freeze s)) with
      Some a => Some (expand_load check s a T n) | None => None end
  | ERead e T => match expand_expr check s e n with
      Some a => let r := expand_load check (expanded_state s a) (expanded_value a) T (expanded_next a) in
        Some (Expansion (expanded_value r) (expanded_next r) (expanded_delta r ++ expanded_delta a))
      | None => None end
  | EUnary op e => match expand_expr check s e n with
      Some a => Some (Expansion (Unary op (expanded_value a)) (expanded_next a) (expanded_delta a))
      | None => None end
  | EBinary op a b => match expand_expr check s a n with
      Some a => match expand_expr check (expanded_state s a) b (expanded_next a) with
        Some b => Some (Expansion (Binary op (expanded_value a) (expanded_value b))
          (expanded_next b) (expanded_delta b ++ expanded_delta a))
        | None => None end | None => None end end.
Lemma add_resources_nil s : add_resources s [] = s.
Proof. destruct s as [[b ns hs os gs ps] vs]; reflexivity. Qed.
Lemma add_resources_compose s rs ts : add_resources (add_resources s rs) ts = add_resources s (ts++rs).
Proof. destruct s as [[b ns hs os gs ps] vs]; unfold add_resources,with_heaps; cbn; rewrite app_assoc; reflexivity. Qed.
Lemma heap_suffix_holds pred rho rs hs w : holds_in (heap_meaning pred rho (rs++hs)) w ->
  holds_in (heap_meaning pred rho hs) w.
Proof.
  induction rs as [|r rs IH]; cbn; [auto|]. intro H; apply IH.
  eapply holds_in_sep_right; exact H.
Qed.
Lemma models_added_inv pred nl rho s w rs : models pred nl rho (add_resources s rs) w -> models pred nl rho s w.
Proof.
  intros [H [O [G [P N]]]]; split; [|tauto]. eapply heap_suffix_holds; exact H.
Qed.
Lemma expand_load_correct pred nl rho check s w a T n :
  symcheck_sound check -> models pred nl rho (expanded_state s (expand_load check s a T n)) w ->
  models_cell rho (wmem w) (wperm w) (Cell a T (Some (expanded_value (expand_load check s a T n)))).
Proof.
  intros Sound; unfold expand_load; destruct (expand_lookup check (pi (freeze s)) a T (h (freeze s))) as [v|] eqn:L; cbn.
  - unfold expanded_state; cbn; rewrite add_resources_nil; intro Model.
    eapply expand_lookup_sound; eauto.
  - intro Model. apply (@storage_holds_cell pred rho w (Cell a T (Some (Sym n)))) .
    eapply snapshot_resource_holds; [exact Model|]. left; cbn; auto.
Qed.
Theorem expand_expr_correct e : forall pred nl rho check s w n out,
  symcheck_sound check -> expand_expr check s e n = Some out ->
  models pred nl rho (expanded_state s out) w ->
  evaluates rho w e (denote rho (expanded_value out)).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb];
    intros pred nl rho check s w n out Sound Run Model; cbn in Run.
  - inversion Run; subst; constructor.
  - destruct (get_local x (gamma (freeze s))) as [a|] eqn:Get; [|discriminate].
    inversion Run; subst. pose proof (@expand_load_correct pred nl rho check s w a T n Sound Model) as Cell.
    destruct Cell as [Own [Nonzero Value]].
    eapply Eval_local; [|exact Own|exact Nonzero|exact Value].
    apply (@get_local_sound rho (gamma (freeze s)) (wenv w) x a); [|exact Get].
    exact (proj1 (proj2 (proj2 Model))).
  - destruct (expand_expr check s e n) as [a|] eqn:A; [|discriminate].
    inversion Run; subst; cbn in Model |- *.
    change (models pred nl rho (add_resources s
      (expanded_delta (expand_load check (expanded_state s a) (expanded_value a) T (expanded_next a)) ++ expanded_delta a)) w) in Model.
    rewrite <- add_resources_compose in Model.
    pose proof (@expand_load_correct pred nl rho check (expanded_state s a) w
      (expanded_value a) T (expanded_next a) Sound Model) as Cell.
    destruct Cell as [Own [Nonzero Value]]. econstructor; [|exact Own|exact Nonzero|exact Value].
    eapply IH; [exact Sound|exact A|]. eapply models_added_inv; exact Model.
  - destruct (expand_expr check s e n) as [a|] eqn:A; [|discriminate].
    inversion Run; subst; cbn. constructor; eapply IH; eauto.
  - destruct (expand_expr check s a n) as [aa|] eqn:A; [|discriminate].
    destruct (expand_expr check (expanded_state s aa) b (expanded_next aa)) as [ab|] eqn:B; [|discriminate].
    inversion Run; subst; cbn.
    change (models pred nl rho (add_resources s (expanded_delta ab++expanded_delta aa)) w) in Model.
    rewrite <- add_resources_compose in Model. constructor.
    + eapply IHa; [exact Sound|exact A|]. eapply models_added_inv; exact Model.
    + eapply IHb; eauto.
Qed.
Lemma expand_load_bounded check s a T n : bounded_state n s -> below n (term_vars a) ->
  n <= expanded_next (expand_load check s a T n) /\
  bounded_state (expanded_next (expand_load check s a T n)) (expanded_state s (expand_load check s a T n)) /\
  below (expanded_next (expand_load check s a T n)) (term_vars (expanded_value (expand_load check s a T n))).
Proof.
  intros Bs Ba; unfold expand_load; destruct (expand_lookup check (pi (freeze s)) a T (h (freeze s))) as [v|] eqn:L; cbn.
  - unfold expanded_state; cbn; rewrite add_resources_nil. split; [lia|]. split; [exact Bs|].
    eapply expand_lookup_bounded; [exact Bs|exact L].
  - assert (below (S n) (term_vars (Sym n))) as Bn by (intros x [<-|[]]; lia).
    split; [lia|]. split; [|exact Bn]. apply produce_chunk_bounded.
    + eapply below_mono with (n:=n); [lia|exact Bs].
    + cbn; apply below_app; split; [eapply below_mono with (n:=n); [lia|exact Ba]|exact Bn].
Qed.
Theorem expand_expr_bounded e : forall check s n out,
  bounded_state n s -> below n (expr_vars e) -> expand_expr check s e n = Some out ->
  n <= expanded_next out /\ bounded_state (expanded_next out) (expanded_state s out) /\
  below (expanded_next out) (term_vars (expanded_value out)).
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb]; intros check s n out Bs Be Run; cbn in Run,Be.
  - inversion Run; subst; unfold expanded_state; cbn; rewrite add_resources_nil; auto.
  - destruct (get_local x (gamma (freeze s))) as [a|] eqn:Get; [|discriminate].
    inversion Run; subst; apply expand_load_bounded; [exact Bs|eapply get_local_bounded; eauto].
  - destruct (expand_expr check s e n) as [a|] eqn:A; [|discriminate].
    inversion Run; subst; cbn.
    destruct (IH _ _ _ _ Bs Be A) as [Le [Bsa Bva]].
    destruct (@expand_load_bounded check (expanded_state s a) (expanded_value a) T (expanded_next a) Bsa Bva)
      as [Le' [Bs' Bv']]. split; [lia|]. split; [|exact Bv'].
    unfold expanded_state in *; cbn; rewrite <- add_resources_compose; exact Bs'.
  - destruct (expand_expr check s e n) as [a|] eqn:A; [|discriminate].
    inversion Run; subst; cbn; exact (IH _ _ _ _ Bs Be A).
  - apply below_app in Be as [Ba Bb].
    destruct (expand_expr check s a n) as [aa|] eqn:A; [|discriminate].
    destruct (expand_expr check (expanded_state s aa) b (expanded_next aa)) as [ab|] eqn:B; [|discriminate].
    inversion Run; subst; cbn.
    destruct (IHa _ _ _ _ Bs Ba A) as [Le [Bsa Bva]].
    destruct (IHb _ _ _ _ Bsa (@below_mono n (expanded_next aa) _ Le Bb) B) as [Le' [Bsb Bvb]].
    split; [lia|]. split.
    + unfold expanded_state in *; cbn; rewrite <- add_resources_compose; exact Bsb.
    + apply below_app; split; [eapply below_mono; [exact Le'|exact Bva]|exact Bvb].
Qed.
