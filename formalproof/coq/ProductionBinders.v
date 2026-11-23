From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS
  PredicateConsume ConsumeSplit ConsumeFrame QuantifiedAssertions QuantifiedSupport ProduceCPS.
Import ListNotations.
Set Implicit Arguments.
Fixpoint production_vars f := match f with
  | ProdEmp => [] | ProdPure P => prop_vars P | ProdResource r => resource_vars r
  | ProdNL n body => terms_vars (nl_args n) ++ production_vars body
  | ProdSep a b | ProdOr a b => production_vars a ++ production_vars b
  | ProdIf t a b => term_vars t ++ production_vars a ++ production_vars b end.
Lemma production_agree f : forall pred nl rho rho' w p,
  agree_on (production_vars f) rho rho' ->
  production_meaning pred nl rho w f p <-> production_meaning pred nl rho' w f p.
Proof.
  induction f as [|P|r|n body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho rho' w p A; cbn in *; try reflexivity.
  - unfold pure; rewrite (prop_stable P A); reflexivity.
  - apply resource_agree; exact A.
  - apply agree_app in A as [An Ab]; unfold nl_holds.
    rewrite (@terms_agree rho rho' (nl_args n) An),(IH pred nl rho rho' w p Ab); reflexivity.
  - apply agree_app in A as [Aa Ab]; unfold sep.
    setoid_rewrite (IHa pred nl rho rho' w); [|exact Aa].
    setoid_rewrite (IHb pred nl rho rho' w); [reflexivity|exact Ab].
  - apply agree_app in A as [Aa Ab].
    rewrite (IHa pred nl rho rho' w p Aa),(IHb pred nl rho rho' w p Ab); reflexivity.
  - apply agree_app in A as [At A]; apply agree_app in A as [Aa Ab].
    rewrite (@term_agree rho rho' t At); destruct (Nat.eqb (denote rho' t) 0); [apply IHb|apply IHa]; assumption.
Qed.
Fixpoint produce_of_spine f := match f with
  | CEmp => ProdEmp | CPure P => ProdPure P | CResource r => ProdResource r
  | CSep a b => ProdSep (produce_of_spine a) (produce_of_spine b) end.
Lemma produce_of_spine_vars f : production_vars (produce_of_spine f) = spine_vars f.
Proof. induction f; cbn; congruence. Qed.
Lemma produce_of_spine_meaning f pred nl rho w p :
  production_meaning pred nl rho w (produce_of_spine f) p <-> spine_meaning pred rho f (wmem w) p.
Proof.
  revert p; induction f as [|P|r|a IHa b IHb]; intro p; cbn; try reflexivity.
  unfold sep; setoid_rewrite IHa; setoid_rewrite IHb; reflexivity.
Qed.

(* Allocate a distinct symbolic name for every existential binder. This pass
   does not select disjuncts, hoist conditions, or add a concrete witness fact.
   It reserves all names before any continuation can allocate further names. *)
Fixpoint prepare_production env f n : option (produce_formula * nat) := match f with
  | QEmp => Some (ProdEmp,n)
  | QAtom a => match resolve_atom env a with Some a => Some (produce_of_spine a,n) | None => None end
  | QSep a b => match prepare_production env a n with
      Some (a,n1) => match prepare_production env b n1 with Some (b,n2) => Some (ProdSep a b,n2) | None => None end | None => None end
  | QOr a b => match prepare_production env a n with
      Some (a,n1) => match prepare_production env b n1 with Some (b,n2) => Some (ProdOr a b,n2) | None => None end | None => None end
  | QExists body => prepare_production (Sym n::env) body (S n)
  | QIf t a b => match resolve_term env t,prepare_production env a n with
      Some t,Some (a,n1) => match prepare_production env b n1 with
        Some (b,n2) => Some (ProdIf t a b,n2) | None => None end | _,_ => None end end.
Lemma prepare_production_monotone f : forall env n out next,
  prepare_production env f n = Some (out,next) -> n <= next.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros env n out next E; cbn in E.
  - inversion E; lia.
  - destruct (resolve_atom env a); inversion E; lia.
  - destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; specialize (IHa _ _ _ _ A); specialize (IHb _ _ _ _ B); lia.
  - destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; specialize (IHa _ _ _ _ A); specialize (IHb _ _ _ _ B); lia.
  - specialize (IH _ _ _ _ E); lia.
  - destruct (resolve_term env t) as [t'|]; [|discriminate].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; specialize (IHa _ _ _ _ A); specialize (IHb _ _ _ _ B); lia.
Qed.
Theorem prepare_production_bounded f : forall env n out next,
  below n (terms_vars env) -> below n (qformula_vars f) ->
  prepare_production env f n = Some (out,next) -> below next (production_vars out).
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros env n out next Be Bf E; cbn in E,Bf.
  - inversion E; subst; intros x H; contradiction.
  - destruct (resolve_atom env a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst; rewrite produce_of_spine_vars; eapply resolve_atom_bounded; eauto.
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [eapply prepare_production_monotone; exact B|eapply IHa; eauto].
    + eapply (IHb env na fb next); [eapply below_mono; [exact (@prepare_production_monotone a env n fa na A)|exact Be]|eapply below_mono; [exact (@prepare_production_monotone a env n fa na A)|exact Bb]|exact B].
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [eapply prepare_production_monotone; exact B|eapply IHa; eauto].
    + eapply (IHb env na fb next); [eapply below_mono; [exact (@prepare_production_monotone a env n fa na A)|exact Be]|eapply below_mono; [exact (@prepare_production_monotone a env n fa na A)|exact Bb]|exact B].
  - eapply (IH (Sym n::env) (S n) out next); [|eapply below_mono with (n:=n); [lia|exact Bf]|exact E].
    intros x [<-|Hx]; [lia|specialize (Be x Hx); lia].
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    destruct (resolve_term env t) as [t'|] eqn:T; [|discriminate].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [|exact (@resolve_term_bounded t env n t' Be Bt T)].
      pose proof (@prepare_production_monotone a env n fa na A).
      pose proof (@prepare_production_monotone b env na fb next B); lia.
    + apply below_app; split.
      * eapply below_mono; [eapply prepare_production_monotone; exact B|eapply IHa; eauto].
      * eapply (IHb env na fb next); [eapply below_mono; [exact (@prepare_production_monotone a env n fa na A)|exact Be]|eapply below_mono; [exact (@prepare_production_monotone a env n fa na A)|exact Bb]|exact B].
Qed.

Lemma bounded_agreement n xs rho rho' : below n xs -> agrees_below n rho rho' -> agree_on xs rho rho'.
Proof. intros B A x H; symmetry; apply A,B,H. Qed.
Lemma env_agree rho rho' env : agree_on (terms_vars env) rho rho' ->
  map (denote rho) env = map (denote rho') env.
Proof. apply terms_agree. Qed.
Lemma formula_shift pred rho rho' env f n m p :
  below n (terms_vars env) -> below n (qformula_vars f) -> agrees_below n rho rho' ->
  formula_meaning pred rho (map (denote rho) env) f m p ->
  formula_meaning pred rho' (map (denote rho') env) f m p.
Proof.
  intros Be Bf A H.
  rewrite <- (@env_agree rho rho' env (bounded_agreement Be A)).
  apply (@formula_meaning_agree f pred rho rho' (map (denote rho) env) m p (bounded_agreement Bf A)); exact H.
Qed.
Theorem prepare_production_realizes f : forall pred nl rho env n out next w p,
  below n (terms_vars env) -> below n (qformula_vars f) ->
  prepare_production env f n = Some (out,next) ->
  formula_meaning pred rho (map (denote rho) env) f (wmem w) p ->
  exists rho', agrees_below n rho rho' /\ production_meaning pred nl rho' w out p.
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho env n out next w p Be Bf E Target; cbn in E,Bf,Target.
  - inversion E; subst; exists rho; split; [intros x H; reflexivity|exact Target].
  - destruct (resolve_atom env a) as [a'|] eqn:A; [|discriminate].
    inversion E; subst; exists rho; split; [intros x H; reflexivity|].
    apply produce_of_spine_meaning. eapply resolve_atom_complete; eauto.
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst. destruct Target as [pa [pb [D [J [Ta Tb]]]]].
    pose proof (@prepare_production_monotone a env n fa na A) as Le.
    destruct (IHa pred nl rho env n fa na w pa Be Ba A Ta) as [rho1 [Ag1 H1]].
    assert (formula_meaning pred rho1 (map (denote rho1) env) b (wmem w) pb) as Tb1 by (eapply formula_shift; eauto).
    destruct (IHb pred nl rho1 env na fb next w pb
      (@below_mono n na _ Le Be) (@below_mono n na _ Le Bb) B Tb1) as [rho2 [Ag2 H2]].
    exists rho2; split.
    + intros x H; rewrite Ag2; [apply Ag1; exact H|lia].
    + exists pa,pb; split; [exact D|]. split; [exact J|]. split; [|exact H2].
      apply (@production_agree fa pred nl rho1 rho2 w pa
        (bounded_agreement (@prepare_production_bounded a env n fa na Be Ba A) Ag2)); exact H1.
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst. destruct Target as [Ta|Tb].
    + destruct (IHa pred nl rho env n fa na w p Be Ba A Ta) as [rho1 [Ag H]].
      exists rho1; split; [exact Ag|left; exact H].
    + pose proof (@prepare_production_monotone a env n fa na A) as Le.
      destruct (IHb pred nl rho env na fb next w p
        (@below_mono n na _ Le Be) (@below_mono n na _ Le Bb) B Tb) as [rho1 [Ag H]].
      exists rho1; split; [intros x Hx; apply Ag; lia|right; exact H].
  - destruct Target as [v Body].
    set (rho1 := assign_symbol rho n v).
    assert (agrees_below n rho rho1) as Ag.
    { intros x H; unfold rho1,assign_symbol; destruct (Nat.eq_dec x n); subst; [lia|reflexivity]. }
    assert (rho1 n = v) as Fresh by (unfold rho1,assign_symbol; destruct (Nat.eq_dec n n); congruence).
    assert (below (S n) (terms_vars (Sym n::env))) as Be1.
    { intros x [<-|H]; [lia|specialize (Be x H); lia]. }
    assert (formula_meaning pred rho1 (map (denote rho1) (Sym n::env)) body (wmem w) p) as Body1.
    { cbn; rewrite Fresh, <- (@env_agree rho rho1 env (bounded_agreement Be Ag)).
      apply (@formula_meaning_agree body pred rho rho1 (v::map (denote rho) env)
        (wmem w) p (bounded_agreement Bf Ag)); exact Body. }
    destruct (IH pred nl rho1 (Sym n::env) (S n) out next w p Be1
      (@below_mono n (S n) _ (Nat.le_succ_diag_r n) Bf) E Body1) as [rho2 [Ag2 H2]].
    exists rho2; split; [intros x H; rewrite Ag2; [apply Ag; exact H|lia]|exact H2].
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    destruct (resolve_term env t) as [t'|] eqn:T; [|discriminate].
    destruct (prepare_production env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_production env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst.
    rewrite (@resolve_term_sound t env rho t' T) in Target.
    pose proof (@prepare_production_monotone a env n fa na A) as Le.
    pose proof (@resolve_term_bounded t env n t' Be Bt T) as BoundT.
    destruct (Nat.eqb (denote rho t') 0) eqn:Zero.
    + destruct (IHb pred nl rho env na fb next w p
        (@below_mono n na _ Le Be) (@below_mono n na _ Le Bb) B Target) as [rho1 [Ag H]].
      assert (agrees_below n rho rho1) as Ag0 by (intros x Hx; apply Ag; lia).
      exists rho1; split; [exact Ag0|]. cbn.
      rewrite <- (@term_agree rho rho1 t' (bounded_agreement BoundT Ag0)),Zero; exact H.
    + destruct (IHa pred nl rho env n fa na w p Be Ba A Target) as [rho1 [Ag H]].
      exists rho1; split; [exact Ag|]. cbn.
      rewrite <- (@term_agree rho rho1 t' (bounded_agreement BoundT Ag)),Zero; exact H.
Qed.

Definition produce_assertion check s f n log (Q : nat -> continuation) :=
  match prepare_production [] f n with
  | Some (body,next) => produce_cps check s body log (Q next)
  | None => (false,log) end.
Theorem produce_assertion_keeps_log check s f n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (produce_assertion check s f n log Q)).
Proof.
  intros Keep v H; unfold produce_assertion.
  destruct (prepare_production [] f n) as [[body next]|]; [apply produce_cps_keeps_log; auto|exact H].
Qed.
