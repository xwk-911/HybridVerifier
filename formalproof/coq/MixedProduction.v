From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS ConditionalEval
  PredicateConsume ResourceProduction ConsumeSplit ConsumeFrame QuantifiedAssertions QuantifiedSupport ProduceCPS ProductionBinders ProductionBounds
  HybridContracts WellFormedCPS MixedAssertions.
Import ListNotations.
Set Implicit Arguments.

Fixpoint prepare_mixed env f n : option(produce_formula*nat) := match f with
  | HPhi f=>prepare_production env f n
  | HNL id args f=>match resolve_terms env args,prepare_production env f n with
      Some ts,Some(body,next)=>Some(ProdNL(NLAtom id ts)body,next) | _,_=>None end
  | HSep a b=>match prepare_mixed env a n with Some(a,n1)=>match prepare_mixed env b n1 with
      Some(b,n2)=>Some(ProdSep a b,n2)|None=>None end|None=>None end
  | HOr a b=>match prepare_mixed env a n with Some(a,n1)=>match prepare_mixed env b n1 with
      Some(b,n2)=>Some(ProdOr a b,n2)|None=>None end|None=>None end
  | HExists body=>prepare_mixed(Sym n::env)body(S n)
  | HIf t a b=>match resolve_term env t,prepare_mixed env a n with Some t,Some(a,n1)=>
      match prepare_mixed env b n1 with Some(b,n2)=>Some(ProdIf t a b,n2)|None=>None end|_,_=>None end end.
Lemma prepare_mixed_monotone f : forall env n out next,
  prepare_mixed env f n = Some (out,next) -> n <= next.
Proof.
  induction f as [f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros env n out next E; cbn in E.
  - eapply prepare_production_monotone; exact E.
  - destruct(resolve_terms env args)as[ts|]; [|discriminate].
    destruct(prepare_production env f n)as[[body last]|]eqn:P; [|discriminate].
    inversion E; subst; eapply prepare_production_monotone; exact P.
  - destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; specialize (IHa _ _ _ _ A); specialize (IHb _ _ _ _ B); lia.
  - destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; specialize (IHa _ _ _ _ A); specialize (IHb _ _ _ _ B); lia.
  - specialize (IH _ _ _ _ E); lia.
  - destruct (resolve_term env t) as [t'|]; [|discriminate].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; specialize (IHa _ _ _ _ A); specialize (IHb _ _ _ _ B); lia.
Qed.
Theorem prepare_mixed_bounded f : forall env n out next,
  below n (terms_vars env) -> below n (hformula_vars f) ->
  prepare_mixed env f n = Some (out,next) -> below next (production_vars out).
Proof.
  induction f as [f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros env n out next Be Bf E; cbn in E,Bf.
  - eapply prepare_production_bounded; eassumption.
  - apply below_app in Bf as[Ba Bf].
    destruct(resolve_terms env args)as[ts|]eqn:A; [|discriminate].
    destruct(prepare_production env f n)as[[body last]|]eqn:P; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [eapply prepare_production_monotone; exact P|].
      eapply resolve_terms_bounded; eassumption.
    + eapply prepare_production_bounded; eassumption.
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [eapply prepare_mixed_monotone; exact B|eapply IHa; eauto].
    + eapply (IHb env na fb next); [eapply below_mono; [exact (@prepare_mixed_monotone a env n fa na A)|exact Be]|eapply below_mono; [exact (@prepare_mixed_monotone a env n fa na A)|exact Bb]|exact B].
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [eapply prepare_mixed_monotone; exact B|eapply IHa; eauto].
    + eapply (IHb env na fb next); [eapply below_mono; [exact (@prepare_mixed_monotone a env n fa na A)|exact Be]|eapply below_mono; [exact (@prepare_mixed_monotone a env n fa na A)|exact Bb]|exact B].
  - eapply (IH (Sym n::env) (S n) out next); [|eapply below_mono with (n:=n); [lia|exact Bf]|exact E].
    intros x [<-|Hx]; [lia|specialize (Be x Hx); lia].
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    destruct (resolve_term env t) as [t'|] eqn:T; [|discriminate].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + eapply below_mono; [|exact (@resolve_term_bounded t env n t' Be Bt T)].
      pose proof (@prepare_mixed_monotone a env n fa na A).
      pose proof (@prepare_mixed_monotone b env na fb next B); lia.
    + apply below_app; split.
      * eapply below_mono; [eapply prepare_mixed_monotone; exact B|eapply IHa; eauto].
      * eapply (IHb env na fb next); [eapply below_mono; [exact (@prepare_mixed_monotone a env n fa na A)|exact Be]|eapply below_mono; [exact (@prepare_mixed_monotone a env n fa na A)|exact Bb]|exact B].
Qed.

Theorem prepare_mixed_realizes f : forall pred nl rho env n out next w p,
  below n (terms_vars env) -> below n (hformula_vars f) ->
  prepare_mixed env f n = Some (out,next) ->
  mixed_meaning pred nl rho (map (denote rho) env) w f p ->
  exists rho', agrees_below n rho rho' /\ production_meaning pred nl rho' w out p.
Proof.
  induction f as [f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho env n out next w p Be Bf E Target; cbn in E,Bf,Target.
  - eapply prepare_production_realizes; eassumption.
  - apply below_app in Bf as[Ba Bf].
    destruct(resolve_terms env args)as[ts|]eqn:A; [|discriminate].
    destruct(prepare_production env f n)as[[body last]|]eqn:P; [|discriminate].
    inversion E; subst. rewrite(@resolve_terms_sound args env rho ts A)in Target.
    destruct Target as[NL Formal].
    destruct(@prepare_production_realizes f pred nl rho env n body next w p Be Bf P Formal)as[rho1[Agree Produced]].
    exists rho1; split; [exact Agree|]. split; [|exact Produced].
    change(nl id(terms_denote rho1 ts)w). rewrite <-(@terms_agree rho rho1 ts
      (bounded_agreement(@resolve_terms_bounded args env n ts Be Ba A)Agree)); exact NL.
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst. destruct Target as [pa [pb [D [J [Ta Tb]]]]].
    pose proof (@prepare_mixed_monotone a env n fa na A) as Le.
    destruct (IHa pred nl rho env n fa na w pa Be Ba A Ta) as [rho1 [Ag1 H1]].
    assert (mixed_meaning pred nl rho1 (map (denote rho1) env) w b pb) as Tb1 by (eapply mixed_shift; eauto).
    destruct (IHb pred nl rho1 env na fb next w pb
      (@below_mono n na _ Le Be) (@below_mono n na _ Le Bb) B Tb1) as [rho2 [Ag2 H2]].
    exists rho2; split.
    + intros x H; rewrite Ag2; [apply Ag1; exact H|lia].
    + exists pa,pb; split; [exact D|]. split; [exact J|]. split; [|exact H2].
      apply (@production_agree fa pred nl rho1 rho2 w pa
        (bounded_agreement (@prepare_mixed_bounded a env n fa na Be Ba A) Ag2)); exact H1.
  - apply below_app in Bf as [Ba Bb].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst. destruct Target as [Ta|Tb].
    + destruct (IHa pred nl rho env n fa na w p Be Ba A Ta) as [rho1 [Ag H]].
      exists rho1; split; [exact Ag|left; exact H].
    + pose proof (@prepare_mixed_monotone a env n fa na A) as Le.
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
    assert (mixed_meaning pred nl rho1 (map (denote rho1) (Sym n::env)) w body p) as Body1.
    { cbn; rewrite Fresh, <- (@env_agree rho rho1 env (bounded_agreement Be Ag)).
      apply (@mixed_meaning_agree body pred nl rho rho1 (v::map (denote rho) env)
        w p (bounded_agreement Bf Ag)); exact Body. }
    destruct (IH pred nl rho1 (Sym n::env) (S n) out next w p Be1
      (@below_mono n (S n) _ (Nat.le_succ_diag_r n) Bf) E Body1) as [rho2 [Ag2 H2]].
    exists rho2; split; [intros x H; rewrite Ag2; [apply Ag; exact H|lia]|exact H2].
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    destruct (resolve_term env t) as [t'|] eqn:T; [|discriminate].
    destruct (prepare_mixed env a n) as [[fa na]|] eqn:A; [|discriminate].
    destruct (prepare_mixed env b na) as [[fb nb]|] eqn:B; [|discriminate].
    inversion E; subst.
    rewrite (@resolve_term_sound t env rho t' T) in Target.
    pose proof (@prepare_mixed_monotone a env n fa na A) as Le.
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


Definition produce_mixed check s f n log(Q:nat->continuation) := match prepare_mixed[]f n with
  | Some(body,next)=>produce_cps check s body log(Q next) | None=>(false,log) end.
Theorem produce_mixed_keeps_log check s f n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(produce_mixed check s f n log Q)).
Proof.
  intros Keep v H; unfold produce_mixed; destruct(prepare_mixed[]f n)as[[body next]|];
    [apply produce_cps_keeps_log; auto|exact H].
Qed.
Theorem produce_mixed_sound pred nl rho check s w f n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (hformula_vars f) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  mixed_meaning pred nl rho [] w f pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  produce_mixed check s f n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    heap_meaning pred rho' (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid.
  unfold produce_mixed in Run.
  destruct (prepare_mixed [] f n) as [[body next]|] eqn:Prepared; [|discriminate].
  assert (below n (terms_vars [])) as Be by (intros x H; contradiction).
  destruct (@prepare_mixed_realizes f pred nl rho [] n body next w pc Be Bf Prepared Target)
    as [rho' [Agree Meaning]].
  pose proof (@prepare_mixed_monotone f [] n body next Prepared) as Le.
  pose proof (@prepare_mixed_bounded f [] n body next Be Bf Prepared) as BoundF.
  assert (models pred nl rho' s w) as Model'.
  { apply (@snapshot_agree pred nl rho rho' (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (heap_meaning pred rho' (h (freeze s)) (wmem w) po) as Old'.
  { apply (@heap_agree pred rho rho' (h (freeze s)) (bounded_agreement (bound_h Bs) Agree)); exact Old. }
  rewrite (@produce_bounded_guard body next check s log (Q next) (@below_mono n next _ Le Bs) BoundF) in Run.
  destruct (@produce_cps_sound body pred nl rho' check s w po pc log (bounded_continuation next (Q next)) final
    Sound Model' Wf Old' Subo Meaning Subc D (bounded_continuation_keeps next (Keep next)) Run Valid)
    as [out [pout [local_log [after_log [Mout [Wout [Hout [Join [K [Vl Va]]]]]]]]]].
  unfold bounded_continuation in K.
  destruct (state_boundb next out) eqn:Bound; [|discriminate].
  apply state_boundb_spec in Bound.
  exists rho',next,out,pout,local_log,after_log; tauto.
Qed.

(* Exact compatibility on the previously proved top-level interface. This
   extension does not change its executable behavior or generated logs. *)
Lemma produce_mixed_embedding check s f n log Q :
  produce_mixed check s(embed_hybrid f)n log Q=produce_hybrid check s f n log Q.
Proof.
  destruct f as[f|[id args]f]; cbn[embed_hybrid produce_hybrid]; unfold produce_mixed,produce_assertion;
    cbn[prepare_mixed]; [reflexivity|].
  rewrite resolve_free_terms; destruct(prepare_production[]f n)as[[body next]|]; reflexivity.
Qed.
Definition well_formed_mixed check s f n log (Q : nat -> continuation) :=
  produce_mixed check s f n log (fun n1 s1 l1=>produce_mixed check (with_pi s (pi(freeze s1))) f n1 l1 Q).
Lemma well_formed_mixed_keeps_log check s f n log Q :
  (forall next, preserves_log (Q next)) -> forall v, In v log ->
  In v (snd (well_formed_mixed check s f n log Q)).
Proof.
  intros Keep v H; unfold well_formed_mixed; apply produce_mixed_keeps_log; [|exact H].
  intros next out local vc Member; apply produce_mixed_keeps_log; auto.
Qed.
Theorem well_formed_mixed_sound pred nl rho check s w f n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) ->
  bounded_state n s -> below n (hformula_vars f) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  mixed_meaning pred nl rho[]w f pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  well_formed_mixed check s f n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\
    models pred nl rho' out w /\ heap_wf(freeze out) /\
    heap_meaning pred rho' (h(freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out local_log=(true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid.
  unfold well_formed_mixed in Run.
  assert (forall next, preserves_log (fun out l=>produce_mixed check (with_pi s (pi(freeze out))) f next l Q)) as KeepPass.
  { intros next out local v H; apply produce_mixed_keeps_log; auto. }
  destruct (@produce_mixed_sound pred nl rho check s w f n po pc log
    (fun n1 s1 l1=>produce_mixed check (with_pi s (pi(freeze s1))) f n1 l1 Q) final
    Sound Model Wf Bs Bf Old Subo Target Subc D KeepPass Run Valid)
    as [rho1 [n1 [s1 [p1 [l1 [last1 [A1 [Le1 [B1 [M1 [W1 [H1 [J1 [Run1 [V1 Vlast1]]]]]]]]]]]]]]].
  assert (models pred nl rho1 s w) as Mbase.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs A1)); exact Model. }
  assert (models pred nl rho1 (with_pi s (pi(freeze s1))) w) as Mrestart.
  { apply replace_pi_models; [exact Mbase|exact (proj1 (proj2 (proj2 (proj2 M1))))]. }
  assert (bounded_state n1 (with_pi s (pi(freeze s1)))) as Brestart.
  { apply replace_pi_from_bounded; [exact (@below_mono n n1 _ Le1 Bs)|exact B1]. }
  assert (heap_meaning pred rho1 (h(freeze(with_pi s (pi(freeze s1))))) (wmem w) po) as Old1.
  { apply (@heap_agree pred rho rho1 (h(freeze s)) (bounded_agreement (bound_h Bs) A1)); exact Old. }
  assert (mixed_meaning pred nl rho1[]w f pc) as Target1.
  { apply (@mixed_meaning_agree f pred nl rho rho1[]w pc (bounded_agreement Bf A1)); exact Target. }
  destruct (@produce_mixed_sound pred nl rho1 check (with_pi s (pi(freeze s1))) w f n1 po pc l1 Q last1
    Sound Mrestart Wf Brestart (@below_mono n n1 _ Le1 Bf) Old1 Subo Target1 Subc D Keep Run1 Vlast1)
    as [rho2 [n2 [s2 [p2 [l2 [last2 [A2 [Le2 [B2 [M2 [W2 [H2 [J2 [Run2 [V2 Vlast2]]]]]]]]]]]]]]].
  exists rho2,n2,s2,p2,l2,last2; split.
  - intros x H; rewrite A2; [apply A1; exact H|lia].
  - split; [lia|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|].
    split; [exact H2|]. split; [exact J2|]. split; [exact Run2|]. split; assumption.
Qed.
