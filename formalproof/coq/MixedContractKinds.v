From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState QuantifiedAssertions QuantifiedSupport QuantifiedControl
  MixedAssertions MixedMatching.
Import ListNotations.
Set Implicit Arguments.

(* This is the kind of the selected contract alternative, NOT the state's
   isHybrid bit. An inactive NL branch must not weaken a formal call frame. *)
Fixpoint mixed_active rho f := match f with
  | MCFormal _=>false | MCNL _ _=>true
  | MCSequence a b=>mixed_active rho a || mixed_active rho b
  | MCConditional t a b=>if Nat.eqb(denote rho t)0 then mixed_active rho b else mixed_active rho a end.
Fixpoint mixed_kind_meaning pred nl rho env w f (kind:bool) : permission->Prop := match f with
  | HPhi body=>fun p=>kind=false /\formula_meaning pred rho env body(wmem w)p
  | HNL id args body=>fun p=>kind=true /\match eval_qterms rho env args with
      Some values=>nl id values w /\formula_meaning pred rho env body(wmem w)p | None=>False end
  | HSep a b=>fun p=>exists ka kb,kind=ka || kb /\
      sep(fun _=>mixed_kind_meaning pred nl rho env w a ka)(fun _=>mixed_kind_meaning pred nl rho env w b kb)(wmem w)p
  | HOr a b=>fun p=>mixed_kind_meaning pred nl rho env w a kind p \/mixed_kind_meaning pred nl rho env w b kind p
  | HExists body=>fun p=>exists v,mixed_kind_meaning pred nl rho(v::env)w body kind p
  | HIf t a b=>match eval_qterm rho env t with Some v=>
      if Nat.eqb v 0 then mixed_kind_meaning pred nl rho env w b kind else mixed_kind_meaning pred nl rho env w a kind
      | None=>fun _=>False end end.
Theorem mixed_kind_forget f : forall pred nl rho env w kind p,
  mixed_kind_meaning pred nl rho env w f kind p ->mixed_meaning pred nl rho env w f p.
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros pred nl rho env w kind p H; cbn in H|-*.
  - exact(proj2 H).
  - exact(proj2 H).
  - destruct H as[ka[kb[Eq[pa[pb[D[J[Ha Hb]]]]]]]]. exists pa,pb; split; [exact D|]. split; [exact J|].
    split; [eapply IHa|eapply IHb]; eassumption.
  - destruct H as[Ha|Hb]; [left; eapply IHa|right; eapply IHb]; eassumption.
  - destruct H as[v Hv]; exists v; eapply IH; eassumption.
  - destruct(eval_qterm rho env t)as[v|]; [destruct(Nat.eqb v 0)|]; [eapply IHb|eapply IHa|]; eassumption.
Qed.
Theorem mixed_kind_exists f : forall pred nl rho env w p,
  mixed_meaning pred nl rho env w f p ->exists kind,mixed_kind_meaning pred nl rho env w f kind p.
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros pred nl rho env w p H; cbn in H|-*.
  - exists false; auto.
  - exists true; auto.
  - destruct H as[pa[pb[D[J[Ha Hb]]]]].
    destruct(IHa pred nl rho env w pa Ha)as[ka Ka]; destruct(IHb pred nl rho env w pb Hb)as[kb Kb].
    exists(ka || kb),ka,kb; split; [reflexivity|]. exists pa,pb; auto.
  - destruct H as[Ha|Hb]; [destruct(IHa pred nl rho env w p Ha)as[k Ka]|destruct(IHb pred nl rho env w p Hb)as[k Kb]]; exists k; auto.
  - destruct H as[v H]; destruct(IH pred nl rho(v::env)w p H)as[k K]; exists k,v; exact K.
  - destruct(eval_qterm rho env t)as[v|]; [destruct(Nat.eqb v 0)|]; [apply IHb|apply IHa|contradiction]; exact H.
Qed.
Theorem normalize_mixed_kind_sound f : forall pred nl rho env plan out w p,
  normalize_mixed env f plan=Some out ->mixed_control_meaning pred nl rho w out p ->
  mixed_kind_meaning pred nl rho(map(denote rho)env)w f(mixed_active rho out)p.
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho env plan out w p E Target; cbn in E|-*.
  - destruct(normalize_control env f plan)as[chosen|]eqn:C; [|discriminate].
    inversion E; subst; split; [reflexivity|eapply normalize_control_sound; eassumption].
  - destruct(resolve_terms env args)as[ts|]eqn:A; [|discriminate].
    destruct(normalize_control env f plan)as[chosen|]eqn:C; [|discriminate].
    inversion E; subst; split; [reflexivity|]. rewrite(@resolve_terms_sound args env rho ts A).
    destruct Target as[NL Formal]; split; [exact NL|eapply normalize_control_sound; eassumption].
  - destruct plan; try discriminate.
    destruct(normalize_mixed env a plan1)as[fa|]eqn:A; [|discriminate].
    destruct(normalize_mixed env b plan2)as[fb|]eqn:B; [|discriminate].
    inversion E; subst; destruct Target as[pa[pb[D[J[Ha Hb]]]]].
    exists(mixed_active rho fa),(mixed_active rho fb); split; [reflexivity|].
    exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
  - destruct plan; try discriminate; [left; eapply IHa|right; eapply IHb]; eassumption.
  - destruct plan; try discriminate. destruct(resolve_term env witness)as[v|]eqn:V; [|discriminate].
    exists(denote rho v); exact(IH pred nl rho(v::env)plan out w p E Target).
  - destruct plan; try discriminate. destruct(resolve_term env t)as[guard|]eqn:T; [|discriminate].
    destruct(normalize_mixed env a plan1)as[fa|]eqn:A; [|discriminate].
    destruct(normalize_mixed env b plan2)as[fb|]eqn:B; [|discriminate].
    inversion E; subst; rewrite(@resolve_term_sound t env rho guard T); cbn in Target|-*.
    destruct(Nat.eqb(denote rho guard)0); [eapply IHb|eapply IHa]; eassumption.
Qed.

Theorem mixed_kind_meaning_agree f : forall pred nl rho rho' env w kind p,
  agree_on(hformula_vars f)rho rho' ->
  mixed_kind_meaning pred nl rho env w f kind p <->mixed_kind_meaning pred nl rho' env w f kind p.
Proof.
  induction f as[f|id ts f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho rho' env w kind p Agree; cbn in Agree|-*.
  - rewrite(@formula_meaning_agree f pred rho rho' env(wmem w)p Agree); reflexivity.
  - apply agree_app in Agree as[At Af]; rewrite(@eval_qterms_agree ts rho rho' env At).
    destruct(eval_qterms rho' env ts); [rewrite(@formula_meaning_agree f pred rho rho' env(wmem w)p Af)|]; reflexivity.
  - apply agree_app in Agree as[Aa Ab]; unfold sep.
    setoid_rewrite(IHa pred nl rho rho' env w); [|exact Aa].
    setoid_rewrite(IHb pred nl rho rho' env w); [reflexivity|exact Ab].
  - apply agree_app in Agree as[Aa Ab]. rewrite(IHa pred nl rho rho' env w kind p Aa),(IHb pred nl rho rho' env w kind p Ab); reflexivity.
  - split; intros[v Body]; exists v; apply(IH pred nl rho rho'(v::env)w kind p Agree); exact Body.
  - apply agree_app in Agree as[At A]; apply agree_app in A as[Aa Ab]. rewrite(@eval_qterm_agree t rho rho' env At).
    destruct(eval_qterm rho' env t)as[v|]; [destruct(Nat.eqb v 0)|]; [apply IHb|apply IHa|reflexivity]; assumption.
Qed.
