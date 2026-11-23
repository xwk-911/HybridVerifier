From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS ConditionalEval PredicateConsume PredicatePrecision
  ConsumeSplit ConsumeFrame ConditionalConsume QuantifiedAssertions QuantifiedSupport QuantifiedControl ConsumeBounds
  ProductionBinders MixedAssertions.
Import ListNotations.
Set Implicit Arguments.

(* Matching selects existential witnesses and disjuncts once. NL and formal
   resources share that environment. Conditionals remain at their original
   sequence position; this pass does not hoist them across consumption. *)
Inductive mixed_control := MCFormal(f:control_formula) | MCNL(atom:nl_atom)(f:control_formula)
  | MCSequence(a b:mixed_control) | MCConditional(guard:term)(yes no:mixed_control).
Fixpoint mixed_control_meaning pred nl rho w f : permission->Prop := match f with
  | MCFormal f=>control_meaning pred rho f(wmem w)
  | MCNL atom f=>fun p=>nl_holds nl rho atom w /\control_meaning pred rho f(wmem w)p
  | MCSequence a b=>sep(fun _=>mixed_control_meaning pred nl rho w a)(fun _=>mixed_control_meaning pred nl rho w b)(wmem w)
  | MCConditional t a b=>if Nat.eqb(denote rho t)0 then mixed_control_meaning pred nl rho w b else mixed_control_meaning pred nl rho w a end.
Fixpoint mixed_control_vars f := match f with
  | MCFormal f=>control_vars f | MCNL atom f=>terms_vars(nl_args atom)++control_vars f
  | MCSequence a b=>mixed_control_vars a++mixed_control_vars b
  | MCConditional t a b=>term_vars t++mixed_control_vars a++mixed_control_vars b end.
Fixpoint normalize_mixed env f plan : option mixed_control := match f with
  | HPhi f=>match normalize_control env f plan with Some out=>Some(MCFormal out)|None=>None end
  | HNL id args f=>match resolve_terms env args,normalize_control env f plan with
      Some ts,Some out=>Some(MCNL(NLAtom id ts)out)|_,_=>None end
  | HSep a b=>match plan with PlanSep pa pb=>match normalize_mixed env a pa,normalize_mixed env b pb with
      Some a,Some b=>Some(MCSequence a b)|_,_=>None end|_=>None end
  | HOr a b=>match plan with PlanLeft pa=>normalize_mixed env a pa|PlanRight pb=>normalize_mixed env b pb|_=>None end
  | HExists body=>match plan with PlanWitness v pb=>match resolve_term env v with
      Some t=>normalize_mixed(t::env)body pb|None=>None end|_=>None end
  | HIf t a b=>match plan with PlanIf pa pb=>match resolve_term env t,normalize_mixed env a pa,normalize_mixed env b pb with
      Some t,Some a,Some b=>Some(MCConditional t a b)|_,_,_=>None end|_=>None end end.
Theorem normalize_mixed_sound f : forall pred nl rho env plan out w p,
  normalize_mixed env f plan=Some out ->mixed_control_meaning pred nl rho w out p ->
  mixed_meaning pred nl rho(map(denote rho)env)w f p.
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros pred nl rho env plan out w p E Target; cbn in E|-*.
  - destruct(normalize_control env f plan)as[chosen|]eqn:C; [|discriminate].
    inversion E; subst; eapply normalize_control_sound; eassumption.
  - destruct(resolve_terms env args)as[ts|]eqn:A; [|discriminate].
    destruct(normalize_control env f plan)as[chosen|]eqn:C; [|discriminate].
    inversion E; subst; rewrite(@resolve_terms_sound args env rho ts A).
    destruct Target as[NL Formal]; split; [exact NL|eapply normalize_control_sound; eassumption].
  - destruct plan; try discriminate.
    destruct(normalize_mixed env a plan1)as[fa|]eqn:A; [|discriminate].
    destruct(normalize_mixed env b plan2)as[fb|]eqn:B; [|discriminate].
    inversion E; subst; destruct Target as[pa[pb[D[J[Ha Hb]]]]].
    exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
  - destruct plan; try discriminate; [left; eapply IHa|right; eapply IHb]; eassumption.
  - destruct plan; try discriminate. destruct(resolve_term env witness)as[v|]eqn:V; [|discriminate].
    exists(denote rho v); exact(IH pred nl rho(v::env)plan out w p E Target).
  - destruct plan; try discriminate. destruct(resolve_term env t)as[guard|]eqn:T; [|discriminate].
    destruct(normalize_mixed env a plan1)as[fa|]eqn:A; [|discriminate].
    destruct(normalize_mixed env b plan2)as[fb|]eqn:B; [|discriminate].
    inversion E; subst; rewrite(@resolve_term_sound t env rho guard T); cbn in Target.
    destruct(Nat.eqb(denote rho guard)0); [eapply IHb|eapply IHa]; eassumption.
Qed.
Theorem normalize_mixed_bounded f : forall env plan out n,
  below n(terms_vars env) ->below n(hformula_vars f) ->below n(plan_vars plan) ->
  normalize_mixed env f plan=Some out ->below n(mixed_control_vars out).
Proof.
  induction f as[f|id args f|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
    intros env plan out n Be Bf Bp E; cbn in E,Bf.
  - destruct(normalize_control env f plan)as[chosen|]eqn:C; [|discriminate].
    inversion E; subst; eapply normalize_control_bounded; eassumption.
  - apply below_app in Bf as[Ba Bf]. destruct(resolve_terms env args)as[ts|]eqn:A; [|discriminate].
    destruct(normalize_control env f plan)as[chosen|]eqn:C; [|discriminate].
    inversion E; subst; cbn; apply below_app; split; [eapply resolve_terms_bounded|eapply normalize_control_bounded]; eassumption.
  - destruct plan; try discriminate; cbn in Bp. apply below_app in Bf as[Ba Bb]; apply below_app in Bp as[Bpa Bpb].
    destruct(normalize_mixed env a plan1)as[fa|]eqn:A; [|discriminate].
    destruct(normalize_mixed env b plan2)as[fb|]eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split; [exact(IHa env plan1 fa n Be Ba Bpa A)|exact(IHb env plan2 fb n Be Bb Bpb B)].
  - destruct plan; try discriminate; cbn in Bp; apply below_app in Bf as[Ba Bb]; [exact(IHa env plan out n Be Ba Bp E)|exact(IHb env plan out n Be Bb Bp E)].
  - destruct plan; try discriminate; cbn in Bp. apply below_app in Bp as[Bv Bp].
    destruct(resolve_term env witness)as[v|]eqn:V; [|discriminate].
    eapply IH; [|exact Bf|exact Bp|exact E]. cbn; apply below_app; split; [eapply resolve_term_bounded; eassumption|exact Be].
  - destruct plan; try discriminate; cbn in Bp.
    apply below_app in Bf as[Bt Bf]; apply below_app in Bf as[Ba Bb]; apply below_app in Bp as[Bpa Bpb].
    destruct(resolve_term env t)as[guard|]eqn:T; [|discriminate].
    destruct(normalize_mixed env a plan1)as[fa|]eqn:A; [|discriminate].
    destruct(normalize_mixed env b plan2)as[fb|]eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split; [eapply resolve_term_bounded; eassumption|].
    apply below_app; split; [exact(IHa env plan1 fa n Be Ba Bpa A)|exact(IHb env plan2 fb n Be Bb Bpb B)].
Qed.
Definition mixed_goal pred nl f rho w := exists p,subperm p(wperm w) /\mixed_meaning pred nl rho[]w f p.
Definition mixed_plan_goal pred nl chosen rho w := exists p,subperm p(wperm w) /\mixed_control_meaning pred nl rho w chosen p.
Definition mixed_plan_continuation := state->mixed_control->list hybrid_vc->bool*list hybrid_vc.
Definition mixed_plan_keeps(K:mixed_plan_continuation) := forall chosen,preserves_log(fun s log=>K s chosen log).
Definition check_mixed_plan pred nl loc s f plan log(K:mixed_plan_continuation) :=
  let '(s1,l1):=addcheck s loc(mixed_goal pred nl f)log in
  match normalize_mixed[]f plan with
  | None=>(false,l1)
  | Some chosen=>let '(s2,l2):=addcheck s1 loc(mixed_plan_goal pred nl chosen)l1 in K s2 chosen l2 end.
Theorem check_mixed_plan_keeps pred nl loc s f plan log K : mixed_plan_keeps K ->forall v,In v log ->
  In v(snd(check_mixed_plan pred nl loc s f plan log K)).
Proof.
  intros Keep v H; unfold check_mixed_plan; cbn[addcheck]; destruct(normalize_mixed[]f plan);
    [apply Keep; right; right; exact H|right; exact H].
Qed.
(* The second check establishes ONE footprint for the entire selected formula.
   The original source goal alone would allow a different disjunct/witness.
   This theorem makes no trust assumption about the matching plan. *)
Theorem check_mixed_plan_sound pred nl rho loc s f plan log K final w :
  models pred nl rho s w ->mixed_plan_keeps K ->check_mixed_plan pred nl loc s f plan log K=(true,final) ->
  log_valid pred nl final ->exists chosen pc out local_log,
    normalize_mixed[]f plan=Some chosen /\freeze out=freeze s /\subperm pc(wperm w) /\
    mixed_control_meaning pred nl rho w chosen pc /\mixed_meaning pred nl rho[]w f pc /\
    K out chosen local_log=(true,final) /\log_valid pred nl local_log.
Proof.
  intros Model Keep Run Valid; unfold check_mixed_plan in Run; cbn[addcheck]in Run.
  destruct(normalize_mixed[]f plan)as[chosen|]eqn:Choice; [|discriminate].
  set(source_vc:=HVC loc(freeze s)(mixed_goal pred nl f))in *.
  set(plan_vc:=HVC loc(freeze s)(mixed_plan_goal pred nl chosen))in *.
  set(out:=State(freeze s)(plan_vc::source_vc::vcs s))in *.
  assert(log_valid pred nl(plan_vc::source_vc::log))as Vlocal.
  { eapply valid_sublog; [|exact Valid]. intros v H; pose proof(Keep chosen out(plan_vc::source_vc::log)v H)as Kept.
    change(K out chosen(plan_vc::source_vc::log)=(true,final))in Run.
    change(In v(snd(K out chosen(plan_vc::source_vc::log))))in Kept; rewrite Run in Kept; exact Kept. }
  destruct(Forall_inv Vlocal rho w Model)as[pc[Sub Target]].
  exists chosen,pc,out,(plan_vc::source_vc::log); split; [reflexivity|]. split; [reflexivity|].
  split; [exact Sub|]. split; [exact Target|]. split; [exact(@normalize_mixed_sound f pred nl rho[]plan chosen w pc Choice Target)|].
  split; assumption.
Qed.

(* Semantic projections only: these do not move conditions or NL checks in
   the executor. The chosen branch is interpreted using the same valuation
   as the formal resources and the frozen whole-plan VC. *)
Fixpoint mixed_formal_control f := match f with
  | MCFormal f | MCNL _ f=>f
  | MCSequence a b=>FSequence(mixed_formal_control a)(mixed_formal_control b)
  | MCConditional t a b=>FConditional t(mixed_formal_control a)(mixed_formal_control b) end.
Fixpoint mixed_path_nl rho f := match f with
  | MCFormal _=>[] | MCNL atom _=>[atom]
  | MCSequence a b=>mixed_path_nl rho a++mixed_path_nl rho b
  | MCConditional t a b=>if Nat.eqb(denote rho t)0 then mixed_path_nl rho b else mixed_path_nl rho a end.
Theorem mixed_control_decomposition f pred nl rho w p : mixed_control_meaning pred nl rho w f p <->
  control_meaning pred rho(mixed_formal_control f)(wmem w)p /\Forall(fun atom=>nl_holds nl rho atom w)(mixed_path_nl rho f).
Proof.
  revert p; induction f as[f|atom f|a IHa b IHb|t a IHa b IHb]; intro p; cbn.
  - split; [intro H; split; [exact H|constructor]|intros[H _]; exact H].
  - split; [intros[NL F]; split; [exact F|constructor; [exact NL|constructor]]|].
    intros[F NL]; split; [exact(Forall_inv NL)|exact F].
  - rewrite Forall_app; split.
    + intros[pa[pb[D[J[Ha Hb]]]]]. apply IHa in Ha as[Fa Na]; apply IHb in Hb as[Fb Nb].
      split; [exists pa,pb; tauto|tauto].
    + intros[[pa[pb[D[J[Fa Fb]]]]][Na Nb]]. exists pa,pb; split; [exact D|]. split; [exact J|].
      split; [apply IHa|apply IHb]; split; assumption.
  - destruct(Nat.eqb(denote rho t)0); [apply IHb|apply IHa].
Qed.
