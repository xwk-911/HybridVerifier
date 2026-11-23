From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ReadBindingPreparation ReadSourceAssertions.
Import ListNotations.
Set Implicit Arguments.
Fixpoint prepare_read_source env f n :option(read_formula*nat) :=match f with
 |ReadAtom kind args=>match prepare_read_arguments env args with Some args=>Some(ReadAtom kind args,n)|None=>None end
 |ReadNL id args body=>match prepare_read_arguments env args,prepare_read_source env body n with
   Some args,Some(body,last)=>Some(ReadNL id args body,last)|_,_=>None end
 |ReadSep a b=>match prepare_read_source env a n with Some(a,na)=>match prepare_read_source env b na with
   Some(b,nb)=>Some(ReadSep a b,nb)|None=>None end|None=>None end
 |ReadOr a b=>match prepare_read_source env a n with Some(a,na)=>match prepare_read_source env b na with
   Some(b,nb)=>Some(ReadOr a b,nb)|None=>None end|None=>None end
 |ReadExists body=>prepare_read_source(Sym n::env)body(S n)
 |ReadIf g a b=>match prepare_bound_read env g,prepare_read_source env a n with
   Some g,Some(a,na)=>match prepare_read_source env b na with Some(b,nb)=>Some(ReadIf g a b,nb)|None=>None end|_,_=>None end end.
Lemma prepare_read_source_monotone f :forall env n out next,prepare_read_source env f n=Some(out,next) ->n<=next.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros env n out next Run; cbn in Run.
 - destruct(prepare_read_arguments env args); inversion Run; lia.
 - destruct(prepare_read_arguments env args); destruct(prepare_read_source env body n)as[[b nb]|]eqn:B; inversion Run; subst; eapply IH; eassumption.
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate]; destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   pose proof(IHa _ _ _ _ A); pose proof(IHb _ _ _ _ B); lia.
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate]; destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   pose proof(IHa _ _ _ _ A); pose proof(IHb _ _ _ _ B); lia.
 - pose proof(IH _ _ _ _ Run); lia.
 - destruct(prepare_bound_read env g); [|discriminate]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst; pose proof(IHa _ _ _ _ A); pose proof(IHb _ _ _ _ B); lia.
Qed.
Theorem prepare_read_source_bounded f :forall env n out next,below n(terms_vars env) ->below n(read_formula_vars f) ->
 prepare_read_source env f n=Some(out,next) ->below next(read_formula_vars out).
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros env n out next Env Vars Run; cbn in Run,Vars.
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; inversion Run; subst; eapply prepared_arguments_vars; eassumption.
 - apply below_app in Vars as[A B]; destruct(prepare_read_arguments env args)as[args'|]eqn:R; [|discriminate].
   destruct(prepare_read_source env body n)as[[body' nb]|]eqn:P; inversion Run; subst; apply below_app; split.
   + eapply below_mono; [eapply prepare_read_source_monotone; exact P|eapply prepared_arguments_vars; eassumption].
   + eapply IH; eassumption.
 - apply below_app in Vars as[A B]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst.
   pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le; apply below_app; split.
   + eapply below_mono; [eapply prepare_read_source_monotone; exact Rb|eapply IHa; eassumption].
   + eapply IHb; [eapply below_mono; eassumption|eapply below_mono; eassumption|exact Rb].
 - apply below_app in Vars as[A B]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst.
   pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le; apply below_app; split.
   + eapply below_mono; [eapply prepare_read_source_monotone; exact Rb|eapply IHa; eassumption].
   + eapply IHb; [eapply below_mono; eassumption|eapply below_mono; eassumption|exact Rb].
 - eapply IH; [|eapply below_mono; [apply Nat.le_succ_diag_r|exact Vars]|exact Run].
   intros x[<-|Member]; [lia|specialize(Env x Member); lia].
 - apply below_app in Vars as[G Rest]; apply below_app in Rest as[A B].
   destruct(prepare_bound_read env g)as[g'|]eqn:Rg; [|discriminate]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst.
   pose proof(@prepare_read_source_monotone a env n fa na Ra)as Lea; pose proof(@prepare_read_source_monotone b env na fb next Rb)as Leb.
   apply below_app; split; [apply(@below_mono n next _ ltac:(lia)); eapply prepared_bound_vars; eassumption|].
   apply below_app; split; [eapply below_mono; [exact Leb|eapply IHa; eassumption]|].
   exact(IHb env na fb next (@below_mono n na _ Lea Env)(@below_mono n na _ Lea B) Rb).
Qed.
Theorem prepare_read_source_reflects f :forall pred nl rho env n out next w p,
 prepare_read_source env f n=Some(out,next) ->
 read_source_meaning pred nl rho[]w out p ->read_source_meaning pred nl rho(map(denote rho)env)w f p.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred nl rho env n out next w p Run Meaning; cbn in Run|-*.
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; inversion Run; subst; destruct Meaning as[values[Eval Atom]].
   exists values; split; [apply(@prepared_arguments_meaning args env args' rho w values A),Eval|exact Atom].
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; [|discriminate]; destruct(prepare_read_source env body n)as[[body' nb]|]eqn:B; inversion Run; subst.
   destruct Meaning as[values[Eval[NL Body]]]; exists values; split; [apply(@prepared_arguments_meaning args env args' rho w values A),Eval|].
   split; [exact NL|eapply IH; eassumption].
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate]; destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   destruct Meaning as[pa[pb[D[J[Aa Bb]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate]; destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   destruct Meaning as[Aa|Bb]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - exists(rho n); exact(IH pred nl rho(Sym n::env)(S n)out next w p Run Meaning).
 - destruct(prepare_bound_read env g)as[g'|]eqn:G; [|discriminate]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   destruct Meaning as[v[Eval Body]]; exists v; split; [apply(@prepared_bound_meaning g env g' rho w v G),Eval|].
   destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption.
Qed.
Theorem prepare_read_source_realizes f :forall pred nl rho env n out next w p,
 below n(terms_vars env) ->below n(read_formula_vars f) ->prepare_read_source env f n=Some(out,next) ->
 read_source_meaning pred nl rho(map(denote rho)env)w f p ->
 exists rho',agrees_below n rho rho' /\read_source_meaning pred nl rho'[]w out p.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl rho env n out next w p Env Vars Run Meaning; cbn in Run,Vars,Meaning.
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; inversion Run; subst.
   exists rho; split; [intros x H; reflexivity|]. destruct Meaning as[values[Eval Atom]]; exists values; split; [apply(@prepared_arguments_meaning args env args' rho w values A),Eval|exact Atom].
 - apply below_app in Vars as[A B]; destruct(prepare_read_arguments env args)as[args'|]eqn:R; [|discriminate];
   destruct(prepare_read_source env body n)as[[body' nb]|]eqn:P; inversion Run; subst.
   destruct Meaning as[values[Eval[NL Body]]]; destruct(IH pred nl rho env n body' next w p Env B P Body)as[rho'[Agree Body']].
   exists rho'; split; [exact Agree|]. exists values; split; [|auto].
   apply(@read_arguments_agree args' rho rho'[]w values(bounded_agreement(@prepared_arguments_vars args env args' n Env A R)Agree)).
   apply(@prepared_arguments_meaning args env args' rho w values R),Eval.
 - apply below_app in Vars as[A B]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst.
   destruct Meaning as[pa[pb[D[J[Ma Mb]]]]]; pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le.
   destruct(IHa pred nl rho env n fa na w pa Env A Ra Ma)as[rho1[Ag1 H1]].
   assert(read_source_meaning pred nl rho1(map(denote rho1)env)w b pb)as Mb1 by(eapply read_source_shift; eassumption).
   destruct(IHb pred nl rho1 env na fb next w pb(@below_mono n na _ Le Env)(@below_mono n na _ Le B)Rb Mb1)as[rho2[Ag2 H2]].
   exists rho2; split; [intros x H; rewrite Ag2; [apply Ag1,H|lia]|].
   exists pa,pb; split; [exact D|]. split; [exact J|]. split; [|exact H2].
   apply(@read_source_agree fa pred nl rho1 rho2[]w pa(bounded_agreement(@prepare_read_source_bounded a env n fa na Env A Ra)Ag2)),H1.
 - apply below_app in Vars as[A B]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst.
   destruct Meaning as[Ma|Mb].
   + destruct(IHa pred nl rho env n fa na w p Env A Ra Ma)as[rho'[Ag H]]; exists rho'; split; [exact Ag|left; exact H].
   + pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le.
     destruct(IHb pred nl rho env na fb next w p(@below_mono n na _ Le Env)(@below_mono n na _ Le B)Rb Mb)as[rho'[Ag H]].
     exists rho'; split; [intros x Lt; apply Ag; lia|right; exact H].
 - destruct Meaning as[v Body]; set(rho1:=assign_symbol rho n v).
   assert(agrees_below n rho rho1)as Ag by(intros x Lt; unfold rho1,assign_symbol; destruct(Nat.eq_dec x n); subst; [lia|reflexivity]).
   assert(rho1 n=v)as Fresh by(unfold rho1,assign_symbol; destruct(Nat.eq_dec n n); congruence).
   assert(below(S n)(terms_vars(Sym n::env)))as Env1 by(intros x[<-|H]; [lia|specialize(Env x H); lia]).
   assert(read_source_meaning pred nl rho1(map(denote rho1)(Sym n::env))w body p)as Body1.
   { cbn; rewrite Fresh,<-(@env_agree rho rho1 env(bounded_agreement Env Ag)).
     apply(@read_source_agree body pred nl rho rho1(v::map(denote rho)env)w p(bounded_agreement Vars Ag)),Body. }
   destruct(IH pred nl rho1(Sym n::env)(S n)out next w p Env1(@below_mono n(S n)_(Nat.le_succ_diag_r n)Vars)Run Body1)as[rho2[Ag2 H2]].
   exists rho2; split; [intros x H; rewrite Ag2; [apply Ag,H|lia]|exact H2].
 - apply below_app in Vars as[G Rest]; apply below_app in Rest as[A B].
   destruct(prepare_bound_read env g)as[g'|]eqn:Rg; [|discriminate]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst.
   destruct Meaning as[v[Eval Body]].
   assert(bound_evaluates rho[]w g' v)as Eval' by(apply(@prepared_bound_meaning g env g' rho w v Rg),Eval).
   pose proof(@prepared_bound_vars g env g' n Env G Rg)as GuardBound.
   destruct(Nat.eqb v 0)eqn:Zero.
   + pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le.
     destruct(IHb pred nl rho env na fb next w p(@below_mono n na _ Le Env)(@below_mono n na _ Le B)Rb Body)as[rho'[Ag H]].
     assert(agrees_below n rho rho')as Ag0 by(intros x Lt; apply Ag; lia).
     exists rho'; split; [exact Ag0|]. exists v; split; [eapply bound_evaluation_agree; [exact Eval'|apply bounded_agreement with(n:=n); assumption]|rewrite Zero; exact H].
   + destruct(IHa pred nl rho env n fa na w p Env A Ra Body)as[rho'[Ag H]].
     exists rho'; split; [exact Ag|]. exists v; split; [eapply bound_evaluation_agree; [exact Eval'|apply bounded_agreement with(n:=n); assumption]|rewrite Zero; exact H].
Qed.
Fixpoint read_binder_free f :=match f with
 |ReadAtom _ _=>True |ReadNL _ _ body=>read_binder_free body
 |ReadSep a b|ReadOr a b|ReadIf _ a b=>read_binder_free a /\read_binder_free b
 |ReadExists _=>False end.
Theorem prepared_read_source_closed f :forall env n out next,prepare_read_source env f n=Some(out,next) ->
 read_formula_scoped 0 out /\read_binder_free out.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros env n out next Run; cbn in Run.
 - destruct(prepare_read_arguments env args)eqn:A; inversion Run; subst; split; [eapply prepared_arguments_scoped; eassumption|exact I].
 - destruct(prepare_read_arguments env args)eqn:A; [|discriminate]; destruct(prepare_read_source env body n)as[[b nb]|]eqn:B; inversion Run; subst.
   destruct(IH _ _ _ _ B)as[Scope Free]; split; [split; [eapply prepared_arguments_scoped; eassumption|exact Scope]|exact Free].
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate]; destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   destruct(IHa _ _ _ _ A); destruct(IHb _ _ _ _ B); cbn; auto.
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate]; destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   destruct(IHa _ _ _ _ A); destruct(IHb _ _ _ _ B); cbn; auto.
 - eapply IH; eassumption.
 - destruct(prepare_bound_read env g)eqn:G; [|discriminate]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate];
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst.
   destruct(IHa _ _ _ _ A); destruct(IHb _ _ _ _ B); cbn; split; [split; [eapply prepared_bound_scoped; eassumption|auto]|auto].
Qed.
Theorem scoped_read_source_prepares f :forall env n,read_formula_scoped(length env)f ->exists out next,prepare_read_source env f n=Some(out,next).
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros env n Scope; cbn in Scope|-*.
 - destruct(@scoped_arguments_prepare args env Scope)as[args' A]; rewrite A; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(@scoped_arguments_prepare args env A)as[args' R]; destruct(IH env n B)as[body'[nb P]]; rewrite R,P; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env n A)as[fa[na Ra]]; destruct(IHb env na B)as[fb[nb Rb]]; rewrite Ra,Rb; eexists; eexists; reflexivity.
 - destruct Scope as[A B]; destruct(IHa env n A)as[fa[na Ra]]; destruct(IHb env na B)as[fb[nb Rb]]; rewrite Ra,Rb; eexists; eexists; reflexivity.
 - apply(IH(Sym n::env)(S n)),Scope.
 - destruct Scope as[G[A B]]; destruct(scoped_bound_prepares g env G)as[g' Rg];
   destruct(IHa env n A)as[fa[na Ra]]; destruct(IHb env na B)as[fb[nb Rb]]; rewrite Rg,Ra,Rb; eexists; eexists; reflexivity.
Qed.
Theorem read_source_preparation_equivalent pred nl rho env f start out next w p :
 below start(terms_vars env) ->below start(read_formula_vars f) ->prepare_read_source env f start=Some(out,next) ->
 (read_source_meaning pred nl rho(map(denote rho)env)w f p <->
 exists rho',agrees_below start rho rho' /\read_source_meaning pred nl rho'[]w out p).
Proof.
 intros Env Vars Run; split; [eapply prepare_read_source_realizes; eassumption|].
 intros[rho'[Agree Meaning]]; eapply read_source_shift with(rho:=rho'); [exact Env|exact Vars| |].
 - intros x Lt; symmetry; apply Agree,Lt.
 - eapply prepare_read_source_reflects; eassumption.
Qed.
