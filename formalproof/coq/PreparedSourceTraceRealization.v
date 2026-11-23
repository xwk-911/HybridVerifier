From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
 ProductionBinders BoundReadExpressions ReadArguments ReadBindingPreparation ReadSourceAssertions ReadSourcePreparation
 BoundValueReadTrace PreparedReadTrace SourceValueReadTrace PreparedSourceReadTrace.
Import ListNotations.
Set Implicit Arguments.
Lemma source_value_trace_shift f pred nl rho rho' env w p reads n :
 below n(terms_vars env) ->below n(read_formula_vars f) ->agrees_below n rho rho' ->
 source_value_trace pred nl rho(map(denote rho)env)w f p reads ->
 source_value_trace pred nl rho'(map(denote rho')env)w f p reads.
Proof.
 intros Env Vars Agree Trace; rewrite <-(@env_agree rho rho' env(bounded_agreement Env Agree)).
 eapply source_value_trace_agree; [exact(bounded_agreement Vars Agree)|exact Trace].
Qed.
Theorem prepare_source_value_trace_realizes f :forall pred nl rho env n out next w p reads,
 below n(terms_vars env) ->below n(read_formula_vars f) ->prepare_read_source env f n=Some(out,next) ->
 source_value_trace pred nl rho(map(denote rho)env)w f p reads ->
 exists rho',agrees_below n rho rho' /\source_value_trace pred nl rho'[]w out p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl rho env n out next w p reads Env Vars Run Trace; cbn in Run,Vars,Trace.
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; inversion Run; subst out next.
   exists rho; split; [intros x H; reflexivity|]. destruct Trace as[values[Eval Atom]].
   exists values; split; [apply(@prepared_arguments_value_trace args env args' rho w values reads A),Eval|exact Atom].
 - apply below_app in Vars as[A B]; destruct(prepare_read_arguments env args)as[args'|]eqn:R; [|discriminate].
   destruct(prepare_read_source env body n)as[[body' nb]|]eqn:P; inversion Run; subst out next.
   destruct Trace as[values[head[tail[Eval[NL[Body Eq]]]]]].
   destruct(IH pred nl rho env n body' nb w p tail Env B P Body)as[rho'[Agree Body']].
   exists rho'; split; [exact Agree|]. exists values,head,tail; split.
   + eapply argument_value_trace_agree.
     * apply(@prepared_arguments_value_trace args env args' rho w values head R),Eval.
     * exact(bounded_agreement(@prepared_arguments_vars args env args' n Env A R)Agree).
   + split; [exact NL|]. split; [exact Body'|exact Eq].
 - apply below_app in Vars as[A B]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate].
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst out next.
   destruct Trace as[pa[pb[ra[rb[D[J[Ta[Tb Eq]]]]]]]].
   pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le.
   destruct(IHa pred nl rho env n fa na w pa ra Env A Ra Ta)as[rho1[Ag1 T1]].
   assert(source_value_trace pred nl rho1(map(denote rho1)env)w b pb rb)as Tb1 by(eapply source_value_trace_shift; eassumption).
   destruct(IHb pred nl rho1 env na fb nb w pb rb(@below_mono n na _ Le Env)(@below_mono n na _ Le B)Rb Tb1)as[rho2[Ag2 T2]].
   exists rho2; split; [intros x H; rewrite Ag2; [apply Ag1,H|lia]|].
   exists pa,pb,ra,rb; split; [exact D|]. split; [exact J|]. split.
   + eapply source_value_trace_agree; [exact(bounded_agreement(@prepare_read_source_bounded a env n fa na Env A Ra)Ag2)|exact T1].
   + split; [exact T2|exact Eq].
 - apply below_app in Vars as[A B]; destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate].
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst out next.
   destruct Trace as[Ta|Tb].
   + destruct(IHa pred nl rho env n fa na w p reads Env A Ra Ta)as[rho'[Agree Result]].
     exists rho'; split; [exact Agree|left; exact Result].
   + pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le.
     destruct(IHb pred nl rho env na fb nb w p reads(@below_mono n na _ Le Env)(@below_mono n na _ Le B)Rb Tb)as[rho'[Agree Result]].
     exists rho'; split; [intros x Lt; apply Agree; lia|right; exact Result].
 - destruct Trace as[v Body]; set(rho1:=assign_symbol rho n v).
   assert(agrees_below n rho rho1)as Agree by(intros x Lt; unfold rho1,assign_symbol; destruct(Nat.eq_dec x n); subst; [lia|reflexivity]).
   assert(rho1 n=v)as Fresh by(unfold rho1,assign_symbol; destruct(Nat.eq_dec n n); congruence).
   assert(below(S n)(terms_vars(Sym n::env)))as Env1 by(intros x[<-|H]; [lia|specialize(Env x H); lia]).
   assert(source_value_trace pred nl rho1(map(denote rho1)(Sym n::env))w body p reads)as Body1.
   { cbn; rewrite Fresh,<-(@env_agree rho rho1 env(bounded_agreement Env Agree)).
     eapply source_value_trace_agree; [exact(bounded_agreement Vars Agree)|exact Body]. }
   destruct(IH pred nl rho1(Sym n::env)(S n)out next w p reads Env1(@below_mono n(S n)_(Nat.le_succ_diag_r n)Vars)Run Body1)as[rho2[Ag2 Result]].
   exists rho2; split; [intros x H; rewrite Ag2; [apply Agree,H|lia]|exact Result].
 - apply below_app in Vars as[G Rest]; apply below_app in Rest as[A B].
   destruct(prepare_bound_read env g)as[g'|]eqn:Rg; [|discriminate].
   destruct(prepare_read_source env a n)as[[fa na]|]eqn:Ra; [|discriminate].
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:Rb; inversion Run; subst out next.
   destruct Trace as[v[head[tail[Eval[Body Eq]]]]].
   assert(bound_value_reads rho[]w g' v head)as Eval' by(apply(@prepared_bound_value_trace g env g' rho w v head Rg),Eval).
   pose proof(@prepared_bound_vars g env g' n Env G Rg)as GuardBound.
   destruct(Nat.eqb v 0)eqn:Zero.
   + pose proof(@prepare_read_source_monotone a env n fa na Ra)as Le.
     destruct(IHb pred nl rho env na fb nb w p tail(@below_mono n na _ Le Env)(@below_mono n na _ Le B)Rb Body)as[rho'[Agree Result]].
     assert(agrees_below n rho rho')as Agree0 by(intros x Lt; apply Agree; lia).
     exists rho'; split; [exact Agree0|]. exists v,head,tail; split.
     * eapply bound_value_reads_agree; [exact Eval'|exact(bounded_agreement GuardBound Agree0)].
     * split; [rewrite Zero; exact Result|exact Eq].
   + destruct(IHa pred nl rho env n fa na w p tail Env A Ra Body)as[rho'[Agree Result]].
     exists rho'; split; [exact Agree|]. exists v,head,tail; split.
     * eapply bound_value_reads_agree; [exact Eval'|exact(bounded_agreement GuardBound Agree)].
     * split; [rewrite Zero; exact Result|exact Eq].
Qed.
Theorem source_preparation_trace_equivalent pred nl rho env f start out next w p reads :
 below start(terms_vars env) ->below start(read_formula_vars f) ->prepare_read_source env f start=Some(out,next) ->
 (source_value_trace pred nl rho(map(denote rho)env)w f p reads <->
 exists rho',agrees_below start rho rho' /\source_value_trace pred nl rho'[]w out p reads).
Proof.
 intros Env Vars Run; split; [eapply prepare_source_value_trace_realizes; eassumption|].
 intros[rho'[Agree Trace]]; eapply source_value_trace_shift with(rho:=rho'); [exact Env|exact Vars| |].
 - intros x Lt; symmetry; apply Agree,Lt.
 - eapply prepared_source_value_trace_reflect; eassumption.
Qed.
Theorem scoped_source_trace_prepares pred nl rho env f start w p reads :
 read_formula_scoped(length env)f ->below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace pred nl rho(map(denote rho)env)w f p reads ->
 exists out next rho',prepare_read_source env f start=Some(out,next) /\agrees_below start rho rho' /\
 source_value_trace pred nl rho'[]w out p reads.
Proof.
 intros Scope Env Vars Trace; destruct(scoped_read_source_prepares f env start Scope)as[out[next Run]].
 destruct(@prepare_source_value_trace_realizes f pred nl rho env start out next w p reads Env Vars Run Trace)as[rho'[Agree Result]].
 exists out,next,rho'; auto.
Qed.
