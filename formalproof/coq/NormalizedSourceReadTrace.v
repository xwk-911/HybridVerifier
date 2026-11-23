From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceCases ReadCaseArguments BoundValueReadTrace
 SourceValueReadTrace ReadCaseValueTrace.
Import ListNotations.
Set Implicit Arguments.
Theorem normalized_source_trace_realizes f :forall cases pred nl rho env w p reads,
 normalize_read_source f=Some cases ->source_value_trace pred nl rho env w f p reads ->
 exists c actual,In c cases /\case_value_trace pred nl rho env w c p actual /\same_read_addresses reads actual.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros cases pred nl rho env w p reads Run Trace; cbn in Run,Trace.
 - inversion Run; subst cases; exists(ReadSourceCase(ReadLeaf k args)[]),reads; split; [left; reflexivity|].
   split; [exists reads,[]; split; [exact Trace|split; [reflexivity|rewrite app_nil_r; reflexivity]]|apply same_read_addresses_refl].
 - destruct(normalize_read_source body)as[cs|]eqn:B; inversion Run; subst cases.
   destruct Trace as[values[head[tail[Eval[NL[Body Eq]]]]]].
   destruct(IH cs pred nl rho env w p tail eq_refl Body)as[c[actual[Member[CT Same]]]].
   assert(condition_value_trace nl rho env w(ReadNLCondition id args)head)as Cond by(exists values; auto).
   destruct(@case_value_trace_condition pred nl rho env w c(ReadNLCondition id args)p head actual Cond CT)as[result[Result Same']].
   exists(add_read_condition(ReadNLCondition id args)c),result; split; [apply in_map,Member|]. split; [exact Result|].
   rewrite Eq; eapply same_read_addresses_trans; [apply same_read_addresses_app; [apply same_read_addresses_refl|exact Same]|exact Same'].
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst cases.
   destruct Trace as[pa[pb[ra[rb[D[J[Ta[Tb Eq]]]]]]]].
   destruct(IHa ca pred nl rho env w pa ra eq_refl Ta)as[x[xa[Mx[Tx Sx]]]].
   destruct(IHb cb pred nl rho env w pb rb eq_refl Tb)as[y[yb[My[Ty Sy]]]].
   destruct(@case_value_trace_combine pred nl rho env w x y pa pb p xa yb D J Tx Ty)as[result[T S]].
   exists(combine_read_cases x y),result; split.
   + apply in_flat_map; exists x; split; [exact Mx|apply in_map,My].
   + split; [exact T|rewrite Eq; eapply same_read_addresses_trans; [apply same_read_addresses_app; eassumption|exact S]].
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst cases.
   destruct Trace as[Ta|Tb].
   + destruct(IHa ca pred nl rho env w p reads eq_refl Ta)as[c[actual[M[T S]]]]; exists c,actual; split; [apply in_or_app; left; exact M|auto].
   + destruct(IHb cb pred nl rho env w p reads eq_refl Tb)as[c[actual[M[T S]]]]; exists c,actual; split; [apply in_or_app; right; exact M|auto].
 - discriminate.
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst cases.
   destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; destruct(Nat.eqb v 0)eqn:Zero.
   + destruct(IHb cb pred nl rho env w p tail eq_refl Body)as[c[actual[M[T S]]]].
     assert(condition_value_trace nl rho env w(ReadGuardCondition g false)head)as Cond by(exists v; split; [exact Eval|apply Nat.eqb_eq,Zero]).
     destruct(@case_value_trace_condition pred nl rho env w c(ReadGuardCondition g false)p head actual Cond T)as[result[Result Same]].
     exists(add_read_condition(ReadGuardCondition g false)c),result; split; [apply in_or_app; right; apply in_map,M|].
     split; [exact Result|rewrite Eq; eapply same_read_addresses_trans; [apply same_read_addresses_app; [apply same_read_addresses_refl|exact S]|exact Same]].
   + destruct(IHa ca pred nl rho env w p tail eq_refl Body)as[c[actual[M[T S]]]].
     assert(condition_value_trace nl rho env w(ReadGuardCondition g true)head)as Cond by(exists v; split; [exact Eval|apply Nat.eqb_neq,Zero]).
     destruct(@case_value_trace_condition pred nl rho env w c(ReadGuardCondition g true)p head actual Cond T)as[result[Result Same]].
     exists(add_read_condition(ReadGuardCondition g true)c),result; split; [apply in_or_app; left; apply in_map,M|].
     split; [exact Result|rewrite Eq; eapply same_read_addresses_trans; [apply same_read_addresses_app; [apply same_read_addresses_refl|exact S]|exact Same]].
Qed.
Theorem normalized_source_trace_reflect f :forall cases pred nl rho env w c p reads,
 normalize_read_source f=Some cases ->In c cases ->case_value_trace pred nl rho env w c p reads ->
 exists original,source_value_trace pred nl rho env w f p original /\same_read_addresses reads original.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros cases pred nl rho env w c p reads Run Member Trace; cbn in Run.
 - inversion Run; subst cases; destruct Member as[<-|[]]; destruct Trace as[rs[cs[T[C Eq]]]]; cbn in C; subst cs.
   exists rs; split; [exact T|rewrite Eq,app_nil_r; apply same_read_addresses_refl].
 - destruct(normalize_read_source body)as[cs|]eqn:B; inversion Run; subst cases.
   apply in_map_iff in Member as[old[<- M]].
   destruct(@case_value_trace_condition_inv pred nl rho env w old(ReadNLCondition id args)p reads Trace)as[head[tail[Cond[T Same]]]].
   destruct Cond as[values[Eval NL]].
   destruct(IH cs pred nl rho env w old p tail eq_refl M T)as[original[Body S]].
   exists(head++original); split; [exists values,head,original; auto|].
   eapply same_read_addresses_trans; [exact Same|apply same_read_addresses_app; [apply same_read_addresses_refl|exact S]].
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst cases.
   apply in_flat_map in Member as[x[Mx Member]]; apply in_map_iff in Member as[y[<- My]].
   destruct(@case_value_trace_combine_inv pred nl rho env w x y p reads Trace)as[pa[pb[ra[rb[D[J[Ta[Tb Same]]]]]]]].
   destruct(IHa ca pred nl rho env w x pa ra eq_refl Mx Ta)as[oa[Atr Sa]].
   destruct(IHb cb pred nl rho env w y pb rb eq_refl My Tb)as[ob[Btr Sb]].
   exists(oa++ob); split; [exists pa,pb,oa,ob; auto|].
   eapply same_read_addresses_trans; [exact Same|apply same_read_addresses_app; assumption].
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst cases.
   apply in_app_iff in Member as[Ma|Mb].
   + destruct(IHa ca pred nl rho env w c p reads eq_refl Ma Trace)as[original[T S]]; exists original; split; [left; exact T|exact S].
   + destruct(IHb cb pred nl rho env w c p reads eq_refl Mb Trace)as[original[T S]]; exists original; split; [right; exact T|exact S].
 - discriminate.
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst cases.
   apply in_app_iff in Member as[Ma|Mb].
   + apply in_map_iff in Ma as[old[<- M]].
     destruct(@case_value_trace_condition_inv pred nl rho env w old(ReadGuardCondition g true)p reads Trace)as[head[tail[Cond[T Same]]]].
     destruct Cond as[v[Eval Test]]; apply Nat.eqb_neq in Test.
     destruct(IHa ca pred nl rho env w old p tail eq_refl M T)as[original[Body S]].
     exists(head++original); split.
     * exists v,head,original; split; [exact Eval|]. split; [rewrite Test; exact Body|reflexivity].
     * eapply same_read_addresses_trans; [exact Same|apply same_read_addresses_app; [apply same_read_addresses_refl|exact S]].
   + apply in_map_iff in Mb as[old[<- M]].
     destruct(@case_value_trace_condition_inv pred nl rho env w old(ReadGuardCondition g false)p reads Trace)as[head[tail[Cond[T Same]]]].
     destruct Cond as[v[Eval Test]]; change(v=0)in Test; subst v.
     destruct(IHb cb pred nl rho env w old p tail eq_refl M T)as[original[Body S]].
     exists(head++original); split.
     * exists 0,head,original; split; [exact Eval|]. split; [exact Body|reflexivity].
     * eapply same_read_addresses_trans; [exact Same|apply same_read_addresses_app; [apply same_read_addresses_refl|exact S]].
Qed.
Theorem normalized_source_address_sets f cases pred nl rho env w p addresses :normalize_read_source f=Some cases ->
 ((exists reads,source_value_trace pred nl rho env w f p reads /\same_read_addresses addresses reads) <->
 exists c reads,In c cases /\case_value_trace pred nl rho env w c p reads /\same_read_addresses addresses reads).
Proof.
 intro Run; split.
 - intros[reads[T S]]; destruct(@normalized_source_trace_realizes f cases pred nl rho env w p reads Run T)as[c[actual[M[CT Same]]]].
   exists c,actual; split; [exact M|]. split; [exact CT|eapply same_read_addresses_trans; eassumption].
 - intros[c[reads[M[T S]]]]; destruct(@normalized_source_trace_reflect f cases pred nl rho env w c p reads Run M T)as[original[OT Same]].
   exists original; split; [exact OT|eapply same_read_addresses_trans; eassumption].
Qed.
