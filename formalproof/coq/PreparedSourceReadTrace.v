From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadBindingPreparation ReadSourceAssertions ReadSourcePreparation
 BoundValueReadTrace PreparedReadTrace SourceValueReadTrace.
Import ListNotations.
Set Implicit Arguments.
Theorem prepared_source_value_trace_reflect f :forall pred nl rho env n out next w p reads,
 prepare_read_source env f n=Some(out,next) ->source_value_trace pred nl rho[]w out p reads ->
 source_value_trace pred nl rho(map(denote rho)env)w f p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl rho env n out next w p reads Run Trace; cbn in Run|-*.
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; inversion Run; subst out next.
   destruct Trace as[values[Eval Atom]]; exists values; split; [apply(@prepared_arguments_value_trace args env args' rho w values reads A),Eval|exact Atom].
 - destruct(prepare_read_arguments env args)as[args'|]eqn:A; [|discriminate].
   destruct(prepare_read_source env body n)as[[body' nb]|]eqn:B; inversion Run; subst out next.
   destruct Trace as[values[head[tail[Eval[NL[Body Eq]]]]]].
   exists values,head,tail; split; [apply(@prepared_arguments_value_trace args env args' rho w values head A),Eval|].
   split; [exact NL|]. split; [eapply IH; eassumption|exact Eq].
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate].
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst out next.
   destruct Trace as[pa[pb[ra[rb[D[J[Ta[Tb Eq]]]]]]]].
   exists pa,pb,ra,rb; split; [exact D|]. split; [exact J|].
   split; [eapply IHa; eassumption|]. split; [eapply IHb; eassumption|exact Eq].
 - destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate].
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst out next.
   destruct Trace as[Ta|Tb]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - exists(rho n); exact(IH pred nl rho(Sym n::env)(S n)out next w p reads Run Trace).
 - destruct(prepare_bound_read env g)as[g'|]eqn:G; [|discriminate].
   destruct(prepare_read_source env a n)as[[fa na]|]eqn:A; [|discriminate].
   destruct(prepare_read_source env b na)as[[fb nb]|]eqn:B; inversion Run; subst out next.
   destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; exists v,head,tail; split.
   + apply(@prepared_bound_value_trace g env g' rho w v head G),Eval.
   + split; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|exact Eq].
Qed.
