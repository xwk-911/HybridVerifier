From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedSupport BoundReadExpressions ReadArguments ReadSourceAssertions BoundValueReadTrace PreparedReadTrace.
Import ListNotations.
Set Implicit Arguments.
Fixpoint source_value_trace pred nl rho env w f p reads :Prop :=match f with
| ReadAtom kind args=>exists values,argument_value_reads rho env w args values reads /\read_atom_meaning pred kind values w p
| ReadNL id args body=>exists values head tail,argument_value_reads rho env w args values head /\
 nl id values w /\source_value_trace pred nl rho env w body p tail /\reads=head++tail
| ReadSep a b=>exists pa pb ra rb,disjoint pa pb /\joins pa pb p /\
 source_value_trace pred nl rho env w a pa ra /\source_value_trace pred nl rho env w b pb rb /\reads=ra++rb
| ReadOr a b=>source_value_trace pred nl rho env w a p reads \/source_value_trace pred nl rho env w b p reads
| ReadExists body=>exists v,source_value_trace pred nl rho(v::env)w body p reads
| ReadIf guard a b=>exists v head tail,bound_value_reads rho env w guard v head /\
 (if Nat.eqb v 0 then source_value_trace pred nl rho env w b p tail else source_value_trace pred nl rho env w a p tail) /\reads=head++tail
end.
Theorem source_value_trace_erases f :forall pred nl rho env w p reads,
 source_value_trace pred nl rho env w f p reads ->read_source_meaning pred nl rho env w f p.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred nl rho env w p reads Trace; cbn in Trace|-*.
 - destruct Trace as[values[Eval Atom]]; exists values; split; [eapply argument_value_reads_erases; exact Eval|exact Atom].
 - destruct Trace as[values[head[tail[Eval[NL[Body Eq]]]]]]; exists values; split; [eapply argument_value_reads_erases; exact Eval|].
   split; [exact NL|eapply IH; exact Body].
 - destruct Trace as[pa[pb[ra[rb[D[J[A[B Eq]]]]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|].
   split; [eapply IHa; exact A|eapply IHb; exact B].
 - destruct Trace as[A|B]; [left; eapply IHa; exact A|right; eapply IHb; exact B].
 - destruct Trace as[v Body]; exists v; eapply IH; exact Body.
 - destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; exists v; split; [eapply bound_value_reads_erases; exact Eval|].
   destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; exact Body.
Qed.
Theorem source_meaning_has_value_trace f :forall pred nl rho env w p,
 read_source_meaning pred nl rho env w f p ->exists reads,source_value_trace pred nl rho env w f p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred nl rho env w p Meaning; cbn in Meaning|-*.
 - destruct Meaning as[values[Eval Atom]]; destruct(arguments_evaluation_value_reads Eval)as[reads Trace]; exists reads,values; auto.
 - destruct Meaning as[values[Eval[NL Body]]]; destruct(arguments_evaluation_value_reads Eval)as[head Head].
   destruct(IH pred nl rho env w p Body)as[tail Tail]; exists(head++tail),values,head,tail; auto.
 - destruct Meaning as[pa[pb[D[J[A B]]]]]; destruct(IHa pred nl rho env w pa A)as[ra ATrace]; destruct(IHb pred nl rho env w pb B)as[rb BTrace].
   exists(ra++rb),pa,pb,ra,rb; auto.
 - destruct Meaning as[A|B]; [destruct(IHa pred nl rho env w p A)as[reads Trace]|destruct(IHb pred nl rho env w p B)as[reads Trace]];
   exists reads; auto.
 - destruct Meaning as[v Body]; destruct(IH pred nl rho(v::env)w p Body)as[reads Trace]; exists reads,v; exact Trace.
 - destruct Meaning as[v[Eval Body]]; destruct(bound_evaluation_value_reads Eval)as[head Head].
   destruct(Nat.eqb v 0)eqn:E.
   + destruct(IHb pred nl rho env w p Body)as[tail Tail]; exists(head++tail),v,head,tail; rewrite E; auto.
   + destruct(IHa pred nl rho env w p Body)as[tail Tail]; exists(head++tail),v,head,tail; rewrite E; auto.
Qed.
Theorem source_value_trace_agree f :forall pred nl rho rho' env w p reads,
 agree_on(read_formula_vars f)rho rho' ->
 source_value_trace pred nl rho env w f p reads ->source_value_trace pred nl rho' env w f p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl rho rho' env w p reads Agree Trace; cbn in Agree,Trace|-*.
 - destruct Trace as[values[Eval Atom]]; exists values; split; [eapply argument_value_trace_agree; eassumption|exact Atom].
 - apply agree_app in Agree as[A B]; destruct Trace as[values[head[tail[Eval[NL[Body Eq]]]]]].
   exists values,head,tail; split; [eapply argument_value_trace_agree; eassumption|]. split; [exact NL|].
   split; [eapply IH; eassumption|exact Eq].
 - apply agree_app in Agree as[A B]; destruct Trace as[pa[pb[ra[rb[D[J[Ta[Tb Eq]]]]]]]].
   exists pa,pb,ra,rb; split; [exact D|]. split; [exact J|]. split; [eapply IHa; eassumption|]. split; [eapply IHb; eassumption|exact Eq].
 - apply agree_app in Agree as[A B]; destruct Trace as[Ta|Tb]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Trace as[v Body]; exists v; eapply IH; eassumption.
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; exists v,head,tail; split; [eapply bound_value_reads_agree; eassumption|].
   split; [destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption|exact Eq].
Qed.
