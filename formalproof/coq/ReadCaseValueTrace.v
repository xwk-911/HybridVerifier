From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourceCases ReadCaseArguments BoundValueReadTrace.
Import ListNotations.
Set Implicit Arguments.
Definition same_read_addresses (a b:list nat) :=forall x,In x a <->In x b.
Lemma same_read_addresses_refl a :same_read_addresses a a.
Proof. intro x; reflexivity. Qed.
Lemma same_read_addresses_sym a b :same_read_addresses a b ->same_read_addresses b a.
Proof. unfold same_read_addresses; firstorder. Qed.
Lemma same_read_addresses_trans a b c :same_read_addresses a b ->same_read_addresses b c ->same_read_addresses a c.
Proof. unfold same_read_addresses; firstorder. Qed.
Lemma same_read_addresses_app a b c d :same_read_addresses a b ->same_read_addresses c d ->same_read_addresses(a++c)(b++d).
Proof. intros A B x; rewrite !in_app_iff,(A x),(B x); reflexivity. Qed.
Fixpoint spine_value_trace pred rho env w spine p reads :=match spine with
| ReadLeaf kind args=>exists values,argument_value_reads rho env w args values reads /\read_atom_meaning pred kind values w p
| ReadJoin a b=>exists pa pb ra rb,disjoint pa pb /\joins pa pb p /\
 spine_value_trace pred rho env w a pa ra /\spine_value_trace pred rho env w b pb rb /\reads=ra++rb
end.
Definition condition_value_trace nl rho env w condition reads :=match condition with
| ReadNLCondition id args=>exists values,argument_value_reads rho env w args values reads /\nl id values w
| ReadGuardCondition g positive=>exists v,bound_value_reads rho env w g v reads /\(if positive then v<>0 else v=0)
end.
Fixpoint conditions_value_trace nl rho env w cs reads :=match cs with
| []=>reads=[]
| c::cs=>exists head tail,condition_value_trace nl rho env w c head /\conditions_value_trace nl rho env w cs tail /\reads=head++tail
end.
Definition case_value_trace pred nl rho env w c p reads :=exists resource_reads condition_reads,
 spine_value_trace pred rho env w(read_case_spine c)p resource_reads /\
 conditions_value_trace nl rho env w(read_case_conditions c)condition_reads /\reads=resource_reads++condition_reads.
Lemma conditions_value_trace_app nl rho env w a :forall b reads,
 conditions_value_trace nl rho env w(a++b)reads <->exists ra rb,
 conditions_value_trace nl rho env w a ra /\conditions_value_trace nl rho env w b rb /\reads=ra++rb.
Proof.
 induction a as[|c a IH]; intros b reads; cbn.
 - split; [intro T; exists [],reads; auto|intros[ra[rb[-> [T ->]]]]; exact T].
 - split.
   + intros[h[t[H[T Eq]]]]; apply IH in T as[ra[rb[A[B E]]]].
     exists(h++ra),rb; split; [exists h,ra; auto|]. split; [exact B|rewrite Eq,E,app_assoc; reflexivity].
   + intros[ra[rb[[h[t[H[T E]]]][B Eq]]]]; exists h,(t++rb); split; [exact H|].
     split; [apply IH; exists t,rb; auto|rewrite Eq,E,app_assoc; reflexivity].
Qed.
Lemma case_value_trace_combine pred nl rho env w a b pa pb p ra rb :
 disjoint pa pb ->joins pa pb p ->case_value_trace pred nl rho env w a pa ra ->case_value_trace pred nl rho env w b pb rb ->
 exists reads,case_value_trace pred nl rho env w(combine_read_cases a b)p reads /\same_read_addresses(ra++rb)reads.
Proof.
 intros D J[sa[ca[A[CA ->]]]][sb[cb[B[CB ->]]]].
 exists((sa++sb)++(ca++cb)); split.
 - exists(sa++sb),(ca++cb); split; [exists pa,pb,sa,sb; auto|]. split; [apply conditions_value_trace_app; exists ca,cb; auto|reflexivity].
 - intro x; repeat rewrite in_app_iff; tauto.
Qed.
Lemma case_value_trace_combine_inv pred nl rho env w a b p reads :
 case_value_trace pred nl rho env w(combine_read_cases a b)p reads ->
 exists pa pb ra rb,disjoint pa pb /\joins pa pb p /\case_value_trace pred nl rho env w a pa ra /\
 case_value_trace pred nl rho env w b pb rb /\same_read_addresses reads(ra++rb).
Proof.
 intros[rs[cs[[pa[pb[sa[sb[D[J[A[B Eq]]]]]]]][C E]]]].
 apply conditions_value_trace_app in C as[ca[cb[CA[CB EC]]]].
 exists pa,pb,(sa++ca),(sb++cb); split; [exact D|]. split; [exact J|].
 split; [exists sa,ca; auto|]. split; [exists sb,cb; auto|].
 rewrite E,Eq,EC; intro x; repeat rewrite in_app_iff; tauto.
Qed.
Lemma case_value_trace_condition pred nl rho env w c condition p head tail :
 condition_value_trace nl rho env w condition head ->case_value_trace pred nl rho env w c p tail ->
 exists reads,case_value_trace pred nl rho env w(add_read_condition condition c)p reads /\same_read_addresses(head++tail)reads.
Proof.
 intros H[rs[cs[R[C ->]]]]; exists(rs++(head++cs)); split.
 - exists rs,(head++cs); split; [exact R|]. split; [exists head,cs; auto|reflexivity].
 - intro x; repeat rewrite in_app_iff; tauto.
Qed.
Lemma case_value_trace_condition_inv pred nl rho env w c condition p reads :
 case_value_trace pred nl rho env w(add_read_condition condition c)p reads ->
 exists head tail,condition_value_trace nl rho env w condition head /\case_value_trace pred nl rho env w c p tail /\same_read_addresses reads(head++tail).
Proof.
 intros[rs[cs[R[[head[rest[H[C Eq]]]]E]]]]; exists head,(rs++rest); split; [exact H|].
 split; [exists rs,rest; auto|]. rewrite E,Eq; intro x; repeat rewrite in_app_iff; tauto.
Qed.
Lemma argument_value_reads_app rho env w a va ra b vb rb :argument_value_reads rho env w a va ra ->argument_value_reads rho env w b vb rb ->
 argument_value_reads rho env w(a++b)(va++vb)(ra++rb).
Proof. intros A B; induction A; cbn; [exact B|rewrite <-app_assoc; constructor; assumption]. Qed.
Lemma argument_value_reads_split rho env w a :forall b values reads,argument_value_reads rho env w(a++b)values reads ->
 exists ra rb,argument_value_reads rho env w a(firstn(length a)values)ra /\
 argument_value_reads rho env w b(skipn(length a)values)rb /\reads=ra++rb.
Proof.
 induction a as[|e a IH]; intros b values reads Trace; cbn in *.
 - exists [],reads; split; [constructor|auto].
 - inversion Trace as[|ee rest v vs head tail Head Tail]; subst.
   destruct(IH b vs tail Tail)as[ra[rb[A[B Eq]]]]. exists(head++ra),rb; split; [constructor; assumption|].
   split; [exact B|rewrite Eq,app_assoc; reflexivity].
Qed.
Theorem spine_value_trace_arguments spine :forall pred rho env w p reads,
 spine_value_trace pred rho env w spine p reads <->exists values,
 argument_value_reads rho env w(read_spine_arguments spine)values reads /\read_spine_values pred w spine values p.
Proof.
 induction spine as[k args|a IHa b IHb]; intros pred rho env w p reads; cbn[spine_value_trace read_spine_arguments read_spine_values]; [reflexivity|].
 split.
 - intros[pa[pb[ra[rb[D[J[A[B ->]]]]]]]]; apply IHa in A as[va[Ta A]]; apply IHb in B as[vb[Tb B]].
   exists(va++vb); split; [apply argument_value_reads_app; assumption|].
   destruct(@firstn_evaluated_append rho env w(read_spine_arguments a)va vb(argument_value_reads_erases Ta))as[F S].
   rewrite F,S; exists pa,pb; auto.
 - intros[values[Trace[pa[pb[D[J[A B]]]]]]].
   destruct(@argument_value_reads_split rho env w(read_spine_arguments a)(read_spine_arguments b)values reads Trace)as[ra[rb[Ta[Tb Eq]]]].
   exists pa,pb,ra,rb; split; [exact D|]. split; [exact J|]. split; [apply IHa; eexists; eauto|].
   split; [apply IHb; eexists; eauto|exact Eq].
Qed.
Lemma condition_value_trace_arguments nl rho env w c reads :condition_value_trace nl rho env w c reads <->exists values,
 argument_value_reads rho env w(read_condition_arguments c)values reads /\read_condition_values nl w c values.
Proof.
 destruct c as[id args|g positive]; cbn; [reflexivity|]; split.
 - intros[v[T Test]]; exists[v]; split; [rewrite <-app_nil_r with(l:=reads); constructor; [exact T|constructor]|exact Test].
 - intros[values[T Test]]; inversion T as[|e rest v vs head tail Head Tail]; subst.
   inversion Tail; subst; rewrite app_nil_r; exists v; auto.
Qed.
Theorem conditions_value_trace_arguments cs :forall nl rho env w reads,
 conditions_value_trace nl rho env w cs reads <->exists values,
 argument_value_reads rho env w(read_conditions_arguments cs)values reads /\read_conditions_values nl w cs values.
Proof.
 induction cs as[|c cs IH]; intros nl rho env w reads; cbn[conditions_value_trace read_conditions_arguments flat_map read_conditions_values].
 - split; [intro E; subst; exists []; split; [constructor|reflexivity]|intros[values[T E]]; inversion T; reflexivity].
 - split.
   + intros[head[tail[H[T ->]]]]; apply condition_value_trace_arguments in H as[va[Ta A]]; apply IH in T as[vb[Tb B]].
     exists(va++vb); split; [apply argument_value_reads_app; assumption|].
     destruct(@firstn_evaluated_append rho env w(read_condition_arguments c)va vb(argument_value_reads_erases Ta))as[F S]; rewrite F,S; auto.
   + intros[values[Trace[A B]]].
     destruct(@argument_value_reads_split rho env w(read_condition_arguments c)(read_conditions_arguments cs)values reads Trace)as[ra[rb[Ta[Tb Eq]]]].
     exists ra,rb; split; [apply condition_value_trace_arguments; eexists; eauto|]. split; [apply IH; eexists; eauto|exact Eq].
Qed.
Theorem case_value_trace_arguments pred nl rho env w c p reads :case_value_trace pred nl rho env w c p reads <->exists values,
 argument_value_reads rho env w(read_case_arguments c)values reads /\read_case_values pred nl w c values p.
Proof.
 unfold case_value_trace,read_case_arguments,read_case_values; split.
 - intros[rs[cs[R[C ->]]]]; apply spine_value_trace_arguments in R as[va[Ta A]]; apply conditions_value_trace_arguments in C as[vb[Tb B]].
   exists(va++vb); split; [apply argument_value_reads_app; assumption|].
   destruct(@firstn_evaluated_append rho env w(read_spine_arguments(read_case_spine c))va vb(argument_value_reads_erases Ta))as[F S]; rewrite F,S; auto.
 - intros[values[Trace[A B]]].
   destruct(@argument_value_reads_split rho env w(read_spine_arguments(read_case_spine c))(read_conditions_arguments(read_case_conditions c))values reads Trace)as[ra[rb[Ta[Tb Eq]]]].
   exists ra,rb; split; [apply spine_value_trace_arguments; eexists; eauto|]. split; [apply conditions_value_trace_arguments; eexists; eauto|exact Eq].
Qed.
