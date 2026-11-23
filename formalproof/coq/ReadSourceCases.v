From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation.
Import ListNotations.
Set Implicit Arguments.
(* Preserve the separation tree: arbitrary predicate interpretations need not
   identify intensionally different, pointwise-equal permission functions. *)
Inductive read_resource_spine := ReadLeaf(kind:read_atom_kind)(args:list bound_expr)
 |ReadJoin(left right:read_resource_spine).
Fixpoint read_spine_meaning pred rho env w spine p :=match spine with
 |ReadLeaf kind args=>exists values,arguments_evaluate rho env w args values /\read_atom_meaning pred kind values w p
 |ReadJoin a b=>exists pa pb,disjoint pa pb /\joins pa pb p /\read_spine_meaning pred rho env w a pa /\read_spine_meaning pred rho env w b pb end.
Inductive read_condition := ReadNLCondition(id:nat)(args:list bound_expr) |ReadGuardCondition(guard:bound_expr)(positive:bool).
Definition read_condition_meaning nl rho env w condition :=match condition with
 |ReadNLCondition id args=>exists values,arguments_evaluate rho env w args values /\nl id values w
 |ReadGuardCondition g positive=>exists value,bound_evaluates rho env w g value /\(if positive then value<>0 else value=0)end.
Record read_source_case :=ReadSourceCase {read_case_spine:read_resource_spine;read_case_conditions:list read_condition}.
Definition read_case_meaning pred nl rho env w c p :=read_spine_meaning pred rho env w(read_case_spine c)p /\
 Forall(read_condition_meaning nl rho env w)(read_case_conditions c).
Definition read_cases_meaning pred nl rho env w cases p :=exists c,In c cases /\read_case_meaning pred nl rho env w c p.
Definition combine_read_cases a b :=ReadSourceCase(ReadJoin(read_case_spine a)(read_case_spine b))(read_case_conditions a++read_case_conditions b).
Definition product_read_cases left right :=flat_map(fun a=>map(combine_read_cases a)right)left.
Definition add_read_condition condition c :=ReadSourceCase(read_case_spine c)(condition::read_case_conditions c).
Fixpoint normalize_read_source f :option(list read_source_case) :=match f with
 |ReadAtom kind args=>Some[ReadSourceCase(ReadLeaf kind args)[]]
 |ReadNL id args body=>option_map(map(add_read_condition(ReadNLCondition id args)))(normalize_read_source body)
 |ReadSep a b=>match normalize_read_source a,normalize_read_source b with Some a,Some b=>Some(product_read_cases a b)|_,_=>None end
 |ReadOr a b=>match normalize_read_source a,normalize_read_source b with Some a,Some b=>Some(a++b)|_,_=>None end
 |ReadExists _=>None
 |ReadIf g a b=>match normalize_read_source a,normalize_read_source b with Some a,Some b=>Some
   (map(add_read_condition(ReadGuardCondition g true))a++map(add_read_condition(ReadGuardCondition g false))b)|_,_=>None end end.
Lemma read_case_combination pred nl rho env w a b p :read_case_meaning pred nl rho env w(combine_read_cases a b)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\read_case_meaning pred nl rho env w a pa /\read_case_meaning pred nl rho env w b pb.
Proof.
 unfold read_case_meaning,combine_read_cases; cbn[read_case_spine read_case_conditions read_spine_meaning]; rewrite Forall_app.
 split; [intros[[pa[pb[D[J[A B]]]]][Ca Cb]]; exists pa,pb; auto|intros[pa[pb[D[J[[A Ca][B Cb]]]]]]; split; [exists pa,pb; auto|auto]].
Qed.
Lemma read_cases_product pred nl rho env w left right p :read_cases_meaning pred nl rho env w(product_read_cases left right)p <->
 exists pa pb,disjoint pa pb /\joins pa pb p /\read_cases_meaning pred nl rho env w left pa /\read_cases_meaning pred nl rho env w right pb.
Proof.
 split.
 - intros[c[Member Meaning]]; apply in_flat_map in Member as[a[Ma Member]]; apply in_map_iff in Member as[b[<- Mb]].
   apply read_case_combination in Meaning as[pa[pb[D[J[A B]]]]]; exists pa,pb; split; [exact D|]. split; [exact J|]. split; [exists a|exists b]; auto.
 - intros[pa[pb[D[J[[a[Ma A]][b[Mb B]]]]]]]; exists(combine_read_cases a b); split.
   + apply in_flat_map; exists a; split; [exact Ma|apply in_map,Mb].
   + apply read_case_combination; exists pa,pb; auto.
Qed.
Lemma read_cases_append pred nl rho env w left right p :read_cases_meaning pred nl rho env w(left++right)p <->
 read_cases_meaning pred nl rho env w left p \/read_cases_meaning pred nl rho env w right p.
Proof. unfold read_cases_meaning; setoid_rewrite in_app_iff; firstorder. Qed.
Lemma read_cases_condition pred nl rho env w condition cases p :
 read_cases_meaning pred nl rho env w(map(add_read_condition condition)cases)p <->
 read_condition_meaning nl rho env w condition /\read_cases_meaning pred nl rho env w cases p.
Proof.
 split.
 - intros[c[Member[Spine Conditions]]]; apply in_map_iff in Member as[old[<- Member]]; inversion Conditions; subst.
   split; [assumption|exists old; split; [exact Member|split; assumption]].
 - intros[Cond[c[Member[Spine Conditions]]]]; exists(add_read_condition condition c); split; [apply in_map,Member|].
   split; [exact Spine|constructor; assumption].
Qed.
Theorem normalized_read_source_meaning f :forall cases pred nl rho env w p,normalize_read_source f=Some cases ->
 (read_cases_meaning pred nl rho env w cases p <->read_source_meaning pred nl rho env w f p).
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros cases pred nl rho env w p Run; cbn in Run.
 - inversion Run; subst; split.
   + intros[c[[<-|[]][Meaning Conditions]]]; exact Meaning.
   + intro Meaning; eexists; split; [left; reflexivity|split; [exact Meaning|constructor]].
 - destruct(normalize_read_source body)as[cs|]eqn:B; inversion Run; subst; rewrite read_cases_condition,(IH cs pred nl rho env w p eq_refl).
   cbn[read_condition_meaning read_source_meaning]; firstorder.
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst.
   rewrite read_cases_product; cbn[read_source_meaning]. setoid_rewrite(IHa ca pred nl rho env w _ eq_refl); setoid_rewrite(IHb cb pred nl rho env w _ eq_refl); reflexivity.
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst.
   rewrite read_cases_append,(IHa ca pred nl rho env w p eq_refl),(IHb cb pred nl rho env w p eq_refl); reflexivity.
 - discriminate.
 - destruct(normalize_read_source a)as[ca|]eqn:A; destruct(normalize_read_source b)as[cb|]eqn:B; inversion Run; subst.
   rewrite read_cases_append,!read_cases_condition,(IHa ca pred nl rho env w p eq_refl),(IHb cb pred nl rho env w p eq_refl).
   cbn[read_condition_meaning read_source_meaning]; split.
   + intros[[[v[Eval Nonzero]]Body]|[[v[Eval Zero]]Body]]; exists v; split; [exact Eval| |exact Eval|].
     * destruct(Nat.eqb v 0)eqn:E; [apply Nat.eqb_eq in E; contradiction|exact Body].
     * subst v; exact Body.
   + intros[v[Eval Body]]; destruct(Nat.eqb v 0)eqn:E; [right; apply Nat.eqb_eq in E|left; apply Nat.eqb_neq in E]; split; [exists v; auto|exact Body|exists v; auto|exact Body].
Qed.
Theorem binder_free_read_source_normalizes f :read_binder_free f ->exists cases,normalize_read_source f=Some cases.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; cbn; intro Free.
 - eexists; reflexivity.
 - destruct(IH Free)as[cs Run]; rewrite Run; eexists; reflexivity.
 - destruct Free as[A B]; destruct(IHa A)as[ca Ra]; destruct(IHb B)as[cb Rb]; rewrite Ra,Rb; eexists; reflexivity.
 - destruct Free as[A B]; destruct(IHa A)as[ca Ra]; destruct(IHb B)as[cb Rb]; rewrite Ra,Rb; eexists; reflexivity.
 - contradiction.
 - destruct Free as[A B]; destruct(IHa A)as[ca Ra]; destruct(IHb B)as[cb Rb]; rewrite Ra,Rb; eexists; reflexivity.
Qed.
