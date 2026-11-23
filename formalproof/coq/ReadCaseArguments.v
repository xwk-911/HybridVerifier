From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments GroupedReadArguments ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases.
Import ListNotations.
Set Implicit Arguments.
Fixpoint read_spine_arguments spine :=match spine with ReadLeaf _ args=>args|ReadJoin a b=>read_spine_arguments a++read_spine_arguments b end.
Definition read_condition_arguments c :=match c with ReadNLCondition _ args=>args|ReadGuardCondition g _=>[g]end.
Definition read_conditions_arguments cs :=flat_map read_condition_arguments cs.
Definition read_case_arguments c :=read_spine_arguments(read_case_spine c)++read_conditions_arguments(read_case_conditions c).
Fixpoint read_spine_values pred w spine values p :=match spine with
 |ReadLeaf kind _=>read_atom_meaning pred kind values w p
 |ReadJoin a b=>exists pa pb,disjoint pa pb /\joins pa pb p /\
   read_spine_values pred w a(firstn(length(read_spine_arguments a))values)pa /\
   read_spine_values pred w b(skipn(length(read_spine_arguments a))values)pb end.
Definition read_condition_values (nl:nl_interpretation) w condition values :=match condition with
 |ReadNLCondition id _=>nl id values w
 |ReadGuardCondition _ positive=>match values with [v]=>if positive then v<>0 else v=0|_=>False end end.
Fixpoint read_conditions_values nl w cs values :=match cs with
 |[]=>values=[]
 |c::cs=>read_condition_values nl w c(firstn(length(read_condition_arguments c))values) /\
   read_conditions_values nl w cs(skipn(length(read_condition_arguments c))values)end.
Definition read_case_values pred nl w c values p :=
 read_spine_values pred w(read_case_spine c)(firstn(length(read_spine_arguments(read_case_spine c)))values)p /\
 read_conditions_values nl w(read_case_conditions c)(skipn(length(read_spine_arguments(read_case_spine c)))values).
Lemma read_condition_arguments_meaning nl rho env w c :read_condition_meaning nl rho env w c <->
 exists values,arguments_evaluate rho env w(read_condition_arguments c)values /\read_condition_values nl w c values.
Proof.
 destruct c as[id args|g positive]; cbn; [reflexivity|]. split.
 - intros[v[Eval Test]]; exists[v]; split; [constructor; [exact Eval|constructor]|exact Test].
 - intros[values[Eval Test]]; inversion Eval as[|a v rest tail Head Tail]; subst; inversion Tail; subst; exists v; auto.
Qed.
Lemma firstn_evaluated_append rho env w es values rest :arguments_evaluate rho env w es values ->
 firstn(length es)(values++rest)=values /\skipn(length es)(values++rest)=rest.
Proof.
 intro Eval; rewrite(arguments_length Eval),firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag; cbn; rewrite app_nil_r; auto.
Qed.
Theorem read_spine_arguments_meaning spine :forall pred rho env w p,
 read_spine_meaning pred rho env w spine p <->
 exists values,arguments_evaluate rho env w(read_spine_arguments spine)values /\read_spine_values pred w spine values p.
Proof.
 induction spine as[k args|a IHa b IHb]; intros pred rho env w p; cbn[read_spine_meaning read_spine_arguments read_spine_values]; [reflexivity|].
 split.
 - intros[pa[pb[D[J[A B]]]]]; apply IHa in A as[va[Ea A]]; apply IHb in B as[vb[Eb B]].
   exists(va++vb); split; [apply Forall2_app; assumption|].
   destruct(@firstn_evaluated_append rho env w(read_spine_arguments a)va vb Ea)as[First Rest]; rewrite First,Rest; exists pa,pb; auto.
 - intros[values[Eval[pa[pb[D[J[A B]]]]]]]; destruct(@arguments_split rho env w(read_spine_arguments a)(read_spine_arguments b)values Eval)as[Ea Eb].
   exists pa,pb; split; [exact D|]. split; [exact J|]. split; [apply IHa|apply IHb]; eexists; eauto.
Qed.
Theorem read_conditions_arguments_meaning cs :forall nl rho env w,
 Forall(read_condition_meaning nl rho env w)cs <->
 exists values,arguments_evaluate rho env w(read_conditions_arguments cs)values /\read_conditions_values nl w cs values.
Proof.
 induction cs as[|c cs IH]; intros nl rho env w; cbn[read_conditions_arguments flat_map read_conditions_values].
 - split; [intro H; exists []; split; [constructor|reflexivity]|intro H; constructor].
 - split.
   + intro All; inversion All as[|a rest Head Tail]; subst; apply read_condition_arguments_meaning in Head as[va[Ea A]]; apply IH in Tail as[vb[Eb B]].
     exists(va++vb); split; [apply Forall2_app; assumption|].
     destruct(@firstn_evaluated_append rho env w(read_condition_arguments c)va vb Ea)as[First Rest]; rewrite First,Rest; auto.
   + intros[values[Eval[A B]]]; destruct(@arguments_split rho env w(read_condition_arguments c)(read_conditions_arguments cs)values Eval)as[Ea Eb].
     constructor; [apply read_condition_arguments_meaning|apply IH]; eexists; eauto.
Qed.
Theorem read_case_arguments_meaning pred nl rho env w c p :read_case_meaning pred nl rho env w c p <->
 exists values,arguments_evaluate rho env w(read_case_arguments c)values /\read_case_values pred nl w c values p.
Proof.
 unfold read_case_meaning,read_case_arguments,read_case_values; split.
 - intros[Spine Conditions]; apply read_spine_arguments_meaning in Spine as[va[Ea A]]; apply read_conditions_arguments_meaning in Conditions as[vb[Eb B]].
   exists(va++vb); split; [apply Forall2_app; assumption|].
   destruct(@firstn_evaluated_append rho env w(read_spine_arguments(read_case_spine c))va vb Ea)as[First Rest]; rewrite First,Rest; auto.
 - intros[values[Eval[A B]]]; destruct(@arguments_split rho env w(read_spine_arguments(read_case_spine c))(read_conditions_arguments(read_case_conditions c))values Eval)as[Ea Eb].
   split; [apply read_spine_arguments_meaning|apply read_conditions_arguments_meaning]; eexists; eauto.
Qed.
Lemma read_spine_arguments_vars spine :arguments_vars(read_spine_arguments spine)=read_spine_vars spine.
Proof. induction spine; cbn; [reflexivity|unfold arguments_vars in *; rewrite flat_map_app,IHspine1,IHspine2; reflexivity]. Qed.
Lemma read_condition_arguments_vars c :arguments_vars(read_condition_arguments c)=read_condition_vars c.
Proof. destruct c; cbn; [reflexivity|rewrite app_nil_r; reflexivity]. Qed.
Lemma read_conditions_arguments_vars cs :arguments_vars(read_conditions_arguments cs)=flat_map read_condition_vars cs.
Proof.
 induction cs as[|c cs IH]; [reflexivity|].
 change(arguments_vars(read_condition_arguments c++read_conditions_arguments cs)=read_condition_vars c++flat_map read_condition_vars cs).
 unfold arguments_vars at 1; rewrite flat_map_app.
 change(arguments_vars(read_condition_arguments c)++arguments_vars(read_conditions_arguments cs)=read_condition_vars c++flat_map read_condition_vars cs).
 rewrite read_condition_arguments_vars,IH; reflexivity.
Qed.
Theorem read_case_arguments_vars c :arguments_vars(read_case_arguments c)=read_case_vars c.
Proof.
 unfold read_case_arguments,read_case_vars,arguments_vars; rewrite flat_map_app.
 change(arguments_vars(read_spine_arguments(read_case_spine c))++arguments_vars(read_conditions_arguments(read_case_conditions c))=
 read_spine_vars(read_case_spine c)++flat_map read_condition_vars(read_case_conditions c)).
 rewrite read_spine_arguments_vars,read_conditions_arguments_vars; reflexivity.
Qed.
Lemma read_spine_arguments_scoped spine depth :read_spine_scoped depth spine ->arguments_scoped depth(read_spine_arguments spine).
Proof. induction spine; cbn; [auto|intros[A B]; apply Forall_app; split; [apply IHspine1|apply IHspine2]; assumption]. Qed.
Lemma read_conditions_arguments_scoped cs depth :Forall(read_condition_scoped depth)cs ->arguments_scoped depth(read_conditions_arguments cs).
Proof.
 intro All; induction All; cbn; [constructor|]. apply Forall_app; split; [destruct x; cbn in *; [exact H|constructor; [exact H|constructor]]|exact IHAll].
Qed.
Theorem read_case_arguments_scoped c depth :read_case_scoped depth c ->arguments_scoped depth(read_case_arguments c).
Proof. intros[Spine Conditions]; apply Forall_app; split; [apply read_spine_arguments_scoped|apply read_conditions_arguments_scoped]; assumption. Qed.
