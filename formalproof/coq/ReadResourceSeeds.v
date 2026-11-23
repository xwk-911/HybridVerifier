From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceCaseAlgebra AutomaticResourceCases MixedResourceCases
 ReadSourceAssertions ReadSourceCases ReadCaseArguments.
Import ListNotations.
Set Implicit Arguments.
Definition read_atom_seed kind (args:list term) :option(list resource) :=match kind with
 |ReadEmp|ReadPure _=>Some[]
 |ReadData T=>match args with [a;v]=>Some[Storage(Cell a T(Some v))]|_=>None end
 |ReadUndef T=>match args with [a]=>Some[Storage(Cell a T None)]|_=>None end
 |ReadPredicate id=>Some[Predicate id args]end.
Fixpoint read_spine_seed spine args :=match spine with
 |ReadLeaf kind _=>read_atom_seed kind args
 |ReadJoin a b=>match read_spine_seed a(firstn(length(read_spine_arguments a))args),read_spine_seed b(skipn(length(read_spine_arguments a))args)with
   Some left_rs,Some right_rs=>Some(left_rs++right_rs)|_,_=>None end end.
Definition read_case_seed c args :=read_spine_seed(read_case_spine c)(firstn(length(read_spine_arguments(read_case_spine c)))args).
Definition read_atom_tests kind values :=match kind with ReadEmp=>values=[]|ReadPure R=>R values|_=>True end.
Fixpoint read_spine_tests spine values :=match spine with
 |ReadLeaf kind _=>read_atom_tests kind values
 |ReadJoin a b=>read_spine_tests a(firstn(length(read_spine_arguments a))values) /\
   read_spine_tests b(skipn(length(read_spine_arguments a))values)end.
Definition read_case_constraints nl w c values :=
 read_spine_tests(read_case_spine c)(firstn(length(read_spine_arguments(read_case_spine c)))values) /\
 read_conditions_values nl w(read_case_conditions c)(skipn(length(read_spine_arguments(read_case_spine c)))values).
Lemma read_atom_seed_meaning kind args rs pred rho w p :read_atom_seed kind args=Some rs ->
 (read_atom_tests kind(terms_denote rho args) /\heap_meaning pred rho rs(wmem w)p <->
 permission_closure(read_atom_meaning pred kind(terms_denote rho args)w)p).
Proof.
 destruct kind as[|R|T|T|id]; cbn[read_atom_seed]; intro Run.
 - inversion Run; subst; cbn[read_atom_tests read_atom_meaning heap_meaning]; rewrite closure_condition,closure_empty; reflexivity.
 - inversion Run; subst; cbn[read_atom_tests read_atom_meaning heap_meaning]; unfold pure; rewrite closure_pure; reflexivity.
 - destruct args as[|a[|v[|extra rest]]]; inversion Run; subst.
   rewrite resource_singleton_closure; cbn[read_atom_tests read_atom_meaning terms_denote map resource_meaning address contents ctype]; tauto.
 - destruct args as[|a[|extra rest]]; inversion Run; subst.
   rewrite resource_singleton_closure; cbn[read_atom_tests read_atom_meaning terms_denote map resource_meaning address contents ctype]; tauto.
 - inversion Run; subst; rewrite resource_singleton_closure; cbn[read_atom_tests read_atom_meaning resource_meaning]; tauto.
Qed.
Theorem read_spine_seed_meaning spine :forall args rs pred rho w p,read_spine_seed spine args=Some rs ->
 (read_spine_tests spine(terms_denote rho args) /\heap_meaning pred rho rs(wmem w)p <->
 permission_closure(read_spine_values pred w spine(terms_denote rho args))p).
Proof.
 induction spine as[k args|a IHa b IHb]; intros values rs pred rho w p Run; cbn[read_spine_seed]in Run.
 - apply read_atom_seed_meaning,Run.
 - destruct(read_spine_seed a(firstn(length(read_spine_arguments a))values))as[ra|]eqn:A; [|discriminate];
   destruct(read_spine_seed b(skipn(length(read_spine_arguments a))values))as[rb|]eqn:B; inversion Run; subst.
   cbn[read_spine_tests read_spine_values]; unfold terms_denote; rewrite firstn_map,skipn_map.
   rewrite resource_heap_append,closure_sep.
   setoid_rewrite <-(IHa _ ra pred rho w _ A); setoid_rewrite <-(IHb _ rb pred rho w _ B).
   split.
   + intros[[Ta Tb][pa[pb[D[J[Ha Hb]]]]]]; exists pa,pb; auto.
   + intros[pa[pb[D[J[[Ta Ha][Tb Hb]]]]]]; split; [auto|exists pa,pb; auto].
Qed.
Theorem read_case_seed_meaning c args rs pred nl rho w p :read_case_seed c args=Some rs ->
 (read_case_constraints nl w c(terms_denote rho args) /\heap_meaning pred rho rs(wmem w)p <->
 permission_closure(read_case_values pred nl w c(terms_denote rho args))p).
Proof.
 intro Run; unfold read_case_constraints,read_case_values; unfold terms_denote; rewrite firstn_map,skipn_map.
 split.
 - intros[[Tests Conditions]Heap];
   destruct(proj1(@read_spine_seed_meaning(read_case_spine c)_ rs pred rho w p Run)(conj Tests Heap))as[q[Equal Spine]].
   exists q; split; [exact Equal|auto].
 - intros[q[Equal[Spine Conditions]]].
   destruct(proj2(@read_spine_seed_meaning(read_case_spine c)_ rs pred rho w p Run)ltac:(exists q; auto))as[Tests Heap]; auto.
Qed.
Lemma read_atom_seed_exists kind args pred rho w p :read_atom_meaning pred kind(terms_denote rho args)w p ->exists rs,read_atom_seed kind args=Some rs.
Proof.
 destruct kind as[|R|T|T|id]; intro Meaning; try solve[eexists; reflexivity].
 - destruct args as[|a[|v[|extra rest]]]; cbn in Meaning; try contradiction; eexists; reflexivity.
 - destruct args as[|a[|extra rest]]; cbn in Meaning; try contradiction; eexists; reflexivity.
Qed.
Theorem read_spine_seed_exists spine :forall args pred rho w p,read_spine_values pred w spine(terms_denote rho args)p ->exists rs,read_spine_seed spine args=Some rs.
Proof.
 induction spine as[k args|a IHa b IHb]; intros values pred rho w p Meaning; cbn[read_spine_values]in Meaning.
 - eapply read_atom_seed_exists; exact Meaning.
 - unfold terms_denote in Meaning; rewrite firstn_map,skipn_map in Meaning; destruct Meaning as[pa[pb[D[J[A B]]]]].
   destruct(IHa _ pred rho w pa A)as[ra Ra]; destruct(IHb _ pred rho w pb B)as[rb Rb].
   exists(ra++rb); cbn[read_spine_seed]; rewrite Ra,Rb; reflexivity.
Qed.
Theorem read_case_seed_complete c args pred nl rho w p :read_case_values pred nl w c(terms_denote rho args)p ->
 exists rs,read_case_seed c args=Some rs /\read_case_constraints nl w c(terms_denote rho args) /\heap_meaning pred rho rs(wmem w)p.
Proof.
 intro Meaning; assert(read_spine_values pred w(read_case_spine c)(terms_denote rho(firstn(length(read_spine_arguments(read_case_spine c)))args))p)as Spine.
 { destruct Meaning as[Spine Conditions]; unfold terms_denote; rewrite <-firstn_map; exact Spine. }
 destruct(@read_spine_seed_exists(read_case_spine c)_ pred rho w p Spine)as[rs Run].
 exists rs; split; [exact Run|]. apply(@read_case_seed_meaning c args rs pred nl rho w p Run); exists p; split; [intro a; reflexivity|exact Meaning].
Qed.
From HybridQCP Require Import GroupedReadArguments RefiningLoad.
Lemma read_atom_seed_bounded kind args rs n :read_atom_seed kind args=Some rs ->below n(terms_vars args) ->below n(flat_map resource_vars rs).
Proof.
 destruct kind as[|R|T|T|id]; cbn[read_atom_seed]; intros Run Bound.
 - inversion Run; subst; intros x F; contradiction.
 - inversion Run; subst; intros x F; contradiction.
 - destruct args as[|a[|v[|extra rest]]]; inversion Run; subst; cbn in Bound|-*; rewrite !app_nil_r in *; exact Bound.
 - destruct args as[|a[|extra rest]]; inversion Run; subst; cbn in Bound|-*; rewrite !app_nil_r in *; exact Bound.
 - inversion Run; subst; cbn; rewrite app_nil_r; exact Bound.
Qed.
Theorem read_spine_seed_bounded spine :forall args rs n,read_spine_seed spine args=Some rs ->below n(terms_vars args) ->below n(flat_map resource_vars rs).
Proof.
 induction spine as[k args|a IHa b IHb]; intros values rs n Run Bound; cbn[read_spine_seed]in Run.
 - eapply read_atom_seed_bounded; eassumption.
 - destruct(read_spine_seed a(firstn(length(read_spine_arguments a))values))as[ra|]eqn:A; [|discriminate];
   destruct(read_spine_seed b(skipn(length(read_spine_arguments a))values))as[rb|]eqn:B; inversion Run; subst.
   rewrite flat_map_app; apply below_app; split; [eapply IHa; [exact A|apply terms_prefix_bounded,Bound]|eapply IHb; [exact B|apply terms_suffix_bounded,Bound]].
Qed.
Theorem read_case_seed_bounded c args rs n :read_case_seed c args=Some rs ->below n(terms_vars args) ->below n(flat_map resource_vars rs).
Proof. intros Run Bound; eapply read_spine_seed_bounded; [exact Run|apply terms_prefix_bounded,Bound]. Qed.
Fixpoint read_spine_storage spine :=match spine with ReadLeaf(ReadPredicate _) _=>False|ReadLeaf _ _=>True|ReadJoin a b=>read_spine_storage a /\read_spine_storage b end.
Theorem read_spine_seed_storage spine :forall args rs,read_spine_storage spine ->read_spine_seed spine args=Some rs ->Forall storage_resource rs.
Proof.
 induction spine as[k args|a IHa b IHb]; intros values rs Shape Run; cbn[read_spine_seed]in Run.
 - destruct k as[|R|T|T|id]; cbn in Shape,Run; try contradiction.
   + inversion Run; constructor.
   + inversion Run; constructor.
   + destruct values as[|a[|v[|extra rest]]]; inversion Run; subst; constructor; [exact I|constructor].
   + destruct values as[|a[|extra rest]]; inversion Run; subst; constructor; [exact I|constructor].
 - destruct Shape as[A B]; destruct(read_spine_seed a(firstn(length(read_spine_arguments a))values))as[ra|]eqn:Ra; [|discriminate];
   destruct(read_spine_seed b(skipn(length(read_spine_arguments a))values))as[rb|]eqn:Rb; inversion Run; subst.
   apply Forall_app; split; [eapply IHa|eapply IHb]; eassumption.
Qed.
