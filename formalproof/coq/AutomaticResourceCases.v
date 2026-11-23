From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProduceCPS ResourceCaseAlgebra.
Import ListNotations.
Set Implicit Arguments.
Fixpoint production_cases f :=match f with
 |ProdEmp=>Some[ResourceCase[](fun _=>True)[]]
 |ProdPure P=>Some[pure_resource_case P]
 |ProdResource r=>Some[ResourceCase[r](fun _=>True)[]]
 |ProdNL _ _=>None
 |ProdSep a b=>match production_cases a,production_cases b with Some ca,Some cb=>Some(case_product ca cb)|_,_=>None end
 |ProdOr a b=>match production_cases a,production_cases b with Some ca,Some cb=>Some(ca++cb)|_,_=>None end
 |ProdIf t a b=>match production_cases a,production_cases b with Some ca,Some cb=>
 Some(map(case_test t true)ca++map(case_test t false)cb)|_,_=>None end end.
Lemma cases_singleton pred rho m c p :cases_meaning pred rho m[c]p <->case_meaning pred rho m c p.
Proof. unfold cases_meaning; cbn; split; [intros[x[[<-|[]]H]]; exact H|intro H; exists c; auto]. Qed.
Lemma closure_pure P p :permission_closure(fun p=>P /\empty p)p <->P /\empty p.
Proof.
 split; [intros[q[E[H Empty]]]; split; [exact H|intros a Own; apply(Empty a),E,Own]|
 intros H; exists p; split; [intro a; reflexivity|exact H]].
Qed.
Lemma closure_empty p :permission_closure empty p <->empty p.
Proof.
 split; [intros[q[E Empty]]; intros a Own; apply(Empty a),E,Own|
 intro H; exists p; split; [intro a; reflexivity|exact H]].
Qed.
Theorem production_cases_meaning f :forall pred nl rho w cases p,
 production_cases f=Some cases ->
 (cases_meaning pred rho(wmem w)cases p <->permission_closure(production_meaning pred nl rho w f)p).
Proof.
 induction f as[|P|r|n body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb]; intros pred nl rho w cases p Run; cbn in Run.
 - inversion Run; subst; rewrite cases_singleton; cbn[case_meaning case_relation case_terms case_resources heap_meaning production_meaning].
   rewrite closure_empty; change(True /\empty p<->empty p); tauto.
 - inversion Run; subst; rewrite cases_singleton,pure_case_meaning; apply iff_sym,closure_pure.
 - inversion Run; subst; rewrite cases_singleton; cbn[case_meaning case_relation case_terms case_resources production_meaning].
   change((True /\heap_meaning pred rho[r](wmem w)p)<->permission_closure(resource_meaning pred rho r(wmem w))p).
   rewrite resource_singleton_closure; tauto.
 - discriminate.
 - destruct(production_cases a)as[ca|]eqn:A; [|discriminate]; destruct(production_cases b)as[cb|]eqn:B; [|discriminate].
   inversion Run; subst; rewrite case_product_meaning; cbn[production_meaning]; unfold sep; rewrite closure_sep.
   setoid_rewrite(IHa pred nl rho w ca); [|reflexivity].
   setoid_rewrite(IHb pred nl rho w cb); reflexivity.
 - destruct(production_cases a)as[ca|]eqn:A; [|discriminate]; destruct(production_cases b)as[cb|]eqn:B; [|discriminate].
   inversion Run; subst; rewrite cases_append_meaning,(IHa pred nl rho w ca p eq_refl),(IHb pred nl rho w cb p eq_refl).
   apply iff_sym,closure_or.
 - destruct(production_cases a)as[ca|]eqn:A; [|discriminate]; destruct(production_cases b)as[cb|]eqn:B; [|discriminate].
   inversion Run; subst; rewrite cases_append_meaning,!tested_cases_meaning,(IHa pred nl rho w ca p eq_refl),(IHb pred nl rho w cb p eq_refl).
   cbn[production_meaning]; destruct(Nat.eqb(denote rho t)0)eqn:Zero.
   + apply Nat.eqb_eq in Zero; tauto.
   + apply Nat.eqb_neq in Zero; tauto.
Qed.
Fixpoint formal_production f :Prop :=match f with
 |ProdEmp|ProdPure _|ProdResource _=>True|ProdNL _ _=>False
 |ProdSep a b|ProdOr a b|ProdIf _ a b=>formal_production a /\formal_production b end.
Theorem formal_production_has_cases f :formal_production f ->exists cases,production_cases f=Some cases.
Proof.
 induction f as[|P|r|n body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb]; cbn; intro Formal;
 try(eexists; reflexivity); try contradiction;
 destruct Formal as[A B]; destruct(IHa A)as[ca Ea]; destruct(IHb B)as[cb Eb]; rewrite Ea,Eb; eexists; reflexivity.
Qed.
Lemma spine_production_formal spine :formal_production(produce_of_spine spine).
Proof. induction spine; cbn; auto. Qed.
Theorem prepared_production_formal f :forall env start prepared next,
 prepare_production env f start=Some(prepared,next) ->formal_production prepared.
Proof.
 induction f as[|atom|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb]; intros env start prepared next Run; cbn in Run.
 - inversion Run; exact I.
 - destruct(resolve_atom env atom); inversion Run; subst; apply spine_production_formal.
 - destruct(prepare_production env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_production env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(prepare_production env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_production env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; split; [eapply IHa|eapply IHb]; eassumption.
 - eapply IH; exact Run.
 - destruct(resolve_term env t); [|discriminate].
   destruct(prepare_production env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_production env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; split; [eapply IHa|eapply IHb]; eassumption.
Qed.
Theorem prepare_production_reflects f :forall pred nl rho env start prepared next w p,
 prepare_production env f start=Some(prepared,next) ->production_meaning pred nl rho w prepared p ->
 formula_meaning pred rho(map(denote rho)env)f(wmem w)p.
Proof.
 induction f as[|atom|a IHa b IHb|a IHa b IHb|body IH|t a IHa b IHb];
 intros pred nl rho env start prepared next w p Run Meaning; cbn in Run.
 - inversion Run; subst; exact Meaning.
 - destruct(resolve_atom env atom)as[spine|]eqn:Atom; inversion Run; subst.
   apply produce_of_spine_meaning in Meaning; eapply resolve_atom_sound; eassumption.
 - destruct(prepare_production env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_production env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; destruct Meaning as[qa[qb[D[J[Ma Mb]]]]]; exists qa,qb; split; [exact D|].
   split; [exact J|]. split; [eapply IHa|eapply IHb]; eassumption.
 - destruct(prepare_production env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_production env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; destruct Meaning as[Ma|Mb]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - exists(rho start); exact(IH pred nl rho(Sym start::env)(S start)prepared next w p Run Meaning).
 - destruct(resolve_term env t)as[guard|]eqn:Guard; [|discriminate].
   destruct(prepare_production env a start)as[[pa na]|]eqn:A; [|discriminate].
   destruct(prepare_production env b na)as[[pb nb]|]eqn:B; [|discriminate].
   inversion Run; subst; cbn[formula_meaning]; rewrite(@resolve_term_sound t env rho guard Guard).
   cbn[production_meaning]in Meaning; destruct(Nat.eqb(denote rho guard)0); [eapply IHb|eapply IHa]; eassumption.
Qed.
