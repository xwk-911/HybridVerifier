From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes
 ReadSourceAssertions ReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 FreshSymbolRelocation ReadCaseRelocation ReadSeedRelocation.
Import ListNotations.
Set Implicit Arguments.
Definition relocation_pullback start offset (rho:valuation) :valuation :=
 fun x=>rho (if x <? start then x else offset+x).
Definition relocation_valuation start offset (rho:valuation) :valuation :=
 fun x=>if x <? start then rho x else rho (x-offset).
Lemma relocation_valuation_agrees start offset rho :
 agrees_below start rho (relocation_valuation start offset rho).
Proof. intros x Lt; unfold relocation_valuation; apply Nat.ltb_lt in Lt; rewrite Lt; reflexivity. Qed.
Lemma relocation_valuation_recovers start offset rho x :
 relocation_pullback start offset (relocation_valuation start offset rho) x=rho x.
Proof.
 unfold relocation_pullback, relocation_valuation.
 destruct (x <? start) eqn:E.
 - rewrite E; reflexivity.
 - apply Nat.ltb_ge in E.
   assert (offset+x <? start=false) as F by (apply Nat.ltb_ge; lia).
   rewrite F; replace (offset+x-offset) with x by lia; reflexivity.
Qed.
Lemma relocated_value_denote t :forall start offset rho,
 denote rho (relocate_value start offset t)=denote (relocation_pullback start offset rho) t.
Proof. induction t; intros; cbn; rewrite ?IHt, ?IHt1, ?IHt2; reflexivity. Qed.
Lemma relocated_terms_denote ts start offset rho :
 terms_denote rho (map (relocate_value start offset) ts)=terms_denote (relocation_pullback start offset rho) ts.
Proof. unfold terms_denote; induction ts; cbn; [reflexivity|rewrite relocated_value_denote, IHts; reflexivity]. Qed.
Lemma relocated_resource_meaning r start offset pred rho m p :
 resource_meaning pred rho (relocate_resource start offset r) m p <->
 resource_meaning pred (relocation_pullback start offset rho) r m p.
Proof.
 destruct r as[[a T[v|]]|id args]; cbn;
 rewrite ?relocated_value_denote, ?relocated_terms_denote; reflexivity.
Qed.
Theorem relocated_heap_meaning rs :forall start offset pred rho m p,
 heap_meaning pred rho (map (relocate_resource start offset) rs) m p <->
 heap_meaning pred (relocation_pullback start offset rho) rs m p.
Proof.
 induction rs as[|r rs IH]; intros; cbn; [reflexivity|].
 unfold sep; setoid_rewrite relocated_resource_meaning; setoid_rewrite IH; reflexivity.
Qed.
Theorem relocated_heap_same_footprint rs start offset pred rho m p :
 heap_meaning pred (relocation_valuation start offset rho) (map (relocate_resource start offset) rs) m p <->
 heap_meaning pred rho rs m p.
Proof.
 rewrite relocated_heap_meaning; apply heap_agree.
 intros x Member; apply relocation_valuation_recovers.
Qed.
Theorem relocated_seed_model c start offset n rs pred nl rho w p :
 start<=n -> prepare_read_seed c n=Some rs ->
 read_case_constraints nl w c (terms_denote rho (read_seed_parameters c n)) ->
 heap_meaning pred rho rs (wmem w) p ->
 exists rho' shifted,
 agrees_below start rho rho' /\
 prepare_read_seed (relocate_case start offset c) (offset+n)=Some shifted /\
 read_case_constraints nl w (relocate_case start offset c)
   (terms_denote rho' (read_seed_parameters (relocate_case start offset c) (offset+n))) /\
 heap_meaning pred rho' shifted (wmem w) p.
Proof.
 intros Le Run Tests Heap.
 exists (relocation_valuation start offset rho), (map (relocate_resource start offset) rs).
 split; [apply relocation_valuation_agrees|]. split.
 - rewrite prepare_relocated_seed by exact Le; rewrite Run; reflexivity.
 - split.
   + rewrite relocated_seed_parameters by exact Le.
     rewrite relocated_terms_denote, relocated_case_constraints.
     rewrite (@terms_agree (relocation_pullback start offset (relocation_valuation start offset rho)) rho
       (read_seed_parameters c n)); [exact Tests|].
     intros x Member; apply relocation_valuation_recovers.
   + apply relocated_heap_same_footprint, Heap.
Qed.
