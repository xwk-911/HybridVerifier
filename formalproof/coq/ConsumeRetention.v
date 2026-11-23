From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume ResourceFilter
  StorageConsume PredicatePrecision ConsumeSplit ConsumeFrame RetainedHeap.
Import ListNotations.
Set Implicit Arguments.
Lemma rem_access_retention hybrid check ps d hs : retained_resources(fst(rem_access hybrid check ps d hs))hs.
Proof. unfold rem_access; destruct(select_resource(storage_match check ps d)hs)as[[hit rest]|]; apply retained_filter. Qed.
Lemma extract_pred_retention check ps id ts hs rest : extract_pred check ps id ts hs=Some rest ->retained_resources rest hs.
Proof.
  revert rest; induction hs as[|r hs IH]; intros rest Run; [discriminate|].
  cbn in Run; destruct r as[c|id' args].
  - destruct(extract_pred check ps id ts hs)as[tail|]eqn:E; [|discriminate]. inversion Run; subst; constructor; apply IH; reflexivity.
  - destruct(Nat.eqb id id' && check ps(sprop_terms_eq ts args)).
    + inversion Run; subst; apply RR_drop,retained_refl.
    + destruct(extract_pred check ps id ts hs)as[tail|]eqn:E; [|discriminate]. inversion Run; subst; constructor; apply IH; reflexivity.
Qed.
Lemma heap_rem_pred_retention check ps id ts hs : retained_resources(fst(heap_rem_pred check ps id ts hs))hs.
Proof.
  unfold heap_rem_pred; destruct(extract_pred check ps id ts hs)as[rest|]eqn:E; cbn; [apply extract_pred_retention in E; exact E|constructor].
Qed.
Lemma split_storage_retention pred check s hs os d log out : split_storage pred check s hs os d log=Consumed out ->
  retained_resources(remaining_h out)hs.
Proof.
  pose proof(rem_access_retention(isHybrid(freeze s))check(pi(freeze s))d hs)as Ret.
  unfold split_storage; destruct(rem_access(isHybrid(freeze s))check(pi(freeze s))d hs)as[rest b]; cbn in Ret.
  destruct(isHybrid(freeze s)); [destruct(rem_access true check(pi(freeze s))d os)as[opt b2]; destruct b,b2|destruct b];
    intro Run; inversion Run; subst; exact Ret.
Qed.
Lemma split_predicate_retention pred cert check s hs os id ts log out : split_predicate pred cert check s hs os id ts log=Consumed out ->
  retained_resources(remaining_h out)hs.
Proof.
  pose proof(heap_rem_pred_retention check(pi(freeze s))id ts hs)as Ret.
  unfold split_predicate; destruct(heap_rem_pred check(pi(freeze s))id ts hs)as[rest b]; cbn in Ret.
  destruct(isHybrid(freeze s)); [destruct(heap_rem_pred check(pi(freeze s))id ts os)as[opt b2]; destruct b,b2, (cert id ts)|destruct b];
    intro Run; inversion Run; subst; cbn; try exact Ret; constructor.
Qed.
Theorem consume_split_retention f : forall pred cert check s hs os log out,
  consume_split pred cert check s hs os f log=Consumed out ->retained_resources(remaining_h out)hs.
Proof.
  induction f as[|P|r|a IHa b IHb]; intros pred cert check s hs os log out Run; cbn in Run.
  - inversion Run; apply retained_refl.
  - inversion Run; apply retained_refl.
  - destruct r; [eapply split_storage_retention|eapply split_predicate_retention]; eassumption.
  - destruct(consume_split pred cert check s hs os a log)as[first|failed]eqn:First; [|discriminate].
    eapply retained_trans; [eapply IHb; exact Run|eapply IHa; exact First].
Qed.
Theorem consume_split_original_witness f pred cert check s hs os log out rho m p :
  consume_split pred cert check s hs os f log=Consumed out ->heap_meaning pred rho hs m p ->
  exists q,subperm q p /\heap_meaning pred rho(remaining_h out)m q.
Proof. intros Run Heap; eapply retained_heap_witness; [eapply consume_split_retention; exact Run|exact Heap]. Qed.

Lemma split_storage_cache_retention pred check s hs os d log out : split_storage pred check s hs os d log=Consumed out ->
  retained_resources(remaining_opt out)os.
Proof.
  pose proof(rem_access_retention true check(pi(freeze s))d os)as Ret.
  unfold split_storage; destruct(rem_access(isHybrid(freeze s))check(pi(freeze s))d hs)as[rest b].
  destruct(isHybrid(freeze s)); [destruct(rem_access true check(pi(freeze s))d os)as[opt b2]; cbn in Ret; destruct b,b2|destruct b];
    intro Run; inversion Run; subst; try exact Ret; apply retained_refl.
Qed.
Lemma split_predicate_cache_retention pred cert check s hs os id ts log out : split_predicate pred cert check s hs os id ts log=Consumed out ->
  retained_resources(remaining_opt out)os.
Proof.
  pose proof(heap_rem_pred_retention check(pi(freeze s))id ts os)as Ret.
  unfold split_predicate; destruct(heap_rem_pred check(pi(freeze s))id ts hs)as[rest b].
  destruct(isHybrid(freeze s)); [destruct(heap_rem_pred check(pi(freeze s))id ts os)as[opt b2]; cbn in Ret; destruct b,b2|destruct b];
    intro Run; inversion Run; subst; try exact Ret; apply retained_refl.
Qed.
Theorem consume_split_cache_retention f : forall pred cert check s hs os log out,
  consume_split pred cert check s hs os f log=Consumed out ->retained_resources(remaining_opt out)os.
Proof.
  induction f as[|P|r|a IHa b IHb]; intros pred cert check s hs os log out Run; cbn in Run.
  - inversion Run; apply retained_refl.
  - inversion Run; apply retained_refl.
  - destruct r; [eapply split_storage_cache_retention|eapply split_predicate_cache_retention]; eassumption.
  - destruct(consume_split pred cert check s hs os a log)as[first|failed]eqn:First; [|discriminate].
    eapply retained_trans; [eapply IHb; exact Run|eapply IHa; exact First].
Qed.
