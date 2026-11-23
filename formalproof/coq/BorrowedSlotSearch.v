From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume StorageConsume TaggedHeapPartition.
Import ListNotations.
Set Implicit Arguments.
Fixpoint find_access_index (matches:bool*resource->bool)(tags:tagged_resources) :option nat :=
 match tags with
 |[]=>None
 |r::rest=>if matches r then Some 0 else option_map S(find_access_index matches rest) end.
Lemma find_access_index_selected matches tags index :find_access_index matches tags=Some index ->
 exists r,nth_error tags index=Some r /\matches r=true.
Proof.
 revert index; induction tags as[|r rest IH]; intros index Found; cbn in Found; [discriminate|].
 destruct(matches r)eqn:Match.
 - inversion Found; subst; exists r; split; assumption||reflexivity.
 - destruct(find_access_index matches rest)as[j|]eqn:Next; [|discriminate].
   inversion Found; subst; destruct(IH j eq_refl)as[hit[At Accepted]]; exists hit; split; assumption.
Qed.
Lemma find_access_index_complete matches tags :
 (exists r,In r tags /\matches r=true) ->exists index,find_access_index matches tags=Some index.
Proof.
 induction tags as[|r rest IH]; intros[hit[Member Match]]; [contradiction|]. cbn.
 destruct(matches r)eqn:Head; [exists 0; reflexivity|].
 destruct Member as[Eq|Member]; [subst hit; congruence|].
 destruct(IH(ex_intro _ hit(conj Member Match)))as[index Found]; rewrite Found; exists(S index); reflexivity.
Qed.
Definition owned_storage_test check ps target(tagged:bool*resource) :=fst tagged &&storage_match check ps target(snd tagged).
Definition find_owned_storage check ps target tags :=find_access_index(owned_storage_test check ps target)tags.
Definition owned_slot_selector check tags T s address :=
 match find_owned_storage check(pi(freeze s))(Cell address T None)tags with
 |Some index=>index|None=>length tags end.
Theorem owned_storage_search_complete check ps target tags :
 (exists r,In(true,r)tags /\storage_match check ps target r=true) ->
 exists index,find_owned_storage check ps target tags=Some index.
Proof.
 intros[r[Member Match]]; apply find_access_index_complete; exists(true,r); split; [exact Member|exact Match].
Qed.
Theorem owned_storage_search_sound rho check ps address T tags index :
 symcheck_sound check ->Forall(fun P=>prop_meaning P rho)ps ->
 find_owned_storage check ps(Cell address T None)tags=Some index ->
 exists old_address content,nth_error tags index=Some(true,Storage(Cell old_address T content)) /\denote rho address=denote rho old_address.
Proof.
 intros Sound Path Found; destruct(@find_access_index_selected (owned_storage_test check ps(Cell address T None))tags index Found)as[[tag r][At Match]].
 unfold owned_storage_test in Match; cbn in Match; apply andb_true_iff in Match as[Tag Match]; subst tag.
 destruct r as[[old_address U content]|id args]; [|discriminate].
 pose proof(@storage_match_address rho check ps(Cell address T None)(Cell old_address U content)Sound Path Match)as Eq.
 cbn in Match; apply andb_true_iff in Match as[Types _]; apply Nat.eqb_eq in Types; subst U.
 exists old_address,content; split; assumption.
Qed.
Theorem owned_slot_selector_total check tags T s address :
 (exists r,In(true,r)tags /\storage_match check(pi(freeze s))(Cell address T None)r=true) ->
 find_owned_storage check(pi(freeze s))(Cell address T None)tags=Some(owned_slot_selector check tags T s address).
Proof.
 intro Match; destruct(@owned_storage_search_complete check(pi(freeze s))(Cell address T None)tags Match)as[index Found]; unfold owned_slot_selector; rewrite Found; reflexivity.
Qed.
Lemma owned_slot_selector_absent check tags T s address :
 find_owned_storage check(pi(freeze s))(Cell address T None)tags=None ->
 nth_error tags(owned_slot_selector check tags T s address)=None.
Proof.
 intro Absent; unfold owned_slot_selector; rewrite Absent; apply nth_error_None; lia.
Qed.
