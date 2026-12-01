(* Nonzero payloads remain nonzero after taking a suffix. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support string_heap.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma nonzero_suffix word off:
 nonzero_bytes word->0<=off<=Zlength word->nonzero_bytes(sublist off(Zlength word)word).
Proof.
 intros Hword Hoff;pose proof(sublist_split 0(Zlength word)off word ltac:(lia))as Hsplit.
 rewrite(sublist_self word(Zlength word)eq_refl)in Hsplit.
 unfold nonzero_bytes in*;rewrite Hsplit in Hword by lia;apply Forall_app in Hword;tauto.
Qed.
Print Assumptions nonzero_suffix.
