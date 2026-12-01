(* Reassemble the original owned string after the search cursor has moved. *)
From PVbench.Projects.H_two_way_problem.rocq Require Export native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Opaque UCharArray.full.
Lemma haystack_cursor_restore base word off:
 0<=off<=Zlength word->
 UCharArray.full base off(sublist 0 off word) **
 UCharArray.full(base+off)(Zlength word-off+1)(sublist off(Zlength word)word++[0])|--
 UCharArray.full base(Zlength word+1)(word++[0]).
Proof.
 intros Hoff;pose proof(UCharArray.full_merge_to_full base off(Zlength word+1)(sublist 0 off word)(sublist off(Zlength word)word++[0])ltac:(lia))as Hmerge.
 change(sizeof(UCHAR))with 1 in Hmerge;rewrite Z.mul_1_r in Hmerge.
 replace(Zlength word+1-off)with(Zlength word-off+1)in Hmerge by lia.
 rewrite app_assoc in Hmerge;rewrite <-(sublist_split 0(Zlength word)off word)in Hmerge by lia.
 rewrite(sublist_self word(Zlength word)eq_refl)in Hmerge;exact Hmerge.
Qed.
Print Assumptions haystack_cursor_restore.
