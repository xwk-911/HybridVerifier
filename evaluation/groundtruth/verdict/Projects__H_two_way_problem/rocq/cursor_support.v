From PVbench.Projects.H_two_way_problem.rocq Require Export native_support string_heap cursor_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Opaque UCharArray.full.
Lemma haystack_cursor_select base word off:
 0<=off<=Zlength word->
 UCharArray.full base(Zlength word+1)(word++[0])|--
 UCharArray.full base off(sublist 0 off word)**
 UCharArray.full(base+off)(Zlength word-off+1)(sublist off(Zlength word)word++[0]).
Proof.
 intros Hoff.
 set(prefix:=sublist 0 off word);set(suffix:=sublist off(Zlength word)word++[0]).
 assert(Hprefix:Zlength prefix=off)by(unfold prefix;rewrite Zlength_sublist by lia;lia).
 assert(Hsuffix:Zlength suffix=Zlength word-off+1)by(unfold suffix;rewrite Zlength_app,Zlength_sublist by lia;reflexivity).
 assert(Hword:prefix++suffix=word++[0]).
 { unfold prefix,suffix;rewrite app_assoc;rewrite <-(sublist_split 0(Zlength word)off word)by lia;rewrite(sublist_self word(Zlength word)eq_refl);reflexivity. }
 pose proof(UCharArray.full_split_to_full base off(Zlength word+1)(word++[0])ltac:(lia))as Hsplit.
 rewrite <-Hword in Hsplit.
 rewrite(sublist_split_app_l 0 off prefix suffix ltac:(lia)ltac:(lia))in Hsplit.
 rewrite(sublist_self prefix off ltac:(lia))in Hsplit.
 rewrite(sublist_split_app_r off(Zlength word+1)off prefix suffix Hprefix ltac:(lia))in Hsplit.
 replace(off-off)with 0 in Hsplit by lia.
 rewrite(sublist_self suffix(Zlength word+1-off)ltac:(lia))in Hsplit.
 change(sizeof(UCHAR))with 1 in Hsplit;rewrite Z.mul_1_r in Hsplit.
 replace(Zlength word+1-off)with(Zlength word-off+1)in Hsplit by lia.
 rewrite Hword in Hsplit;exact Hsplit.
Qed.
Print Assumptions haystack_cursor_select.
