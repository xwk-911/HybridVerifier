From PVbench.Projects.H_two_way_problem.rocq Require Export native_support plan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Opaque UCharArray.full.
Lemma haystack_cursor_initial base word:
 UCharArray.full base(Zlength word+1)(word++[0])|--
 UCharArray.full base 0(sublist 0 0 word)**
 UCharArray.full base(Zlength word+1)(sublist 0(Zlength word)word++[0]).
Proof.
 rewrite Zsublist_nil by lia;rewrite(sublist_self word(Zlength word)eq_refl).
 rewrite UCharArray.full_empty;entailer!.
Qed.
Print Assumptions haystack_cursor_initial.
