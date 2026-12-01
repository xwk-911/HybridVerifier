(* Initial maximal-suffix scan state, for either comparison direction. *)
From PVbench.Projects.H_two_way_problem.rocq Require Export string_model.
Import ListNotations.
Local Open Scope Z_scope.
Lemma weak_lex_reflexive word direction start stop:WeakLexGe word direction start start stop.
Proof. intros q Hq Hprevious;lia. Qed.
Lemma scan_initial word direction:
 1<=Zlength word->Scan word direction(Zlength word)4294967295 0 1 1.
Proof.
 intros Hlen;unfold Scan;change(Idx 4294967295)with(-1);change(Cut 4294967295)with 0;repeat split;try lia;try reflexivity.
 all:try solve[intros index Hindex;lia].
 all:intros other Hother;assert(other=0)by lia;subst other;apply weak_lex_reflexive.
Qed.
Print Assumptions weak_lex_reflexive.
Print Assumptions scan_initial.
