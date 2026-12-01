(* Candidate bounds and the two search plans. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support factor_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma candidate_bounds word ms p:
 Candidate word ms p->0<=ms<=4294967295 /\ 0<=Cut ms<Zlength word /\ 1<=p<=Zlength word-Cut ms.
Proof.
 intros[i[j[pi[pj[Hi[Hj Hchoice]]]]]].
 destruct Hchoice as[[Hgt[Hms Hp]]|[Hle[Hms Hp]]];subst ms;subst p;unfold Suffix in*;tauto.
Qed.
Lemma periodic_plan word ms p:
 Candidate word ms p->sublist 0(Cut ms)word=sublist p(p+Cut ms)word->Plan word ms p(Zlength word-p).
Proof. intros Hc Heq;unfold Plan;exists p;split;[exact Hc|];left;tauto. Qed.
Lemma nonperiodic_plan word ms p:
 Candidate word ms p->sublist 0(Cut ms)word<>sublist p(p+Cut ms)word->
 Plan word ms(Z.max(Idx ms)(Zlength word-Idx ms-1)+1)0.
Proof. intros Hc Hneq;unfold Plan;exists p;split;[exact Hc|];right;tauto. Qed.
Print Assumptions candidate_bounds.
Print Assumptions periodic_plan.
Print Assumptions nonperiodic_plan.
