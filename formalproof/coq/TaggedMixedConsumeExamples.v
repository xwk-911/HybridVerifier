From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
 PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions MixedAssertions MixedMatching MixedReadExpansion
 TaggedHeapPartition TaggedMixedConsume SourceExamples RefiningPredicateExamples RefiningExplicitExamples ExposedFootprintExamples.
Import ListNotations.
Definition whole_predicate_state :=add_resources opaque_only_state[Storage(Cell(Lit 2)1(Some(Lit 9)))].
Definition whole_predicate_tags :=[(false,Storage(Cell(Lit 2)1(Some(Lit 9))));(true,Predicate 0[])].
Definition whole_predicate_attempt :=consume_tagged_heap opaque_pred nine_nl(fun _ _=>false)no_solver(fun _=>true)81
 whole_predicate_state whole_predicate_tags[](fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Definition whole_predicate_log :=Eval cbv in snd whole_predicate_attempt.
Example whole_predicate_runs :whole_predicate_attempt=(true,whole_predicate_log).
Proof. reflexivity. Qed.
Lemma whole_predicate_witness rho w :models opaque_pred nine_nl rho whole_predicate_state w ->
 exists pc,subperm pc(wperm w) /\opaque_pred 0[](wmem w)pc.
Proof.
 intros[[owned[Sub[pa[pt[Da[Ja[Cell[pp[pe[Dp[Jp[Pred Empty]]]]]]]]]]]]Other].
 exists pp; split; [intros x Own; apply Sub,Ja; right; apply Jp; left; exact Own|exact Pred].
Qed.
Theorem whole_predicate_log_valid :log_valid opaque_pred nine_nl whole_predicate_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w Model; exact(whole_predicate_witness rho w Model)|].
 constructor.
 - intros rho w Model; destruct(whole_predicate_witness rho w Model)as[pc[Sub Pred]].
   exists pc; split; [exact Sub|]. exists pc,(fun _=>False); split; [intros x H F; contradiction|].
   split; [intro x; tauto|]; split; [exact Pred|]; split; [constructor|intros x F; contradiction].
 - constructor.
   + intros rho w Model; destruct(whole_predicate_witness rho w Model)as[pc[Sub Pred]].
     exists pc; split; [exact Sub|]. exists pc,(fun _=>False); split; [intros x H F; contradiction|].
     split; [intro x; tauto|]; split; [exact Pred|]; split; [constructor|intros x F; contradiction].
   + constructor.
Qed.
Lemma whole_predicate_private rho :heap_meaning opaque_pred rho(partition_side false whole_predicate_tags)(wmem explicit_world)(fun a=>a=2).
Proof.
 exists(fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|]; split; [intro a; tauto|].
 split; [split; [discriminate|]; split; [reflexivity|intro a; reflexivity]|intros a F; contradiction].
Qed.
Lemma whole_predicate_model rho :models opaque_pred nine_nl rho whole_predicate_state explicit_world.
Proof.
 split.
 - exists(fun a=>a=1 \/a=2); split; [intros a H; exact H|].
   change(heap_meaning opaque_pred rho(map snd whole_predicate_tags)(wmem explicit_world)(fun a=>a=1 \/a=2)).
   eapply partition_heap_join; [apply opaque_only_heap|apply whole_predicate_private|intros a A B; congruence|intro a; reflexivity].
 - split; [constructor|]; split; [constructor|]; split; constructor.
Qed.
Theorem whole_predicate_fixed_transfer (rho:valuation) :exists out,
 symbolic_models opaque_pred rho(freeze out)(transfer explicit_world(fun a=>a=1)) /\
 wperm(transfer explicit_world(fun a=>a=1))2 /\~wperm(transfer explicit_world(fun a=>a=1))1 /\
 heap_meaning opaque_pred rho(h(freeze out))(wmem explicit_world)(fun a=>a=2).
Proof.
 destruct(@consume_tagged_heap_sound opaque_pred nine_nl rho(fun _ _=>false)no_solver(fun _=>true)81
 whole_predicate_state whole_predicate_tags[](fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll))
 whole_predicate_log explicit_world(fun a=>a=1)(fun a=>a=2)(fun a=>a=1 \/a=2)
 no_solver_sound ltac:(intros id args F; discriminate)(whole_predicate_model rho)ltac:(split; [constructor|discriminate])
 (opaque_only_heap rho)(whole_predicate_private rho)ltac:(intros a A B; congruence)ltac:(intro a; reflexivity)
 ltac:(intros a H; exact H)ltac:(intros out ll v H; exact H)whole_predicate_runs whole_predicate_log_valid)
 as(out & ll & lf & Sub & After & Wf & Shape & Empty & Private & Retained & Run & VL & VF).
 exists out; split; [exact After|]; split; [apply Retained; reflexivity|]; split.
 - intros[Own Outside]; apply Outside; reflexivity.
 - exact Private.
Qed.
