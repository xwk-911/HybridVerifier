From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume ProductionBounds
 MemoryFrame CallBoundary HybridCallBoundary TaggedSourceCallFrame
 RefiningPredicateExamples RefiningExplicitExamples ExposedFootprintExamples
 TaggedSourceInstantiationExamples CertifiedTaggedSourceExamples RecursiveReadPredicates ReadPredicateDeclarations
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples.
Import ListNotations.
Definition cell_two_nl :nl_interpretation :=fun _ _ w=>wmem w 2=Some(1,Some 9).
Definition opaque_call_residual :=with_eta opaque_only_state[NLAtom 0[]].
Definition opaque_call_after :=World
 (fun a=>if Nat.eq_dec a 2 then Some(1,Some 10)else wmem explicit_world a)
 (wperm explicit_world)(wenv explicit_world).
Lemma opaque_call_local :predicates_local opaque_pred.
Proof. intros id args; apply or_local; apply data_at_local. Qed.
Lemma opaque_call_effect :protected_call_effect explicit_world(fun a=>a=1)opaque_call_after.
Proof.
 constructor.
 - intros a Eq; subst a; reflexivity.
 - intros a Eq; left; exact Eq.
 - reflexivity.
Qed.
Lemma opaque_call_symbolic rho :symbolic_models opaque_pred rho(freeze opaque_call_residual)(transfer explicit_world(fun a=>a=2)).
Proof.
 split.
 - exists(fun a=>a=1); split.
   + intros a Eq; split; [left; exact Eq|intro Bad; congruence].
   + apply opaque_only_heap.
 - split; [constructor|]; split; constructor.
Qed.
Theorem opaque_private_survives_call rho :
 models opaque_pred cell_two_nl rho(call_post_boundary opaque_call_residual)opaque_call_after /\
 heap_meaning opaque_pred rho(h(freeze opaque_call_residual))(wmem opaque_call_after)(fun a=>a=1) /\
 subperm(fun a=>a=1)(wperm opaque_call_after).
Proof.
 eapply tagged_private_after_call; [exact opaque_call_local|exact opaque_call_effect|apply opaque_call_symbolic|reflexivity|apply opaque_only_heap].
Qed.
Example callee_really_mutates_transferred_cell :wmem explicit_world 2=Some(1,Some 9) /\wmem opaque_call_after 2=Some(1,Some 10).
Proof. split; reflexivity. Qed.
Lemma opaque_call_before_model rho :models opaque_pred cell_two_nl rho opaque_call_residual explicit_world.
Proof.
 split; [exists(fun a=>a=1); split; [intros a H; left; exact H|apply opaque_only_heap]|].
 split; [constructor|]; split; [constructor|]; split; [constructor|constructor; [reflexivity|constructor]].
Qed.
Theorem stale_nl_cannot_be_retained rho :~models opaque_pred cell_two_nl rho opaque_call_residual opaque_call_after.
Proof.
 intros[_[_[_[_ NL]]]]; inversion NL; subst; discriminate.
Qed.
Definition call_pre_data_attempt :=consume_tagged_call_pre 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[Lit 1]parameter_data 17 82[]
 (fun next out ll=>(state_boundb next out && Nat.ltb 17 next && Nat.eqb(length(eta(freeze out)))0 &&
 Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example call_pre_data_exact_log :call_pre_data_attempt=certified_data_attempt.
Proof. reflexivity. Qed.
Theorem call_pre_data_valid :fst call_pre_data_attempt=true /\
 log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd call_pre_data_attempt).
Proof. rewrite call_pre_data_exact_log; split; [exact certified_data_runs|exact certified_data_log_valid]. Qed.
