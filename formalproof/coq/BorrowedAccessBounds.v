From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume QuantifiedSupport ProductionBinders
 MemoryFrame TaggedHeapPartition TaggedHeapRefinement IndexedSymbolicUnfold BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags.
Import ListNotations.
Set Implicit Arguments.
Definition access_vars (tags:tagged_resources) :=flat_map resource_vars(map snd tags).
Theorem tagged_access_agrees pred rho rho' w tags owned borrowed n :
 below n(access_vars tags) ->agrees_below n rho rho' ->tagged_access_model pred rho w tags owned borrowed ->
 tagged_access_model pred rho' w tags owned borrowed.
Proof.
 intros Bound Agree[Owned[Borrowed[Apart Sub]]]; split.
 - apply(@heap_agree pred rho rho'(partition_side true tags)(bounded_agreement(@partition_side_bounded n tags true Bound)Agree)),Owned.
 - split; [|split; assumption].
   apply(@heap_agree pred rho rho'(partition_side false tags)(bounded_agreement(@partition_side_bounded n tags false Bound)Agree)),Borrowed.
Qed.
Lemma removed_access_bounded n index tags :below n(access_vars tags) ->below n(access_vars(remove_tagged_index index tags)).
Proof.
 intros Bound z Member; unfold access_vars in Member; rewrite remove_tagged_map in Member.
 apply in_flat_map in Member as[r[Member Vars]]; apply Bound,in_flat_map; exists r; split; [eapply remove_unfold_subset; exact Member|exact Vars].
Qed.
Lemma written_access_bounded n index tags address T value :
 below n(access_vars tags) ->below n(term_vars address) ->below n(term_vars value) ->
 below n(access_vars(written_access_tags index tags address T value)).
Proof.
 intros Tags Address Value; unfold access_vars,written_access_tags; cbn.
 apply below_app; split; [apply below_app; split; assumption|apply removed_access_bounded,Tags].
Qed.
