From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ProduceCPS
 PredicateConsume PredicatePrecision MixedAssertions MixedConsumeCPS TaggedHeapPartition.
Import ListNotations.
Set Implicit Arguments.
(* The caller owns a fixed target/frame partition. Restore only that frame;
   cached facts are discarded because the selected target can be nonprecise. *)
Definition restore_tagged_private out tags :=with_heaps out(partition_side false tags)[].
Definition consume_tagged_mixed pred nl cert check keep loc s tags f plan log Q :=
 consume_mixed pred nl cert check keep loc s f plan log
 (fun out ll=>Q(restore_tagged_private out tags)ll).
Lemma consume_tagged_mixed_keeps pred nl cert check keep loc s tags f plan log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_tagged_mixed pred nl cert check keep loc s tags f plan log Q)).
Proof. intro Keep; apply consume_mixed_keeps_log; intros out ll; apply Keep. Qed.
Lemma restore_private_transferred pred rho out tags w actual logical private :
 symbolic_models pred rho(freeze out)(transfer w actual) ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->subperm private(wperm w) ->disjoint logical private ->
 symbolic_models pred rho(freeze(restore_tagged_private out tags))(transfer w logical) /\
 heap_wf(freeze(restore_tagged_private out tags)).
Proof.
 intros[Old[Cache[Env Path]]]Private Sub Apart; split.
 - split.
   + exists private; split; [intros x Own; split; [apply Sub,Own|intro Taken; exact(Apart x Taken Own)]|exact Private].
   + split; [constructor|]; split; assumption.
 - split; [constructor|intro H; reflexivity].
Qed.
Theorem consume_tagged_mixed_fixed_sound pred nl rho cert check keep loc s tags f plan log Q final w logical private total :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 mixed_meaning pred nl rho[]w f logical ->preserves_log Q ->
 consume_tagged_mixed pred nl cert check keep loc s tags f plan log Q=(true,final) ->log_valid pred nl final ->
 exists out ll lf,subperm logical(wperm w) /\mixed_meaning pred nl rho[]w f logical /\
 symbolic_models pred rho(freeze out)(transfer w logical) /\heap_wf(freeze out) /\
 h(freeze out)=partition_side false tags /\hopt(freeze out)=[] /\
 heap_meaning pred rho(h(freeze out))(wmem w)private /\subperm private(wperm(transfer w logical)) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Private Apart Join Sub Target Keep Run Valid.
 assert(subperm private(wperm w))as SubPrivate by(intros x Own; apply Sub,Join; right; exact Own).
 destruct(@consume_mixed_sound pred nl rho cert check keep loc s w f plan log
 (fun out ll=>Q(restore_tagged_private out tags)ll)final Sound Policy Model Wf
 ltac:(intros out ll; apply Keep)Run Valid)
 as(actual & out & ll & lf & Taken & Meaning & After & Wout & Next & VL & VF).
 destruct(@restore_private_transferred pred rho out tags w actual logical private After Private SubPrivate Apart)as[Restored RestoredWf].
 exists(restore_tagged_private out tags),ll,lf; split; [intros x Own; apply Sub,Join; left; exact Own|].
 split; [exact Target|]; split; [exact Restored|]; split; [exact RestoredWf|]; split; [reflexivity|]; split; [reflexivity|].
 split; [exact Private|]; split.
 - intros x Own; split; [apply SubPrivate,Own|intro TakenLogical; exact(Apart x TakenLogical Own)].
 - split; [exact Next|]; split; assumption.
Qed.

From HybridQCP Require Import QuantifiedAssertions MixedReadExpansion.
Fixpoint tagged_heap_plan (hs:list resource) :=match hs with
 |[]=>PlanAtom|_::rest=>PlanSep PlanAtom(tagged_heap_plan rest)end.
Definition tagged_heap_formula tags :=HPhi(quote_read_body(partition_side true tags)[]).
Lemma tagged_heap_formula_meaning pred nl rho w tags logical :
 mixed_meaning pred nl rho[]w(tagged_heap_formula tags)logical <->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical.
Proof.
 unfold tagged_heap_formula; cbn[mixed_meaning]; rewrite quote_read_body_meaning.
 split; [tauto|intro H; split; [exact H|constructor]].
Qed.
Definition consume_tagged_heap pred nl cert check keep loc s tags log Q :=
 consume_tagged_mixed pred nl cert check keep loc s tags(tagged_heap_formula tags)
 (tagged_heap_plan(partition_side true tags))log Q.
Theorem consume_tagged_heap_sound pred nl rho cert check keep loc s tags log Q final w logical private total :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->preserves_log Q ->
 consume_tagged_heap pred nl cert check keep loc s tags log Q=(true,final) ->log_valid pred nl final ->
 exists out ll lf,subperm logical(wperm w) /\
 symbolic_models pred rho(freeze out)(transfer w logical) /\heap_wf(freeze out) /\
 h(freeze out)=partition_side false tags /\hopt(freeze out)=[] /\
 heap_meaning pred rho(h(freeze out))(wmem w)private /\subperm private(wperm(transfer w logical)) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Logical Private Apart Join Sub Keep Run Valid.
 destruct(@consume_tagged_mixed_fixed_sound pred nl rho cert check keep loc s tags(tagged_heap_formula tags)
 (tagged_heap_plan(partition_side true tags))log Q final w logical private total Sound Policy Model Wf Private Apart Join Sub
 ltac:(apply tagged_heap_formula_meaning; exact Logical)Keep Run Valid)as(out & ll & lf & SubL & Target & Rest).
 exists out,ll,lf; split; assumption.
Qed.
