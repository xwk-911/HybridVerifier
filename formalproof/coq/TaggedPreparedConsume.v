From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ProduceCPS
 PredicateConsume PredicatePrecision Consolidate RefiningArguments ExpressionReadFootprint ReadAddressExposure
 TaggedHeapPartition TaggedReadPartition TaggedRecursiveArguments TaggedMixedConsume.
Import ListNotations.
Set Implicit Arguments.
Lemma visible_trace_subperm pred nl rho s w total reads :
 models pred nl rho s w ->subperm total(wperm w) ->trace_addresses_visible rho(h(freeze s))reads ->
 subperm(trace_footprint total reads)(wperm w).
Proof.
 intros Model Sub Seen x[Old|Read]; [apply Sub,Old|].
 destruct(proj1 Model)as[observed[Owned Heap]].
 apply Forall_forall with(x:=x)in Seen; [|exact Read].
 destruct Seen as[a[T[c[Member Equal]]]]; apply Owned; rewrite <-Equal.
 exact(@Consolidate.heap_storage_footprint pred rho(h(freeze s))(Cell a T c)(wmem w)observed Heap Member).
Qed.
Definition consume_prepared_tagged_path pred nl cert check keep loc pair log Q :=
 consume_tagged_heap pred nl cert check keep loc(refined_context(fst pair))(snd pair)log Q.
Theorem consume_prepared_tagged_path_sound pred nl rho cert check keep loc pair log Q final w values reads logical private total :
 symcheck_sound check ->policy_sound pred cert ->
 tagged_argument_path_model pred nl rho w values reads logical private total pair ->heap_wf(freeze(refined_context(fst pair))) ->
 subperm total(wperm w) ->preserves_log Q ->
 consume_prepared_tagged_path pred nl cert check keep loc pair log Q=(true,final) ->log_valid pred nl final ->
 exists out ll lf,subperm(read_logical_permission logical total reads)(wperm w) /\
 symbolic_models pred rho(freeze out)(transfer w(read_logical_permission logical total reads)) /\heap_wf(freeze out) /\
 h(freeze out)=partition_side false(snd pair) /\hopt(freeze out)=[] /\
 heap_meaning pred rho(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical total reads))) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Result Wf Sub Keep Run Valid; destruct pair as[path tags].
 destruct Result as(Tests & Model & Values & Heap & Seen & Shape & L & P & Apart & Join).
 eapply consume_tagged_heap_sound; [exact Sound|exact Policy|exact Model|exact Wf|exact L|exact P|exact Apart|exact Join| |exact Keep|exact Run|exact Valid].
 eapply visible_trace_subperm; eassumption.
Qed.
