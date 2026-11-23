From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 SourceValueReadTrace TaggedHeapPartition TaggedSourceConsume PartitionedTaggedSource BorrowedAccessWrite.
From HybridQCP Require Import BorrowedCallPartition.
Import ListNotations.
Set Implicit Arguments.
Definition owned_call_pre_goal pred nl tags select env pre :valuation->world->Prop :=fun rho w=>
 exists logical,read_source_meaning pred nl rho(terms_denote rho env)w pre logical /\
 (forall owned,heap_meaning pred rho(partition_side true tags)(wmem w)owned ->subperm logical owned) /\
 (forall private,heap_meaning pred rho(map snd(retained_call_tags select tags))(wmem w)private ->disjoint logical private).
Definition consume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q :=
 if retains_borrowed select tags then
 let '(_,logs):=addcheck context loc(owned_call_pre_goal(recursive_read_predicates canonical table nl)nl tags select env pre)log in
 consume_tagged_source fuel canonical check table nl cert keep(selected_private_context select context)env pre start loc logs Q
 else(false,log).
Lemma consume_owned_call_pre_keeps fuel canonical check table nl cert keep select tags context env pre start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q)).
Proof.
 intros Keep v Member; unfold consume_owned_call_pre; destruct(retains_borrowed select tags); [|exact Member].
 apply consume_tagged_source_keeps; [exact Keep|right; exact Member].
Qed.
Theorem owned_call_pre_reflects fuel canonical check table nl cert keep select tags context env pre start loc log Q final rho w :
 models(recursive_read_predicates canonical table nl)nl rho context w ->preserves_log Q ->
 consume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 retains_borrowed select tags=true /\owned_call_pre_goal(recursive_read_predicates canonical table nl)nl tags select env pre rho w.
Proof.
 intros Model Keep Run Valid; unfold consume_owned_call_pre in Run.
 destruct(retains_borrowed select tags)eqn:Kept; [|discriminate]; split; [reflexivity|].
 set(vc:=HVC loc(freeze context)(owned_call_pre_goal(recursive_read_predicates canonical table nl)nl tags select env pre)).
 change(consume_tagged_source fuel canonical check table nl cert keep(selected_private_context select context)env pre start loc(vc::log)Q=(true,final))in Run.
 pose proof(@consume_tagged_source_keeps fuel canonical check table nl cert keep(selected_private_context select context)env pre start loc(vc::log)Q Keep vc(or_introl eq_refl))as Member.
 rewrite Run in Member; cbn in Member; apply Forall_forall with(x:=vc)in Valid; [exact(Valid rho w Model)|exact Member].
Qed.
Theorem owned_call_pre_fixed_partition fuel canonical check table nl cert keep select tags context env pre start loc log Q final rho w owned borrowed :
 models(recursive_read_predicates canonical table nl)nl rho context w ->
 map snd tags=h(freeze context) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 preserves_log Q ->consume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists logical remaining reads,
 subperm logical owned /\subperm remaining owned /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho w(retained_call_tags select tags)remaining borrowed /\
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select context)))(wmem w)(union_perm remaining borrowed) /\
 disjoint logical(union_perm remaining borrowed) /\
 source_value_trace(recursive_read_predicates canonical table nl)nl rho(terms_denote rho env)w pre logical reads.
Proof.
 intros Model Shape Access Keep Run Valid.
 destruct(@owned_call_pre_reflects fuel canonical check table nl cert keep select tags context env pre start loc log Q final rho w Model Keep Run Valid)
 as[Kept[logical[Meaning[Inside Apart]]]].
 destruct(@retained_call_access(recursive_read_predicates canonical table nl)rho w select tags owned borrowed Access Kept)as[remaining[Included Retained]].
 pose proof(@tagged_access_full_heap(recursive_read_predicates canonical table nl)rho w(retained_call_tags select tags)remaining borrowed Retained)as Heap.
 destruct(@source_meaning_has_value_trace pre(recursive_read_predicates canonical table nl)nl rho(terms_denote rho env)w logical Meaning)as[reads Trace].
 exists logical,remaining,reads; split; [apply Inside; exact(proj1 Access)|]. split; [exact Included|]. split; [exact Retained|].
 split; [rewrite retained_call_erasure,Shape in Heap; exact Heap|]. split; [apply Apart,Heap|exact Trace].
Qed.
