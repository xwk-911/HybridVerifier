From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit TracedLoopExit LoopAfter
  EffectAnalysis OwnedCallAnalysis FootprintFrames DeclarationCPS FiniteExecution
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  StructuredPrefixAnalysis StructuredAnalysis MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedTreeFrames MixedPrefixEffects MixedLoopRules MixedLoopPrefixes MixedTreeAnalysis.
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeEffects TaggedSourceTreeFrames PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTreeAnalysis.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import TaggedSourceTreeFootprints TaggedHeapRefinement TaggedHeapPartition RefiningHeapOrigin ExpressionReadFootprint ArgumentReadFootprint ArgumentCoverage RefiningArguments ReadArguments ExposedArgumentFootprint ReadAddressExposure.
From HybridQCP Require Import TaggedSourceRefinedScope.
Theorem tagged_refining_arguments_scope pred nl specs rho rho1 check source env body eval_check s w tags args es n path logical private :
 map snd tags=h(freeze s) ->bounded_state n s ->agrees_below n rho rho1 ->
 In path(expand_refining_arguments eval_check s args es n) ->models pred nl rho1(refined_context path)w ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc check source(tagged_tree_write_hints body))pred nl specs rho1 env body(partition_side false tags)(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc check source(tagged_tree_write_hints body))pred nl specs rho1 env body
 (partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros Shape Bound Agree Member Model Logical Private Scope.
 destruct(@refining_arguments_preserve_private pred nl rho rho1 eval_check s w tags args es n path logical private
 Shape Bound Agree Member Model Logical Private)as[Erasure Retained].
 eapply tagged_read_private_scope; [|exact Scope|exact Retained].
 rewrite Shape; eapply refining_arguments_origin; exact Member.
Qed.
Theorem exposed_arguments_scoped_private es :forall pred nl specs scope_check source scope_env body rho check s w tags env n values reads logical private total,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->
 map snd tags=h(freeze s) ->below n(terms_vars env) ->below n(arguments_vars es) ->
 trace_addresses_exposed rho(h(freeze s))total reads ->argument_locals_covered(gamma(freeze s))env es ->
 argument_reads rho env w es values reads ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 (forall rho1,agrees_below n rho rho1 ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))pred nl specs rho1 scope_env body(partition_side false tags)(wmem w)private) ->
 exists rho' path,agrees_below n rho rho' /\In path(expand_refining_arguments check s env es n) /\
 refined_arguments_hold rho' path /\models pred nl rho'(refined_context path)w /\
 terms_denote rho'(refined_arguments path)=values /\
 heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)(trace_footprint total reads) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))reads /\
 map snd(read_result_tags tags(h(freeze(refined_context path))))=h(freeze(refined_context path)) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private /\
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))pred nl specs rho' scope_env body
 (partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros pred nl specs scope_check source scope_env body rho check s w tags env n values reads logical private total Sound Model Bound Shape Env Vars
 Exposure Locals Trace L P D J Sub Scope.
 destruct(@exposed_arguments_fixed_private es pred nl rho check s w tags env n values reads logical private total
 Sound Model Bound Shape Env Vars Exposure Locals Trace L P D J Sub)
 as(rho1 & path & Agree & Member & Tests & Out & Values & Exact & Seen & Erasure & Private).
 exists rho1,path; split; [exact Agree|]; split; [exact Member|]; split; [exact Tests|]; split; [exact Out|];
 split; [exact Values|]; split; [exact Exact|]; split; [exact Seen|]; split; [exact Erasure|]; split; [exact Private|].
 eapply tagged_refining_arguments_scope; [exact Shape|exact Bound|exact Agree|exact Member|exact Out|exact L|exact P|apply Scope,Agree].
Qed.
Theorem tagged_scoped_heap_valuation hs :forall selected pred nl specs rho rho1 env body m p,
 agree_on(flat_map resource_vars hs)rho rho1 ->
 (forall q,tagged_tree_footprint_protected pred nl specs rho env body q ->
 tagged_tree_footprint_protected pred nl specs rho1 env body q) ->
 tagged_tree_scoped_heap selected pred nl specs rho env body hs m p ->
 tagged_tree_scoped_heap selected pred nl specs rho1 env body hs m p.
Proof.
 induction hs as[|r hs IH]; intros selected pred nl specs rho rho1 env body m p Agree Calls Heap; [exact Heap|].
 destruct Heap as[pr[pt[D[J[[R[Protect Writes]]Rest]]]]].
 exists pr,pt; split; [exact D|]; split; [exact J|]; split.
 - split.
   + apply(@resource_agree pred rho rho1 r); [intros z Member; apply Agree,in_or_app; auto|exact R].
   + split; [apply Calls,Protect|exact Writes].
 - eapply IH; [intros z Member; apply Agree,in_or_app; auto|exact Calls|exact Rest].
Qed.
Theorem tagged_call_free_scope_valuation hs selected pred nl specs rho rho1 env body m p :
 agree_on(flat_map resource_vars hs)rho rho1 ->tagged_tree_call_free body ->
 tagged_tree_scoped_heap selected pred nl specs rho env body hs m p ->
 tagged_tree_scoped_heap selected pred nl specs rho1 env body hs m p.
Proof.
 intros Agree Free Heap; eapply tagged_scoped_heap_valuation; [exact Agree| |exact Heap].
 intros q Old a Own; apply tagged_tree_call_free_protection,Free.
Qed.
Theorem tagged_call_free_refining_arguments_scope pred nl specs rho rho1 check source env body eval_check s w tags args es n path logical private :
 map snd tags=h(freeze s) ->bounded_state n s ->agrees_below n rho rho1 ->
 In path(expand_refining_arguments eval_check s args es n) ->models pred nl rho1(refined_context path)w ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->tagged_tree_call_free body ->
 tagged_tree_scoped_heap(select_havoc check source(tagged_tree_write_hints body))pred nl specs rho env body(partition_side false tags)(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc check source(tagged_tree_write_hints body))pred nl specs rho1 env body
 (partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros Shape Bound Agree Member Model Logical Private Free Scope.
 eapply tagged_refining_arguments_scope; try eassumption.
 eapply tagged_call_free_scope_valuation; [|exact Free|exact Scope].
 apply(bounded_agreement (n:=n)); [|exact Agree].
 apply partition_side_bounded; rewrite Shape; apply bound_h,Bound.
Qed.
From HybridQCP Require Import TaggedSourceProtectionAgreement.
Theorem tagged_refining_arguments_scope_from_entry pred nl specs rho rho1 check source env body eval_check s w tags args es n path logical private :
 map snd tags=h(freeze s) ->bounded_state n s ->agrees_below n rho rho1 ->below n(tagged_tree_vars specs body) ->
 In path(expand_refining_arguments eval_check s args es n) ->models pred nl rho1(refined_context path)w ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc check source(tagged_tree_write_hints body))pred nl specs rho env body(partition_side false tags)(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc check source(tagged_tree_write_hints body))pred nl specs rho1 env body
 (partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros Shape Bound Agree Vars Member Model Logical Private Scope.
 eapply tagged_refining_arguments_scope; try eassumption.
 eapply tagged_scoped_heap_valuation; [| |exact Scope].
 - apply(bounded_agreement (n:=n)); [|exact Agree].
   apply partition_side_bounded; rewrite Shape; apply bound_h,Bound.
 - intros q Calls a Own; eapply tagged_tree_call_protection_agree; [exact(bounded_agreement Vars Agree)|apply Calls,Own].
Qed.

Theorem exposed_arguments_scoped_from_entry es :forall pred nl specs scope_check source scope_env body rho check s w tags env n values reads logical private total,
 symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->
 map snd tags=h(freeze s) ->below n(terms_vars env) ->below n(arguments_vars es) ->
 trace_addresses_exposed rho(h(freeze s))total reads ->argument_locals_covered(gamma(freeze s))env es ->
 argument_reads rho env w es values reads ->
 heap_meaning pred rho(partition_side true tags)(wmem w)logical ->
 heap_meaning pred rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 below n(tagged_tree_vars specs body) ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))pred nl specs rho scope_env body(partition_side false tags)(wmem w)private ->
 exists rho' path,agrees_below n rho rho' /\In path(expand_refining_arguments check s env es n) /\
 refined_arguments_hold rho' path /\models pred nl rho'(refined_context path)w /\
 terms_denote rho'(refined_arguments path)=values /\
 heap_meaning pred rho'(h(freeze(refined_context path)))(wmem w)(trace_footprint total reads) /\
 trace_addresses_visible rho'(h(freeze(refined_context path)))reads /\
 map snd(read_result_tags tags(h(freeze(refined_context path))))=h(freeze(refined_context path)) /\
 heap_meaning pred rho'(partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private /\
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))pred nl specs rho' scope_env body
 (partition_side false(read_result_tags tags(h(freeze(refined_context path)))))(wmem w)private.
Proof.
 intros pred nl specs scope_check source scope_env body rho check s w tags env n values reads logical private total Sound Model Bound Shape Env Vars
 Exposure Locals Trace L P D J Sub BodyVars Scope.
 eapply exposed_arguments_scoped_private; try eassumption.
 intros rho1 Agree; eapply tagged_scoped_heap_valuation; [| |exact Scope].
 - apply(bounded_agreement (n:=n)); [|exact Agree].
   apply partition_side_bounded; rewrite Shape; apply bound_h,Bound.
 - intros q Calls a Own; eapply tagged_tree_call_protection_agree; [exact(bounded_agreement BodyVars Agree)|apply Calls,Own].
Qed.
