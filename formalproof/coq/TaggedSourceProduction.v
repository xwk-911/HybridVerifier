From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
Import ListNotations.
Set Implicit Arguments.
Definition produce_tagged_paths check start c origin paths log Q :=
 run_tagged_paths(fun pair ll=>produce_prepared_tagged_path check start c origin pair ll Q)paths log.
Lemma produce_tagged_paths_keeps check start c origin paths log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(produce_tagged_paths check start c origin paths log Q)).
Proof. intro Keep; apply run_tagged_paths_keeps; intros pair ll; apply produce_prepared_tagged_path_keeps,Keep. Qed.
Definition produce_tagged_source fuel check actual_check table nl context env f start loc log Q :=
 match automatic_read_source_cases env f start with
 |None=>(false,log)
 |Some(_,origin)=>prepare_tagged_source fuel check actual_check table nl context env f start loc log
   (fun c _ _ _ paths ll=>produce_tagged_paths actual_check start c origin paths ll Q)end.
Lemma produce_tagged_source_keeps fuel check actual_check table nl context env f start loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(produce_tagged_source fuel check actual_check table nl context env f start loc log Q)).
Proof.
 intros Keep; unfold produce_tagged_source; destruct(automatic_read_source_cases env f start)as[[cases origin]|]; [|auto].
 apply prepare_tagged_source_keeps; intros c rs next checked paths ll; apply produce_tagged_paths_keeps,Keep.
Qed.
Theorem produce_tagged_source_from_trace fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private reads loc log Q final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall next,preserves_log(Q next)) ->
 produce_tagged_source fuel check actual_check table nl context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)(trace_footprint(union_perm logical private)reads) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads loc log Q final
 Model Wf State Env Vars Trace Private SubPrivate SubLogical Apart Keep Run Valid.
 unfold produce_tagged_source in Run; destruct(automatic_read_source_cases env f start)as[[cases origin]|]eqn:Normalized; [|discriminate].
 destruct(@prepare_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start logical private reads loc log
 (fun c _ _ _ paths ll=>produce_tagged_paths actual_check start c origin paths ll Q)final
 Model Wf State Env Vars Trace Private SubPrivate SubLogical Apart
 ltac:(intros c rs next checked paths ll; apply produce_tagged_paths_keeps,Keep)Run Valid)
 as(cases' & origin' & c & rs & rho1 & next & checked & tags & logs & done & values & pair & Generated & Case & Seed & Agree1 & Next & VL & VF & Member & PathWf & Tests & Result).
 rewrite Normalized in Generated; injection Generated as Cases Origins; subst cases' origin'.
 destruct(@run_tagged_paths_member(recursive_read_predicates check table nl)nl
 (fun pair ll=>produce_prepared_tagged_path actual_check start c origin pair ll Q)
 _ pair logs done ltac:(intros candidate ll; apply produce_prepared_tagged_path_keeps,Keep)Member Next VF)
 as(before & after & Step & PathValid).
 assert(subperm(union_perm logical private)(wperm w))as Sub by(intros x[L|P]; [apply SubLogical,L|apply SubPrivate,P]).
 destruct(@produce_prepared_tagged_path_sound(recursive_read_predicates check table nl)nl rho1 actual_check start c origin pair before Q after w
 values reads logical private(union_perm logical private)ActualSound Result PathWf Tests Sub Keep Step PathValid)
 as(rho2 & last & out & ll & lf & Agree2 & Le & Bound & Out & OutWf & Heap & QRun & Vll & Vlf).
 exists rho2,last,out,ll,lf; split; [intros x Lt; rewrite(Agree2 x Lt); apply Agree1,Lt|]; split; [exact Le|];
 split; [exact Bound|]; split; [exact Out|]; split; [exact OutWf|]; split; [exact Heap|]; split; [exact QRun|]; split; assumption.
Qed.
Theorem produce_tagged_source_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private loc log Q final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall next,preserves_log(Q next)) ->
 produce_tagged_source fuel check actual_check table nl context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists reads rho' next out ll lf,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)(trace_footprint(union_perm logical private)reads) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private loc log Q final
 Model Wf State Env Vars Meaning Private SubPrivate SubLogical Apart Keep Run Valid.
 destruct(@source_meaning_has_value_trace f(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w logical Meaning)as[reads Trace].
 destruct(@produce_tagged_source_from_trace fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start logical private reads loc log Q final Model Wf State Env Vars Trace Private SubPrivate SubLogical Apart Keep Run Valid)
 as(rho' & next & out & ll & lf & Facts).
 exists reads,rho',next,out,ll,lf; split; assumption.
Qed.
