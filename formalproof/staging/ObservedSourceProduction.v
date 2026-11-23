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
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedProduction.
From HybridQCPWork Require Import ObservedReadPartition ObservedSourcePreparation ObservedPreparedProduction.
Definition produce_observed_paths check start c origin retained checked paths log Q :=
 run_tagged_paths(fun pair ll=>produce_observed_prepared_path check start c origin retained checked pair ll Q)paths log.
Lemma produce_observed_paths_keeps check start c origin retained checked paths log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(produce_observed_paths check start c origin retained checked paths log Q)).
Proof. intro Keep; apply run_tagged_paths_keeps; intros pair ll; apply produce_observed_prepared_keeps,Keep. Qed.
Definition produce_observed_source fuel check actual_check table nl retained context env f start loc log Q :=
 match automatic_read_source_cases env f start with
 |None=>(false,log)
 |Some(_,origin)=>prepare_tagged_source fuel check actual_check table nl context env f start loc log
   (fun c _ _ checked paths ll=>produce_observed_paths actual_check start c origin retained checked paths ll Q)end.
Lemma produce_observed_source_keeps fuel check actual_check table nl retained context env f start loc log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(produce_observed_source fuel check actual_check table nl retained context env f start loc log Q)).
Proof.
 intros Keep; unfold produce_observed_source; destruct(automatic_read_source_cases env f start)as[[cases origin]|]; [|auto].
 apply prepare_tagged_source_keeps; intros c rs next checked paths ll; apply produce_observed_paths_keeps,Keep.
Qed.
Theorem produce_observed_source_from_trace fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w retained env f start logical remaining borrowed reads loc log Q final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(terms_denote rho env)w f logical reads ->
 map snd retained=h(freeze context) ->tagged_access_model(recursive_read_predicates check table nl)rho w retained remaining borrowed ->
 subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 (forall tags next,preserves_log(Q tags next)) ->
 produce_observed_source fuel check actual_check table nl retained context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out out_tags ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\
 tagged_access_model(recursive_read_predicates check table nl)rho' w out_tags
 (union_perm logical remaining)(observed_read_permission borrowed(union_perm logical(union_perm remaining borrowed))reads) /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w retained env f start logical remaining borrowed reads loc log Q final
 Model Wf State Env Vars Trace Shape Access SubLogical Apart Keep Run Valid.
 set(private:=union_perm remaining borrowed)in *.
 assert(heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private)as Private.
 { rewrite <-Shape; apply tagged_access_full_heap,Access. }
 assert(subperm private(wperm w))as SubPrivate by exact(proj2(proj2(proj2 Access))).
 assert(below start(access_vars retained))as TagBound by(unfold access_vars; rewrite Shape; apply bound_h,State).
 unfold produce_observed_source in Run; destruct(automatic_read_source_cases env f start)as[[cases origin]|]eqn:Normalized; [|discriminate].
 destruct(@prepare_source_observed fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start logical private reads loc log
 (fun c _ _ checked paths ll=>produce_observed_paths actual_check start c origin retained checked paths ll Q)final
 Model Wf State Env Vars Trace Private SubPrivate SubLogical Apart
 ltac:(intros c rs next checked paths ll; apply produce_observed_paths_keeps,Keep)Run Valid)
 as(cases' & origin' & c & rs & rho1 & next & checked & tags & logs & done & values & pair & Generated & Case & Seed & Agree1 & Next & VL & VF & Member & PathWf & Tests & Result & Observed).
 rewrite Normalized in Generated; injection Generated as Cases Origins; subst cases' origin'.
 destruct(@run_tagged_paths_member(recursive_read_predicates check table nl)nl
 (fun pair ll=>produce_observed_prepared_path actual_check start c origin retained checked pair ll Q)
 _ pair logs done ltac:(intros candidate ll; apply produce_observed_prepared_keeps,Keep)Member Next VF)
 as(before & after & Step & PathValid).
 assert(subperm(union_perm logical private)(wperm w))as Sub by(intros x[L|P]; [apply SubLogical,L|apply SubPrivate,P]).
 assert(tagged_access_model(recursive_read_predicates check table nl)rho1 w retained remaining borrowed)as Access1.
 { eapply tagged_access_agrees; eassumption. }
 destruct(@produce_observed_prepared_sound(recursive_read_predicates check table nl)nl rho1 actual_check start c origin retained checked pair before Q after w
 values reads logical remaining borrowed(union_perm logical private)ActualSound Result Observed Access1 TagBound ltac:(intro x; reflexivity)PathWf Tests Sub Keep Step PathValid)
 as(rho2 & last & out & ll & lf & Agree2 & Le & Bound & Out & OutWf & ShapeOut & AccessOut & TagsOut & End & Vll & Vlf).
 exists rho2,last,out,(observed_prepared_tags retained checked pair),ll,lf; split; [intros x Lt; rewrite(Agree2 x Lt); apply Agree1,Lt|].
 split; [exact Le|]. split; [exact Bound|]. split; [exact Out|]. split; [exact OutWf|]. split; [exact ShapeOut|].
 split; [exact AccessOut|]. split; [exact TagsOut|]. split; [exact End|]. split; assumption.
Qed.

Theorem produce_observed_source_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w retained env f start logical remaining borrowed loc log Q final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(terms_denote rho env)w f logical ->
 map snd retained=h(freeze context) ->tagged_access_model(recursive_read_predicates check table nl)rho w retained remaining borrowed ->
 subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 (forall tags next,preserves_log(Q tags next)) ->
 produce_observed_source fuel check actual_check table nl retained context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists reads rho' next out out_tags ll lf,
 source_value_trace(recursive_read_predicates check table nl)nl rho(terms_denote rho env)w f logical reads /\
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\
 tagged_access_model(recursive_read_predicates check table nl)rho' w out_tags
 (union_perm logical remaining)(observed_read_permission borrowed(union_perm logical(union_perm remaining borrowed))reads) /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w retained env f start logical remaining borrowed loc log Q final
 Model Wf State Env Vars Meaning Shape Access SubLogical Apart Keep Run Valid.
 destruct(@source_meaning_has_value_trace f(recursive_read_predicates check table nl)nl rho(terms_denote rho env)w logical Meaning)as[reads Trace].
 destruct(@produce_observed_source_from_trace fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w retained env f start logical remaining borrowed reads loc log Q final Model Wf State Env Vars Trace Shape Access SubLogical Apart Keep Run Valid)
 as(rho' & next & out & out_tags & ll & lf & Rest).
 exists reads,rho',next,out,out_tags,ll,lf; split; assumption.
Qed.

Theorem produce_observed_source_protects fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w retained env f start logical remaining borrowed protected reads loc log Q final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(terms_denote rho env)w f logical reads ->
 map snd retained=h(freeze context) ->tagged_access_model(recursive_read_predicates check table nl)rho w retained remaining borrowed ->
 subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 disjoint logical protected ->disjoint remaining protected ->subperm protected(wperm w) ->
 (forall tags next,preserves_log(Q tags next)) ->
 produce_observed_source fuel check actual_check table nl retained context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out out_tags ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\
 observed_access_model(recursive_read_predicates check table nl)rho' w out_tags(union_perm logical remaining)protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w retained env f start logical remaining borrowed protected reads loc log Q final
 Model Wf State Env Vars Trace Shape Access SubLogical Apart LogicalProtected OwnedProtected ProtectedSub Keep Run Valid.
 destruct(@produce_observed_source_from_trace fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w retained env f start logical remaining borrowed reads loc log Q final Model Wf State Env Vars Trace Shape Access SubLogical Apart Keep Run Valid)
 as(rho' & next & out & tags & ll & lf & Agree & Le & Bound & Out & OutWf & OutShape & OutAccess & Tags & End & Vl & Vf).
 exists rho',next,out,tags,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact Bound|]. split; [exact Out|]. split; [exact OutWf|]. split; [exact OutShape|]. split.
 - exists(observed_read_permission borrowed(union_perm logical(union_perm remaining borrowed))reads); split; [exact OutAccess|]. split.
   + intros x[L|O]; [apply LogicalProtected,L|apply OwnedProtected,O].
   + exact ProtectedSub.
 - split; [exact Tags|]. split; [exact End|]. split; assumption.
Qed.
