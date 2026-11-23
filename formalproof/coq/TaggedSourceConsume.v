From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume.
Import ListNotations.
Set Implicit Arguments.
Definition tagged_path :=(refining_argument_path*tagged_resources)%type.
Fixpoint run_tagged_paths (action:tagged_path->list hybrid_vc->bool*list hybrid_vc) paths log :=match paths with
 |[] =>(true,log)
 |path::rest=>let '(ok,ll):=action path log in let '(done,final):=run_tagged_paths action rest ll in(ok&&done,final)end.
Lemma run_tagged_paths_keeps action paths :
 (forall path log v,In v log ->In v(snd(action path log))) ->forall log v,In v log ->In v(snd(run_tagged_paths action paths log)).
Proof.
 intro Keep; induction paths as[|path rest IH]; intros log v Member; [exact Member|].
 cbn; pose proof(Keep path log v Member)as Head; destruct(action path log)as[ok ll]; cbn in Head.
 pose proof(IH ll v Head)as Tail; destruct(run_tagged_paths action rest ll); exact Tail.
Qed.
Lemma run_tagged_paths_member pred nl action paths path log final :
 (forall path log v,In v log ->In v(snd(action path log))) ->In path paths ->
 run_tagged_paths action paths log=(true,final) ->log_valid pred nl final ->
 exists before after,action path before=(true,after) /\log_valid pred nl after.
Proof.
 intro Keep; revert log final; induction paths as[|head rest IH]; intros log final Member Run Valid; [contradiction|].
 cbn in Run; destruct(action head log)as[ok ll]eqn:Head; destruct(run_tagged_paths action rest ll)as[done lf]eqn:Tail.
 injection Run as Result Eq; subst lf; apply andb_true_iff in Result as[-> ->].
 destruct Member as[<-|Member]; [exists log,ll; split; [exact Head|]|eapply IH; eassumption].
 eapply valid_sublog; [|exact Valid]; intros v InLog.
 pose proof(@run_tagged_paths_keeps action rest Keep ll v InLog)as Kept; rewrite Tail in Kept; exact Kept.
Qed.
Lemma consume_prepared_tagged_keeps pred nl cert check keep loc pair log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_prepared_tagged_path pred nl cert check keep loc pair log Q)).
Proof. intro Keep; apply consume_tagged_mixed_keeps,Keep. Qed.
Definition consume_tagged_paths pred nl cert check keep loc paths log Q :=
 run_tagged_paths(fun path ll=>consume_prepared_tagged_path pred nl cert check keep loc path ll Q)paths log.
Lemma consume_tagged_paths_keeps pred nl cert check keep loc paths log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_tagged_paths pred nl cert check keep loc paths log Q)).
Proof. intro Keep; apply run_tagged_paths_keeps; intros path ll; apply consume_prepared_tagged_keeps,Keep. Qed.
Definition consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q :=
 prepare_tagged_source fuel check actual_check table nl context env f start loc log
 (fun _ _ _ _ paths logs=>consume_tagged_paths(recursive_read_predicates check table nl)nl cert actual_check keep loc paths logs Q).
Theorem consume_tagged_source_keeps fuel check actual_check table nl cert keep context env f start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q)).
Proof. intro Keep; apply prepare_tagged_source_keeps; intros c rs next checked paths logs; apply consume_tagged_paths_keeps,Keep. Qed.
Definition tagged_source_transfer pred nl rho w start logical private reads Q :=exists rho' out ll lf,
 agrees_below start rho rho' /\
 subperm(read_logical_permission logical(union_perm logical private)reads)(wperm w) /\
 symbolic_models pred rho'(freeze out)(transfer w(read_logical_permission logical(union_perm logical private)reads)) /\
 heap_wf(freeze out) /\hopt(freeze out)=[] /\heap_meaning pred rho'(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical(union_perm logical private)reads))) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Theorem consume_tagged_source_from_trace fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private reads cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 preserves_log Q ->
 consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 tagged_source_transfer(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads cert keep loc log Q final
 Policy Model Wf State Env Vars Trace Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@prepare_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start logical private reads loc log
 (fun _ _ _ _ paths logs=>consume_tagged_paths(recursive_read_predicates check table nl)nl cert actual_check keep loc paths logs Q)final
 Model Wf State Env Vars Trace Private SubPrivate SubSource Apart
 ltac:(intros c rs next checked paths logs; apply consume_tagged_paths_keeps,Keep)Run Valid)
 as(cases & origin & c & rs & rho' & next & checked & tags & logs & done & values & pair & Normalized & Case & Seed & Agree & Next & VL & VF & Member & PathWf & Tests & Result).
 destruct(@run_tagged_paths_member(recursive_read_predicates check table nl)nl
 (fun path ll=>consume_prepared_tagged_path(recursive_read_predicates check table nl)nl cert actual_check keep loc path ll Q)
 _ pair logs done ltac:(intros path ll; apply consume_prepared_tagged_keeps,Keep)Member Next VF)
 as(before & after & Step & PathValid).
 assert(subperm(union_perm logical private)(wperm w))as Sub by(intros x[L|P]; [apply SubSource,L|apply SubPrivate,P]).
 destruct(@consume_prepared_tagged_path_sound(recursive_read_predicates check table nl)nl rho' cert actual_check keep loc pair before Q after w
 values reads logical private(union_perm logical private)ActualSound Policy Result PathWf Sub Keep Step PathValid)
 as(out & ll & lf & SubTarget & Out & OutWf & Shape & Empty & Frame & Retained & QRun & Vll & Vlf).
 exists rho',out,ll,lf; split; [exact Agree|]; split; [exact SubTarget|]; split; [exact Out|]; split; [exact OutWf|].
 split; [exact Empty|]; split; [exact Frame|]; split; [exact Retained|]; split; [exact QRun|]; split; assumption.
Qed.

Theorem consume_tagged_source_from_meaning fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 preserves_log Q ->
 consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists reads,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 tagged_source_transfer(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private cert keep loc log Q final
 Policy Model Wf State Env Vars Meaning Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_meaning_has_value_trace f(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w logical Meaning)as[reads Trace].
 exists reads; split; [exact Trace|]; eapply consume_tagged_source_from_trace; eassumption.
Qed.
