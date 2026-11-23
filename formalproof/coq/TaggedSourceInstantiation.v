From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
Import ListNotations.
Set Implicit Arguments.
(* These are equalities of complete CPS runs, including every generated VC
   and every continuation invocation, not only equivalences of meanings. *)
Theorem prepare_tagged_source_instantiation fuel check actual_check table nl context args f body start loc log K :
 instantiate_read_source args f=Some body ->
 prepare_tagged_source fuel check actual_check table nl context [] body start loc log K=
 prepare_tagged_source fuel check actual_check table nl context args f start loc log K.
Proof. intro I; unfold prepare_tagged_source; rewrite(@automatic_instantiated_cases args f body start I); reflexivity. Qed.
Theorem consume_tagged_source_instantiation fuel check actual_check table nl cert keep context args f body start loc log Q :
 instantiate_read_source args f=Some body ->
 consume_tagged_source fuel check actual_check table nl cert keep context [] body start loc log Q=
 consume_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q.
Proof. intro I; unfold consume_tagged_source; apply prepare_tagged_source_instantiation,I. Qed.
Theorem tagged_source_certificate_instantiation pred nl check context args f body start loc :
 instantiate_read_source args f=Some body ->
 tagged_source_certificate pred nl check context [] body start loc=
 tagged_source_certificate pred nl check context args f start loc.
Proof. intro I; unfold tagged_source_certificate; rewrite(@compile_instantiated_source check context args f body start I); reflexivity. Qed.
Theorem consume_certified_tagged_source_instantiation fuel check actual_check table nl cert keep context args f body start loc log Q :
 instantiate_read_source args f=Some body ->
 consume_certified_tagged_source fuel check actual_check table nl cert keep context [] body start loc log Q=
 consume_certified_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q.
Proof.
 intro I; unfold consume_certified_tagged_source; rewrite(@compile_instantiated_source check context args f body start I).
 apply consume_tagged_source_instantiation,I.
Qed.
Theorem consume_tagged_source_exit_instantiation fuel check table nl cert keep context args f body start loc log Q :
 instantiate_read_source args f=Some body ->
 consume_tagged_source_exit fuel check table nl cert keep context [] body start loc log Q=
 consume_tagged_source_exit fuel check table nl cert keep context args f start loc log Q.
Proof.
 intro I; unfold consume_tagged_source_exit; rewrite(@compile_instantiated_source check(clear_ordinary_context context)args f body start I).
 apply consume_tagged_source_instantiation,I.
Qed.
Definition consume_instantiated_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q :=
 match instantiate_read_source args f with
 |Some body=>consume_certified_tagged_source fuel check actual_check table nl cert keep context [] body start loc log Q
 |None=>(false,log)end.
Theorem consume_instantiated_tagged_source_total fuel check actual_check table nl cert keep context args f start loc log Q :
 read_formula_scoped(length args)f ->
 consume_instantiated_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q=
 consume_certified_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q.
Proof.
 intro Scope; destruct(@scoped_read_formula_instantiates f 0 args Scope)as[body I].
 unfold consume_instantiated_tagged_source,instantiate_read_source; rewrite I.
 apply consume_certified_tagged_source_instantiation,I.
Qed.
Lemma consume_instantiated_tagged_source_keeps fuel check actual_check table nl cert keep context args f start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_instantiated_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q)).
Proof.
 intros Keep v Member; unfold consume_instantiated_tagged_source; destruct(instantiate_read_source args f);
 [apply consume_certified_tagged_source_keeps; assumption|exact Member].
Qed.
Lemma consume_instantiated_tagged_source_success fuel check actual_check table nl cert keep context args f start loc log Q final :
 consume_instantiated_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q=(true,final) ->
 exists body,instantiate_read_source args f=Some body /\
 consume_certified_tagged_source fuel check actual_check table nl cert keep context args f start loc log Q=(true,final).
Proof.
 unfold consume_instantiated_tagged_source; destruct(instantiate_read_source args f)as[body|]eqn:I; [|discriminate].
 intro Run; exists body; split; [reflexivity|].
 rewrite(@consume_certified_tagged_source_instantiation fuel check actual_check table nl cert keep context args f body start loc log Q I)in Run; exact Run.
Qed.
Theorem consume_instantiated_tagged_source_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 preserves_log Q ->
 consume_instantiated_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned logical private reads,
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check context env f start)owned /\subperm owned(wperm w) /\
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical /\
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 tagged_source_transfer(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start cert keep loc log Q final
 Policy Model Wf State Env Vars Keep Run Valid.
 destruct(@consume_instantiated_tagged_source_success fuel check actual_check table nl cert keep context env f start loc log Q final Run)
 as[body[Instance Direct]].
 eapply consume_certified_tagged_source_sound; eassumption.
Qed.
