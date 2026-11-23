From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import AutomaticSeededProduction.
Import ListNotations.
Set Implicit Arguments.
(* Function exit discards the residual proof heap. The certificate is frozen
   BEFORE clearing it; preparation uses a disposable, empty ordinary context. *)
Definition consume_tagged_source_exit fuel check table nl cert keep context env f start loc log Q :=
 let '(_,logs):=addcheck context loc(mixed_goal(recursive_read_predicates check table nl)nl
   (compile_seeded_source check(clear_ordinary_context context)env f start))log in
 consume_tagged_source fuel check check table nl cert keep(clear_ordinary_context context)env f start loc logs Q.
Lemma consume_tagged_source_exit_keeps fuel check table nl cert keep context env f start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_tagged_source_exit fuel check table nl cert keep context env f start loc log Q)).
Proof. intros Keep v Member; apply consume_tagged_source_keeps; [exact Keep|right; exact Member]. Qed.
Theorem consume_tagged_source_exit_reflects fuel check table nl cert keep context env f start loc log Q final rho w :
 symcheck_sound check ->models(recursive_read_predicates check table nl)nl rho context w ->
 bounded_state start context ->below start(terms_vars env) ->below start(read_formula_vars f) ->
 preserves_log Q ->consume_tagged_source_exit fuel check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical(wperm w) /\read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical.
Proof.
 intros Sound Model State Env Vars Keep Run Valid.
 set(vc:=HVC loc(freeze context)(mixed_goal(recursive_read_predicates check table nl)nl
   (compile_seeded_source check(clear_ordinary_context context)env f start))).
 change(consume_tagged_source fuel check check table nl cert keep(clear_ordinary_context context)env f start loc(vc::log)Q=(true,final))in Run.
 pose proof(@consume_tagged_source_keeps fuel check check table nl cert keep(clear_ordinary_context context)env f start loc(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept].
 destruct(Valid rho w Model)as[owned[Sub Formula]].
 destruct(@compiled_seeded_source_exact_footprint(recursive_read_predicates check table nl)nl rho check(clear_ordinary_context context)w env f start owned
 Sound(clear_ordinary_context_model Model)(clear_ordinary_context_bounded State)Env Vars Formula Sub)
 as(logical & private & reads & Trace & Private & Apart & Foot).
 exists logical; split.
 - intros x Own; apply Sub,Foot; auto.
 - eapply source_value_trace_erases; exact Trace.
Qed.
