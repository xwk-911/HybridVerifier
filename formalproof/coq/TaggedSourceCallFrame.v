From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation MemoryFrame CallBoundary HybridCallBoundary CallBounds.
Import ListNotations.
Set Implicit Arguments.
(* A source precondition containing NL does not justify framing the whole
   complement of its explicit footprint. Only the fixed private permission
   is required to survive every concrete callee result. *)
Lemma tagged_private_after_call pred nl rho before consumed private residual after :
 predicates_local pred ->protected_call_effect before private after ->
 symbolic_models pred rho(freeze residual)(transfer before consumed) ->
 hopt(freeze residual)=[] ->heap_meaning pred rho(h(freeze residual))(wmem before)private ->
 models pred nl rho(call_post_boundary residual)after /\
 heap_meaning pred rho(h(freeze residual))(wmem after)private /\subperm private(wperm after).
Proof.
 intros Local Effect Model Empty Private.
 destruct(@protected_heap_after_call pred rho(h(freeze residual))before after private private
 Local Effect ltac:(intros x H; exact H)Private)as[Heap Sub].
 split.
 - apply reattach_updated_nl; [|constructor].
   split; [exists private; split; assumption|].
   split; [rewrite Empty; constructor|].
   destruct Model as[_[_[Env Path]]]; split; [rewrite(protected_environment Effect); exact Env|exact Path].
 - split; assumption.
Qed.
Lemma ordinary_effect_protects_tagged_private before consumed private after :
 call_frame_effect before consumed after ->subperm private(wperm(transfer before consumed)) ->
 protected_call_effect before private after.
Proof.
 intros Effect Sub; constructor.
 - intros a Own; apply(call_frame_memory Effect),Sub,Own.
 - intros a Own; apply(call_frame_permission Effect),Sub,Own.
 - exact(call_frame_environment Effect).
Qed.
Definition resuming_tagged_call_frame pred nl rho before start logical private reads Q :=exists rho' next residual ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next(call_post_boundary residual) /\
 subperm(read_logical_permission logical(union_perm logical private)reads)(wperm before) /\
 heap_wf(freeze(call_post_boundary residual)) /\hopt(freeze residual)=[] /\
 heap_meaning pred rho'(h(freeze residual))(wmem before)private /\
 subperm private(wperm(transfer before(read_logical_permission logical(union_perm logical private)reads))) /\
 (forall after,protected_call_effect before private after ->
   models pred nl rho'(call_post_boundary residual)after /\
   heap_meaning pred rho'(h(freeze residual))(wmem after)private /\subperm private(wperm after)) /\
 Q next(call_post_boundary residual)ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma resuming_tagged_source_call_frame pred nl rho before start logical private reads Q :
 predicates_local pred ->
 resuming_tagged_source_transfer pred nl rho before start logical private reads(fun next out ll=>Q next(call_post_boundary out)ll) ->
 resuming_tagged_call_frame pred nl rho before start logical private reads Q.
Proof.
 intros Local(rho' & next & residual & ll & lf & Agree & Le & Bound & Sub & Model & Wf & Empty & Private & Retained & Run & VL & VF).
 exists rho',next,residual,ll,lf.
 split; [exact Agree|]; split; [exact Le|]; split; [apply empty_eta_bounded,Bound|]; split; [exact Sub|];
 split; [exact Wf|]; split; [exact Empty|]; split; [exact Private|]; split; [exact Retained|]; split.
 - intros after Effect; eapply tagged_private_after_call; eassumption.
 - split; [exact Run|]; split; assumption.
Qed.
Definition consume_tagged_call_pre fuel check actual_check table nl cert keep context args f start loc log Q :=
 consume_resuming_tagged_source fuel check actual_check table nl cert keep context args f start loc log
 (fun next out ll=>Q next(call_post_boundary out)ll).
Lemma consume_tagged_call_pre_keeps fuel check actual_check table nl cert keep context args f start loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(consume_tagged_call_pre fuel check actual_check table nl cert keep context args f start loc log Q)).
Proof. intros Keep v Member; apply consume_resuming_tagged_source_keeps; [intros next out ll; apply Keep|exact Member]. Qed.
Theorem consume_tagged_call_pre_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 (forall next,preserves_log(Q next)) ->
 consume_tagged_call_pre fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned logical private reads,
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check context env f start)owned /\subperm owned(wperm w) /\
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical /\
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 resuming_tagged_call_frame(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start cert keep loc log Q final
 Policy Model Wf State Env Vars Keep Run Valid.
 destruct(@consume_resuming_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start cert keep loc log(fun next out ll=>Q next(call_post_boundary out)ll)final
 Policy Model Wf State Env Vars ltac:(intros next out ll; apply Keep)Run Valid)
 as(owned & logical & private & reads & Formula & Sub & Trace & Meaning & Private & Apart & Transfer).
 exists owned,logical,private,reads; split; [exact Formula|]; split; [exact Sub|]; split; [exact Trace|]; split; [exact Meaning|];
 split; [exact Private|]; split; [exact Apart|]; apply resuming_tagged_source_call_frame; [apply recursive_read_predicates_local,Local|exact Transfer].
Qed.
