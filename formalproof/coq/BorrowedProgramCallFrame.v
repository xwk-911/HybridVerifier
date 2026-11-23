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
From HybridQCP Require Import BorrowedCallPartition BorrowedCallResume MemoryFrame WriteBounds HybridCallBoundary PartitionedTaggedSource.
From HybridQCP Require Import BorrowedSourceProduction.
From HybridQCP Require Import ReturnCall TemplateCall CallBounds Expressions.
From HybridQCP Require Import BorrowedContractCall BorrowedPreparedReturnWrite.
From HybridQCP Require Import FreshCall.
From HybridQCP Require Import BorrowedSourceReturnCall.
From HybridQCP Require Import CallArguments SupportedSourceExit ConditionalEval.
From HybridQCP Require Import BorrowedArguments BorrowedFreshSourceCall.
From HybridQCP Require Import BorrowedSourceCallEntry.
From HybridQCP Require Import BorrowedSourceCallSound.
From HybridQCP Require Import ProgramExec BorrowedProgram.
From HybridQCP Require Import BorrowedSourceCallFrame.
Theorem exec_borrowed_source_call_frame_post fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T start pre post cert keep select upd code impl tags owned borrowed log Q final after,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 borrowed_source_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn pre post ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->below start(read_formula_vars pre) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_borrowed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 program_runs impl rho before(PCall loc fn es x T)after ->
 access_program_post(recursive_read_predicates canonical table nl)nl rho start after borrowed Q /\protected_call_effect before borrowed after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho s before loc fn es x T start pre post cert keep select upd code impl tags owned borrowed log Q final after
 Policy Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape Access Keep Run Valid Actual.
 destruct(@exec_borrowed_source_call_frame_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s before loc fn es x T start pre post cert keep select upd code impl tags owned borrowed log Q final Policy Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape Access Keep Run Valid)
 as(values & address & Eval & Address & Supported & Returns).
 inversion Actual; subst.
 match goal with E:CallArguments.arguments_evaluate rho before es ?vs |- _ =>
 assert(values=vs)as Eq by(eapply arguments_evaluate_deterministic; [exact Eval|exact E]) end.
 subst values.
 match goal with E:wenv before x=Some ?a |- _ => assert(address=a)by congruence end.
 subst address.
 match goal with Step:impl fn _ before ?v ?middle |- _ =>
 destruct(Returns v middle Step)as(rho' & next & out & written & out_tags & new_owned & ll & lf & Agree & Le & Write & B & M & W & Sh & Ac & Tb & End & Vl & Vf & Effect) end.
 assert(written=after)by(eapply concrete_write_deterministic; eassumption); subst written.
 split; [|exact Effect].
 exists rho',next,out,out_tags,new_owned,ll,lf; split; [exact Agree|]. split; [lia|]. split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact End|]. split; assumption.
Qed.
