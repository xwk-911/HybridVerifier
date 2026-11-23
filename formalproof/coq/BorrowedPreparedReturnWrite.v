From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 MemoryFrame WriteCPS WriteBounds TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedAccessBounds BorrowedSlotSearch BorrowedAutomaticExposure BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import ReturnCall CallBounds TemplateCall.
From HybridQCP Require Import BorrowedReturnWrite.
Definition return_prepared_owned_slot fuel pred check table upd code before tags s event start log Q :=
 prepare_owned_storage fuel check table(Cell(call_destination event)(call_destination_type event)None)tags s start log
 (fun next out_tags out index ll=>return_owned_slot pred check upd code before event next out_tags out ll Q).
Lemma return_prepared_owned_slot_keeps fuel pred check table upd code before tags s event start log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(return_prepared_owned_slot fuel pred check table upd code before tags s event start log Q)).
Proof.
 intros Keep; apply prepare_owned_storage_keeps; intros next out_tags out index ll; apply return_owned_slot_keeps,Keep.
Qed.
Theorem return_prepared_owned_slot_sound fuel canonical check table nl demand checker upd code :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho before s w middle impl start owned borrowed tags event log Q final,
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho before w ->models(recursive_read_predicates canonical table nl)nl rho s middle ->
 interpreted_call impl rho event w middle ->heap_wf(freeze s) ->bounded_state start before ->bounded_state start s ->
 below start(terms_vars(call_arguments event)) ->below start(term_vars(call_destination event)) ->below start(term_vars(call_result event)) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho middle tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 return_prepared_owned_slot fuel(recursive_read_predicates canonical table nl)check table upd code before tags s event start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out after out_tags ll lf,
 agrees_below start rho rho' /\start<=next /\
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd out_tags=h(freeze out) /\tagged_access_model(recursive_read_predicates canonical table nl)rho' after out_tags owned borrowed /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho before s w middle impl start owned borrowed tags event log Q final
 Update Scope Before Model Actual Wf Bbefore Bound Args Address Value Shape Access Keep Run Valid.
 unfold return_prepared_owned_slot in Run.
 destruct(@prepare_owned_storage_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s middle start owned borrowed tags(Cell(call_destination event)(call_destination_type event)None)log
 (fun next out_tags out index ll=>return_owned_slot(recursive_read_predicates canonical table nl)check upd code before event next out_tags out ll Q)final
 Model Wf Bound Shape Access ltac:(intros next out_tags out index ll; apply return_owned_slot_keeps,Keep)Run Valid)
 as(rho' & next & exposed & exposed_tags & index & logs & done & Agree & Le & Bex & Mex & Wex & Sex & Aex & Tex & Found & Step & Vl & Vf).
 assert(models(recursive_read_predicates canonical table nl)nl rho' before w)as Before'.
 { apply(@snapshot_agree _ _ rho rho'(freeze before)w(bounded_agreement Bbefore Agree)); exact Before. }
 assert(interpreted_call impl rho' event w middle)as Actual'.
 { unfold interpreted_call in *; rewrite <-(@terms_agree rho rho'(call_arguments event)(bounded_agreement Args Agree)),
   (@term_below_agree start rho rho'(call_result event)Value Agree); exact Actual. }
 destruct(@return_owned_slot_sound(recursive_read_predicates canonical table nl)nl rho' check upd code before event next exposed_tags exposed w middle impl logs Q done owned borrowed
 Sound(@recursive_read_predicates_local canonical table nl Local)Update Scope Before' Mex Actual' Wex
 (@below_mono start next _ Le Bbefore)Bex(@below_mono start next _ Le Args)(@below_mono start next _ Le Address)(@below_mono start next _ Le Value)
 Sex Aex Keep Step Vf)
 as(out & after & out_tags & ll & Write & Mout & Wout & Bout & ShapeOut & AccessOut & TagsBound & End & Vlogs).
 rewrite(@term_below_agree start rho rho'(call_destination event)Address Agree),(@term_below_agree start rho rho'(call_result event)Value Agree)in Write.
 exists rho',next,out,after,out_tags,ll,done; split; [exact Agree|]. split; [exact Le|]. split; [exact Write|].
 split; [exact Mout|]. split; [exact Wout|]. split; [exact Bout|]. split; [exact ShapeOut|]. split; [exact AccessOut|].
 split; [exact TagsBound|]. split; [exact End|]. split; assumption.
Qed.
