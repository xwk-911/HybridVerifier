From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume MemoryFrame
 WriteCPS WriteBounds ReturnCall CallBounds TemplateCall TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds
 BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds BorrowedSlotSearch BorrowedHeapRestore.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedReturnWrite BorrowedWriteEffect HybridCallBoundary.
Theorem return_owned_slot_protected_sound pred nl rho check upd code before event next tags returned w middle impl log Q final owned borrowed protected :
 symcheck_sound check ->predicates_local pred ->call_updater_sound pred nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models pred nl rho before w ->models pred nl rho returned middle ->interpreted_call impl rho event w middle ->heap_wf(freeze returned) ->
 bounded_state next before ->bounded_state next returned ->below next(terms_vars(call_arguments event)) ->
 below next(term_vars(call_destination event)) ->below next(term_vars(call_result event)) ->
 map snd tags=h(freeze returned) ->tagged_access_model pred rho middle tags owned borrowed ->
 disjoint owned protected ->subperm protected(wperm middle) ->
 (forall tags next,preserves_log(Q tags next)) ->
 return_owned_slot pred check upd code before event next tags returned log Q=(true,final) ->log_valid pred nl final ->
 exists out after out_tags ll,
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))after /\
 models pred nl rho out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd out_tags=h(freeze out) /\tagged_access_model pred rho after out_tags owned borrowed /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,final) /\log_valid pred nl ll /\protected_call_effect middle protected after.
Proof.
 intros Sound Local Update Scope Before Model Actual Wf Bbefore Bound Args Address Value Shape Access ProtectedApart ProtectedSub Keep Run Valid.
 unfold return_owned_slot in Run.
 destruct(find_owned_storage check(pi(freeze returned))(Cell(call_destination event)(call_destination_type event)None)tags)as[index|]eqn:Found; [|discriminate].
 destruct(@owned_storage_search_sound rho check(pi(freeze returned))(call_destination event)(call_destination_type event)tags index Sound
 (proj1(proj2(proj2(proj2 Model))))Found)as[old_address[content[Selected Alias]]].
 destruct(@write_tagged_slot_sound_bounded pred nl rho check empty_write_updater code returned index tags returned middle(return_write event)next log
 (fun out_tags written ll=>Q out_tags next(restore_access_heap out_tags(update_call upd code before event written))ll)final
 old_address(call_destination_type event)content owned borrowed Sound Local(@empty_write_updater_sound pred nl)empty_write_updater_scoped
 Model Model Wf Bound Bound Address Value Access Selected ltac:(intros out_tags written ll; apply Keep)Run Valid)
 as(written & after & ll & Write & Mwrite & Wwrite & Bwrite & Awrite & End & Vl).
 assert(protected_call_effect middle protected after)as Effect.
 { eapply owned_concrete_write_effect; [exact ProtectedApart|exact ProtectedSub| |exact Write].
   eapply write_tagged_slot_owned; [exact Model|exact Access|exact Selected|intros ts st lg; apply Keep|exact Run|exact Valid]. }
 set(out_tags:=written_access_tags index tags(call_destination event)(call_destination_type event)(call_result event))in *.
 assert(symbolic_models pred rho(freeze written)after)as Symbolic by(destruct Mwrite as[H[O[G[P N]]]]; unfold symbolic_models; tauto).
 assert(models pred nl rho(update_call upd code before event written)after)as Updated.
 { apply reattach_updated_nl; [exact Symbolic|]. eapply Update; eassumption. }
 assert(bounded_state next(update_call upd code before event written))as Bupdated by(apply update_call_bounded; assumption).
 assert(below next(access_vars out_tags))as TagsBound.
 { apply written_access_bounded; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Address|exact Value]. }
 exists(restore_access_heap out_tags(update_call upd code before event written)),after,out_tags,ll.
 split; [exact Write|]. split; [eapply restore_access_heap_models; [exact Updated|exact Awrite]|].
 split; [exact Wwrite|]. split; [apply restore_access_heap_bounded; assumption|]. split; [reflexivity|].
 split; [exact Awrite|]. split; [exact TagsBound|]. split; [exact End|]. split; assumption.
Qed.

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
From HybridQCP Require Import BorrowedPreparedReturnWrite HybridCallBoundary.
From HybridQCP Require Import BorrowedReturnWriteFrame.
Theorem return_prepared_slot_protected_sound fuel canonical check table nl demand checker upd code :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho before s w middle impl start owned borrowed protected tags event log Q final,
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho before w ->models(recursive_read_predicates canonical table nl)nl rho s middle ->
 interpreted_call impl rho event w middle ->heap_wf(freeze s) ->bounded_state start before ->bounded_state start s ->
 below start(terms_vars(call_arguments event)) ->below start(term_vars(call_destination event)) ->below start(term_vars(call_result event)) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho middle tags owned borrowed ->
 disjoint owned protected ->subperm protected(wperm middle) ->
 (forall tags next,preserves_log(Q tags next)) ->
 return_prepared_owned_slot fuel(recursive_read_predicates canonical table nl)check table upd code before tags s event start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out after out_tags ll lf,
 agrees_below start rho rho' /\start<=next /\
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd out_tags=h(freeze out) /\tagged_access_model(recursive_read_predicates canonical table nl)rho' after out_tags owned borrowed /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect middle protected after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho before s w middle impl start owned borrowed protected tags event log Q final
 Update Scope Before Model Actual Wf Bbefore Bound Args Address Value Shape Access ProtectedApart ProtectedSub Keep Run Valid.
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
 destruct(@return_owned_slot_protected_sound(recursive_read_predicates canonical table nl)nl rho' check upd code before event next exposed_tags exposed w middle impl logs Q done owned borrowed protected
 Sound(@recursive_read_predicates_local canonical table nl Local)Update Scope Before' Mex Actual' Wex
 (@below_mono start next _ Le Bbefore)Bex(@below_mono start next _ Le Args)(@below_mono start next _ Le Address)(@below_mono start next _ Le Value)
 Sex Aex ProtectedApart ProtectedSub Keep Step Vf)
 as(out & after & out_tags & ll & Write & Mout & Wout & Bout & ShapeOut & AccessOut & TagsBound & End & Vlogs & Effect).
 rewrite(@term_below_agree start rho rho'(call_destination event)Address Agree),(@term_below_agree start rho rho'(call_result event)Value Agree)in Write.
 exists rho',next,out,after,out_tags,ll,done; split; [exact Agree|]. split; [exact Le|]. split; [exact Write|].
 split; [exact Mout|]. split; [exact Wout|]. split; [exact Bout|]. split; [exact ShapeOut|]. split; [exact AccessOut|].
 split; [exact TagsBound|]. split; [exact End|]. split; [exact Vlogs|]. split; assumption.
Qed.

From HybridQCPWork Require Import ObservedReadPartition.

Theorem return_observed_prepared_slot_sound fuel canonical check table nl demand checker upd code :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 forall rho before s w middle impl start owned protected tags event log Q final,
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho before w ->models(recursive_read_predicates canonical table nl)nl rho s middle ->
 interpreted_call impl rho event w middle ->heap_wf(freeze s) ->bounded_state start before ->bounded_state start s ->
 below start(terms_vars(call_arguments event)) ->below start(term_vars(call_destination event)) ->below start(term_vars(call_result event)) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho middle tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->
 return_prepared_owned_slot fuel(recursive_read_predicates canonical table nl)check table upd code before tags s event start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out after out_tags ll lf,
 agrees_below start rho rho' /\start<=next /\
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' after out_tags owned protected /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect middle protected after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho before s w middle impl start owned protected tags event log Q final
 Update Scope Before Model Actual Wf Bbefore Bound Args Address Value Shape[seen[Access[Apart Sub]]]Keep Run Valid.
 destruct(@return_prepared_slot_protected_sound fuel canonical check table nl demand checker upd code Checker Canonical Sound Local Demand Accepted Coverage
 rho before s w middle impl start owned seen protected tags event log Q final
 Update Scope Before Model Actual Wf Bbefore Bound Args Address Value Shape Access Apart Sub Keep Run Valid)
 as(rho' & next & out & after & out_tags & ll & lf & Agree & Le & Write & Mout & Wout & Bout & Shout & Aout & Tout & End & Vl & Vf & Effect).
 exists rho',next,out,after,out_tags,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact Write|]. split; [exact Mout|].
 split; [exact Wout|]. split; [exact Bout|]. split; [exact Shout|]. split.
 - exists seen; split; [exact Aout|]. split; [exact Apart|exact(protected_permission Effect)].
 - split; [exact Tout|]. split; [exact End|]. split; [exact Vl|]. split; assumption.
Qed.
