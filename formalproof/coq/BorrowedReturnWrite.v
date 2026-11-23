From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume MemoryFrame
 WriteCPS WriteBounds ReturnCall CallBounds TemplateCall TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds
 BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds BorrowedSlotSearch BorrowedHeapRestore.
Import ListNotations.
Set Implicit Arguments.
Definition return_owned_slot pred check upd code before event next tags returned log(Q:tagged_resources->nat->continuation) :=
 match find_owned_storage check(pi(freeze returned))(Cell(call_destination event)(call_destination_type event)None)tags with
 |None=>(false,log)
 |Some index=>write_tagged_slot_cps pred check empty_write_updater code returned index tags returned(return_write event)log
   (fun out_tags written ll=>Q out_tags next(restore_access_heap out_tags(update_call upd code before event written))ll)
 end.
Lemma return_owned_slot_keeps pred check upd code before event next tags returned log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(return_owned_slot pred check upd code before event next tags returned log Q)).
Proof.
 intros Keep v Member; unfold return_owned_slot;
 destruct(find_owned_storage check(pi(freeze returned))(Cell(call_destination event)(call_destination_type event)None)tags);
 [apply write_tagged_slot_keeps; [intros out_tags written ll; apply Keep|exact Member]|exact Member].
Qed.
Theorem return_owned_slot_sound pred nl rho check upd code before event next tags returned w middle impl log Q final owned borrowed :
 symcheck_sound check ->predicates_local pred ->call_updater_sound pred nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models pred nl rho before w ->models pred nl rho returned middle ->interpreted_call impl rho event w middle ->heap_wf(freeze returned) ->
 bounded_state next before ->bounded_state next returned ->below next(terms_vars(call_arguments event)) ->
 below next(term_vars(call_destination event)) ->below next(term_vars(call_result event)) ->
 map snd tags=h(freeze returned) ->tagged_access_model pred rho middle tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 return_owned_slot pred check upd code before event next tags returned log Q=(true,final) ->log_valid pred nl final ->
 exists out after out_tags ll,
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))after /\
 models pred nl rho out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd out_tags=h(freeze out) /\tagged_access_model pred rho after out_tags owned borrowed /\below next(access_vars out_tags) /\
 Q out_tags next out ll=(true,final) /\log_valid pred nl ll.
Proof.
 intros Sound Local Update Scope Before Model Actual Wf Bbefore Bound Args Address Value Shape Access Keep Run Valid.
 unfold return_owned_slot in Run.
 destruct(find_owned_storage check(pi(freeze returned))(Cell(call_destination event)(call_destination_type event)None)tags)as[index|]eqn:Found; [|discriminate].
 destruct(@owned_storage_search_sound rho check(pi(freeze returned))(call_destination event)(call_destination_type event)tags index Sound
 (proj1(proj2(proj2(proj2 Model))))Found)as[old_address[content[Selected Alias]]].
 destruct(@write_tagged_slot_sound_bounded pred nl rho check empty_write_updater code returned index tags returned middle(return_write event)next log
 (fun out_tags written ll=>Q out_tags next(restore_access_heap out_tags(update_call upd code before event written))ll)final
 old_address(call_destination_type event)content owned borrowed Sound Local(@empty_write_updater_sound pred nl)empty_write_updater_scoped
 Model Model Wf Bound Bound Address Value Access Selected ltac:(intros out_tags written ll; apply Keep)Run Valid)
 as(written & after & ll & Write & Mwrite & Wwrite & Bwrite & Awrite & End & Vl).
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
 split; [exact Awrite|]. split; [exact TagsBound|]. split; [exact End|exact Vl].
Qed.
